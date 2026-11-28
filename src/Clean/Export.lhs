    {- -*- mode: markdown; -*- -}

# 輸出された環境を読む

NDJSON の行が参照する番号は、名前・宇宙・項の三つの表で解決する。
名前の匿名要素とゼロレベルは予約番号 0 で表す。表の番号は項に
持ち込まず、各行を読んだ時点で解決する。定数への依存も各行で一度
計算し、同じ部分式を参照する行で共有する。

```haskell
{-# LANGUAGE OverloadedStrings #-}
module Clean.Export (checkExport, checkExportWith) where

import Clean.Declaration (checkDeclarations, checkDeclarationsWith)
import Clean.Syntax
import Control.Monad (foldM)
import Data.Aeson (Object, Value(Array, String), FromJSON(parseJSON), eitherDecode, withObject, (.:))
import Data.Aeson.Key (Key)
import qualified Data.Aeson.KeyMap as KM
import Data.Aeson.Types (Parser, parseEither)
import Data.Functor.Compose (Compose(..))
import qualified Data.ByteString.Lazy as B
import qualified Data.ByteString.Lazy.Char8 as BC
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import qualified Data.Text as T
import Numeric.Natural (Natural)

type References a = (S.Set Name, a)
type Referenced = Compose Parser ((,) (S.Set Name))

data Tables = Tables (M.Map Natural Name) (M.Map Natural Level) (M.Map Natural (References Expr))
data Row
  = NameRow Natural Name | LevelRow Natural Level | ExprRow Natural (References Expr)
  | DeclRow (References Decl)

ordinary :: Parser a -> Referenced a
ordinary = Compose . fmap ((,) S.empty)

uses :: S.Set Name -> Referenced ()
uses names = Compose (pure (names, ()))

namedReference :: Parser Name -> Referenced Name
namedReference p = Compose ((\n -> (S.singleton n, n)) <$> p)

withRefs :: (Object -> Referenced a) -> Value -> Parser (References a)
withRefs f = withObject "record" (getCompose . f)

parseRow :: Tables -> Value -> Parser Row
parseRow tables@(Tables ns ls es) = withObject "export row" row
  where
    row o = case KM.toList (foldr KM.delete o ["in", "il", "ie"]) of
      [(key, val)] -> case (KM.lookup "in" o, KM.lookup "il" o, KM.lookup "ie" o) of
        (Just _, Nothing, Nothing) -> NameRow <$> o .: "in" <*> nameRow key val
        (Nothing, Just _, Nothing) -> LevelRow <$> o .: "il" <*> levelRow key val
        (Nothing, Nothing, Just _) -> ExprRow <$> o .: "ie" <*> exprRow key val
        (Nothing, Nothing, Nothing) -> DeclRow <$> parseDeclaration tables key val
        _ -> fail "multiple table identifiers"
      _ -> fail "expected exactly one record kind"
    n = tableEntry "name ID" ns
    l = tableEntry "level ID" ls
    e = tableEntry "expression ID" es
    nat = fromValue
    nameRow "str" = record $ \x -> Segment <$> ref n x "pre" <*> x .: "str"
    nameRow "num" = record $ \x -> Number <$> ref n x "pre" <*> x .: "i"
    nameRow _ = const (fail "unknown name variant")
    levelRow "succ" value = Succ <$> (nat value >>= l)
    levelRow "param" value = Param <$> (nat value >>= n)
    levelRow "max" value = levels Max value
    levelRow "imax" value = levels IMax value
    levelRow _ _ = fail "unknown level variant"
    levels f v = fromValue v >>= \xs -> case xs of
      [a,b] -> f <$> l a <*> l b
      _ -> fail "expected two level IDs"
    exprRow key val = case key of
      "bvar" -> getCompose (Bound <$> ordinary (fromValue val))
      "sort" -> getCompose (Sort <$> ordinary (nat val >>= l))
      "const" -> withRefs (\x -> Const <$> namedReference (ref n x "name") <*> ordinary (refs l x "us")) val
      "app" -> withRefs (\x -> App <$> expr x "fn" <*> expr x "arg") val
      "lam" -> withRefs (binder Lam) val
      "forallE" -> withRefs (binder Pi) val
      "letE" -> withRefs (\x -> Let <$> expr x "type" <*> expr x "value" <*> expr x "body") val
      "proj" -> withRefs (\x -> Proj <$> namedReference (ref n x "typeName")
        <*> ordinary (x .: "idx") <*> expr x "struct") val
      "natVal" -> getCompose (uses (S.singleton (named "Nat")) *>
        (NatLit <$> ordinary (fromValue val >>= decimal)))
      "strVal" -> (\str -> (S.fromList (stringLiteralNames str), StrLit str)) <$> fromValue val
      "mdata" -> withRefs (\x -> expr x "expr") val
      _ -> fail "unknown expression variant"
    expr x k = Compose (ref e x k)
    binder form x = form <$> expr x "type" <*> expr x "body"

```

宣言に含まれる入力上の型や計算規則は、そのまま検査済み環境の情報に
ならない。デコーダはこれらを型のあるレコードとして後段に渡す。

```haskell
parseDeclaration :: Tables -> Key -> Value -> Parser (References Decl)
parseDeclaration (Tables ns _ es) key val = case (key, val) of
  ("def", Array vs) -> getCompose (Mutual <$> traverse (Compose . withRefs defn) (foldr (:) [] vs))
  ("def", _) -> withRefs defn val
  ("axiom", _) -> withRefs (fmap Axiom . header unsafeFlag) val
  ("thm", _) -> withRefs (\x -> Theorem <$> header (const (pure Safe)) x <*> expr x "value") val
  ("opaque", _) -> withRefs (\x -> Opaque <$> header unsafeFlag x <*> expr x "value") val
  ("quot", _) -> withRefs (\x -> singletonQuot
    <$> ordinary (snd <$> getCompose (header (const (pure Safe)) x))
    <*> ordinary (x .: "kind" >>= quotKind)) val
  ("inductive", _) -> withRefs (\x ->
    Inductive <$> objectRefs x "types" family <*> objectRefs x "ctors" ctor
      <*> objectRefs x "recs" recursor) val
  _ -> fail "unknown declaration variant"
  where
    n = tableEntry "name ID" ns
    e = tableEntry "expression ID" es
    expr o k = Compose (ref e o k)
    header flag o = Header <$> ordinary (ref n o "name") <*> ordinary (refs n o "levelParams")
      <*> expr o "type" <*> ordinary (flag o)
    unsafeFlag o = (\b -> if b then Unsafe else Safe) <$> o .: "isUnsafe"
    defn o = DefinitionWithHint <$> header (\x -> x .: "safety" >>= defSafety) o
      <*> ordinary (o .: "hints" >>= hints) <*> expr o "value"
    family o = Family <$> header unsafeFlag o <*> ordinary (size o "numParams")
      <*> ordinary (size o "numIndices") <*> ordinary (refs n o "all") <*> ordinary (refs n o "ctors")
      <*> ordinary (size o "numNested") <*> ordinary (o .: "isRec") <*> ordinary (o .: "isReflexive")
    ctor o = Constructor <$> header unsafeFlag o <*> ordinary (ref n o "induct")
      <*> ordinary (size o "cidx") <*> ordinary (size o "numParams") <*> ordinary (size o "numFields")
    recursor o = Recursor <$> header unsafeFlag o <*> ordinary (refs n o "all")
      <*> ordinary (size o "numParams") <*> ordinary (size o "numIndices") <*> ordinary (size o "numMotives")
      <*> ordinary (size o "numMinors") <*> ordinary (o .: "k") <*> ordinary (objects o "rules" rule)
    rule o = Rule <$> ref n o "ctor" <*> size o "nfields" <*> (snd <$> ref e o "rhs")
    objectRefs o k f = Compose (o .: k >>= getCompose . traverse (Compose . withRefs f))

fromValue :: FromJSON a => Value -> Parser a
fromValue = parseJSON

tableEntry :: String -> M.Map Natural a -> Natural -> Parser a
tableEntry label table i = maybe (fail ("unknown " ++ label ++ " " ++ show i)) pure (M.lookup i table)

record :: (Object -> Parser a) -> Value -> Parser a
record = withObject "record"

ref :: (Natural -> Parser a) -> Object -> Key -> Parser a
ref f o k = o .: k >>= f

refs :: (Natural -> Parser a) -> Object -> Key -> Parser [a]
refs f o k = o .: k >>= traverse f

objects :: Object -> Key -> (Object -> Parser a) -> Parser [a]
objects o k f = o .: k >>= traverse (record f)

size :: Object -> Key -> Parser Int
size o k = o .: k >>= \n ->
  if n >= 0 then pure n else fail "negative count"

decimal :: T.Text -> Parser Natural
decimal s
  | T.null s || T.any (\c -> c < '0' || c > '9') s = fail "invalid natural literal"
  | otherwise = pure (T.foldl' (\n c -> n * 10 + fromIntegral (fromEnum c - fromEnum '0')) 0 s)

defSafety :: T.Text -> Parser Safety
defSafety "safe" = pure Safe
defSafety "unsafe" = pure Unsafe
defSafety "partial" = pure Partial
defSafety _ = fail "unknown safety level"

hints :: Value -> Parser ReducibilityHint
hints (String "opaque") = pure OpaqueHint
hints (String "abbrev") = pure Abbrev
hints v = record (\o -> Regular . fromIntegral <$> size o "regular") v

quotKind :: T.Text -> Parser QuotKind
quotKind "type" = pure QType
quotKind "ctor" = pure QMake
quotKind "lift" = pure QLift
quotKind "ind" = pure QInd
quotKind _ = fail "unknown quotient kind"

singletonQuot :: Header -> QuotKind -> Decl
singletonQuot h k = Quotients [(h,k)]
```

入出力と検査は別に呼び出せる。メタデータを確認した後、行番号付きの
宣言をカーネルに渡す。商型の四つの記述は一つのグループにする。

```haskell
checkExport :: B.ByteString -> Result ()
checkExport input = decodeExport input >>= checkDeclarations

checkExportWith :: (s -> Decl -> Result s) -> s -> B.ByteString -> Result ()
checkExportWith add initial input = decodeExport input >>= checkDeclarationsWith add initial

decodeExport :: B.ByteString -> Result [(Int, Decl, S.Set Name)]
decodeExport input = case BC.lines input of
  [] -> Left (Invalid "empty export")
  first : rest -> around "line 1" (parse first metadata) >>= \version ->
    if version /= ("3.1.0" :: T.Text) then Left (Unsupported ("export format " ++ T.unpack version))
    else groupQuotients . reverse . snd <$> foldM add (initial, []) (zip [2..] rest)
  where
    initial = Tables (M.singleton 0 Anonymous) (M.singleton 0 Zero) M.empty
    metadata = record (\o -> o .: "meta" >>= record
      (\m -> m .: "format" >>= record (\f -> f .: "version")))
    parse bs parser = either (Left . Invalid) Right (eitherDecode bs >>= parseEither parser)
    add (tables@(Tables ns ls es), ds) (line, inputLine) =
      around ("line " ++ show line) (parse inputLine (parseRow tables) >>= \result ->
        case result of
          NameRow i n -> (\new -> (Tables new ls es, ds)) <$> insert i n ns
          LevelRow i l -> (\new -> (Tables ns new es, ds)) <$> insert i l ls
          ExprRow i (names, expr) -> names `seq` expr `seq`
            ((\new -> (Tables ns ls new, ds)) <$> insert i (names, atSource i expr) es)
          DeclRow (names, d) -> Right (tables, (line, d, names) : ds))
    insert i value table = M.insert i value table <$ require "duplicate table ID" (M.notMember i table)

groupQuotients :: [(Int, Decl, S.Set Name)] -> [(Int, Decl, S.Set Name)]
groupQuotients ds = case [(i,q) | (i, Quotients qs, _) <- ds, q <- qs] of
  [] -> ds
  group@((line,_) : _) -> (line, Quotients (map snd group), S.singleton (named "Eq")) :
    [entry | entry@(_,d,_) <- ds, nonQuotient d]
  where
    nonQuotient (Quotients _) = False
    nonQuotient _ = True
```

<!-- vim: set filetype=markdown : -->
