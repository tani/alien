    {- -*- mode: markdown; -*- -}

# 輸出された環境を読む

NDJSON の行が参照する番号は、名前・宇宙・項の三つの表で解決する。
名前の匿名要素とゼロレベルは予約番号 0 で表す。表の番号は項に
持ち込まず、各行を読んだ時点で解決する。

```haskell
{-# LANGUAGE OverloadedStrings #-}
module Clean.Export (checkExport) where

import Clean.Declaration (checkDeclarations)
import Clean.Syntax
import Control.Monad (foldM)
import Data.Aeson (Object, Value(Array, String), FromJSON(parseJSON), eitherDecode, withObject, (.:))
import Data.Aeson.Key (Key)
import qualified Data.Aeson.KeyMap as KM
import Data.Aeson.Types (Parser, parseEither)
import qualified Data.ByteString.Lazy as B
import qualified Data.ByteString.Lazy.Char8 as BC
import qualified Data.Map.Strict as M
import qualified Data.Text as T
import Numeric.Natural (Natural)

data Tables = Tables (M.Map Natural Name) (M.Map Natural Level) (M.Map Natural Expr)
data Row
  = NameRow Natural Name | LevelRow Natural Level | ExprRow Natural Expr | DeclRow Decl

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
      "bvar" -> Bound <$> fromValue val
      "sort" -> Sort <$> (nat val >>= l)
      "const" -> record (\x -> Const <$> ref n x "name" <*> refs l x "us") val
      "app" -> record (\x -> App <$> ref e x "fn" <*> ref e x "arg") val
      "lam" -> record (binder Lam) val
      "forallE" -> record (binder Pi) val
      "letE" -> record (\x -> Let <$> ref e x "type" <*> ref e x "value" <*> ref e x "body") val
      "proj" -> record (\x -> Proj <$> ref n x "typeName" <*> x .: "idx" <*> ref e x "struct") val
      "natVal" -> NatLit <$> (fromValue val >>= decimal)
      "strVal" -> StrLit <$> fromValue val
      "mdata" -> record (\x -> ref e x "expr") val
      _ -> fail "unknown expression variant"
    binder form x = form <$> ref e x "type" <*> ref e x "body"
```

宣言に含まれる入力上の型や計算規則は、そのまま検査済み環境の情報に
ならない。デコーダはこれらを型のあるレコードとして後段に渡す。

```haskell
parseDeclaration :: Tables -> Key -> Value -> Parser Decl
parseDeclaration (Tables ns _ es) key val = case (key, val) of
  ("def", Array vs) -> Mutual <$> traverse (record defn) (foldr (:) [] vs)
  ("def", _) -> record defn val
  ("axiom", _) -> record (fmap Axiom . header unsafeFlag) val
  ("thm", _) -> record (\x -> Theorem <$> header (const (pure Safe)) x <*> ref e x "value") val
  ("opaque", _) -> record (\x -> Opaque <$> header unsafeFlag x <*> ref e x "value") val
  ("quot", _) -> record (\x -> singletonQuot <$> header (const (pure Safe)) x <*> (x .: "kind" >>= quotKind)) val
  ("inductive", _) -> record (\x ->
    Inductive <$> objects x "types" family <*> objects x "ctors" ctor <*> objects x "recs" recursor) val
  _ -> fail "unknown declaration variant"
  where
    n = tableEntry "name ID" ns
    e = tableEntry "expression ID" es
    header flag o = Header <$> ref n o "name" <*> refs n o "levelParams" <*>
      ref e o "type" <*> flag o
    unsafeFlag o = (\b -> if b then Unsafe else Safe) <$> o .: "isUnsafe"
    defn o = (o .: "hints" >>= hints) *>
      (Definition <$> header (\x -> x .: "safety" >>= defSafety) o <*> ref e o "value")
    family o = Family <$> header unsafeFlag o <*> size o "numParams" <*> size o "numIndices" <*>
      refs n o "all" <*> refs n o "ctors" <*> size o "numNested" <*> o .: "isRec" <*> o .: "isReflexive"
    ctor o = Constructor <$> header unsafeFlag o <*> ref n o "induct" <*> size o "cidx" <*>
      size o "numParams" <*> size o "numFields"
    recursor o = Recursor <$> header unsafeFlag o <*> refs n o "all" <*>
      size o "numParams" <*> size o "numIndices" <*> size o "numMotives" <*> size o "numMinors" <*>
      o .: "k" <*> objects o "rules" rule
    rule o = Rule <$> ref n o "ctor" <*> size o "nfields" <*> ref e o "rhs"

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

hints :: Value -> Parser ()
hints (String "opaque") = pure ()
hints (String "abbrev") = pure ()
hints v = record (\o -> () <$ size o "regular") v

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
checkExport input = case BC.lines input of
  [] -> Left (Invalid "empty export")
  first : rest -> around "line 1" (parse first metadata) >>= \version ->
    if version /= ("3.1.0" :: T.Text) then Left (Unsupported ("export format " ++ T.unpack version))
    else foldM add (initial, []) (zip [2..] rest) >>= \(_, ds) ->
      checkDeclarations (groupQuotients (reverse ds))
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
          ExprRow i e -> (\new -> (Tables ns ls new, ds)) <$> insert i e es
          DeclRow d -> Right (tables, (line,d) : ds))
    insert i value table = M.insert i value table <$ require "duplicate table ID" (M.notMember i table)

groupQuotients :: [(Int, Decl)] -> [(Int, Decl)]
groupQuotients ds = case [(i,q) | (i, Quotients qs) <- ds, q <- qs] of
  [] -> ds
  group@((line,_) : _) -> (line, Quotients (map snd group)) : [(i,d) | (i,d) <- ds, ordinary d]
  where
    ordinary (Quotients _) = False
    ordinary _ = True
```

<!-- vim: set filetype=markdown : -->
