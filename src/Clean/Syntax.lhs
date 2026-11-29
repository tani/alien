    {- -*- mode: markdown; -*- -}

# 項と束縛

Lean の型と証明を同じ項として表す。束縛変数の番号は、出現位置から
束縛までの距離である。型検査中に開いた束縛には局所変数を使う。
局所変数は輸出形式には現れない。

```haskell
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE MagicHash #-}
module Clean.Syntax
  ( Name(..), named, Level(..)
  , Expr(Bound, Local, Sort, Const, App, Lam, Pi, Let, Proj, NatLit, StrLit)
  , loose, hasLocal, delayed, share, forget, sourceLocation, atSource, SourceGraph, sourceGraph, shareSource
  , Telescope, Result, Failure(..), Safety(..), QuotKind(..)
  , Header(..), Family(..), Constructor(..), Rule(..), Recursor(..), ReducibilityHint(..)
  , Decl(Axiom, Definition, DefinitionWithHint, Theorem, Opaque, Mutual, Quotients, Inductive)
  , Kind(..)
  , apps, spine, spineOnto, children, stringLiteralNames, under, liftBy, instantiate, instantiateMany, openLocals
  , prepareBeta, plannedBeta, abstract, bind, pis, lams, at, require, found, around
  ) where

import qualified Data.Map.Strict as M
import Data.Maybe (fromMaybe, isJust)
import Data.Text (Text)
import qualified Data.Text as T
import GHC.Exts (isTrue#, reallyUnsafePtrEquality#)
import Numeric.Natural (Natural)

data Name = Anonymous | Segment Name Text | Number Name Natural
  deriving (Eq, Ord, Show)

named :: Text -> Name
named = foldl' Segment Anonymous . T.splitOn "."

stringLiteralNames :: Text -> [Name]
stringLiteralNames text = if T.null text then empty else nonempty
  where
    empty = map named ["String", "String.ofList", "List.nil"]
    nonempty = empty ++ map named ["List.cons", "Char.ofNat"]

data Level = Zero | Succ Level | Max Level Level | IMax Level Level | Param Name
  deriving (Eq, Ord, Show)

data Expr = Expr Natural Bool (Maybe Expr) Form (Maybe (Maybe Expr)) (Maybe Annotation)

-- A saturated plan consumes its substitution arguments and prepends the
-- body spine to the caller's remaining arguments.
type BetaPlan = [Expr] -> [Expr] -> (Expr, [Expr])

data Annotation = Source Natural Int | Compiled (Maybe Annotation) (Int, BetaPlan)

data Form
  = FBound Natural | FLocal Int | FSort Level | FConst Name [Level]
  | FApp Expr Expr | FLam Expr Expr | FPi Expr Expr | FLet Expr Expr Expr
  | FProj Name Natural Expr | FNatLit Natural | FStrLit Text
  deriving (Eq, Show)

instance Eq Expr where
  -- 輸出項が同じ Form を共有していれば、その内部の走査を省ける。
  Expr _ _ _ a _ (Just _) == Expr _ _ _ b _ (Just _)
    | isTrue# (reallyUnsafePtrEquality# a b) = True
  Expr _ _ _ a _ _ == Expr _ _ _ b _ _ = a == b

instance Show Expr where
  showsPrec p (Expr _ _ _ f _ _) = showsPrec p f

pattern Bound :: Natural -> Expr
pattern Bound i <- Expr _ _ _ (FBound i) _ _ where Bound i = form (FBound i)
pattern Local :: Int -> Expr
pattern Local i <- Expr _ _ _ (FLocal i) _ _ where Local i = form (FLocal i)
pattern Sort :: Level -> Expr
pattern Sort u <- Expr _ _ _ (FSort u) _ _ where Sort u = form (FSort u)
pattern Const :: Name -> [Level] -> Expr
pattern Const n ls <- Expr _ _ _ (FConst n ls) _ _ where Const n ls = form (FConst n ls)
pattern App, Lam, Pi :: Expr -> Expr -> Expr
pattern App f a <- Expr _ _ _ (FApp f a) _ _ where App f a = form (FApp f a)
pattern Lam a b <- Expr _ _ _ (FLam a b) _ _ where Lam a b = form (FLam a b)
pattern Pi a b <- Expr _ _ _ (FPi a b) _ _ where Pi a b = form (FPi a b)
pattern Let :: Expr -> Expr -> Expr -> Expr
pattern Let a b c <- Expr _ _ _ (FLet a b c) _ _ where Let a b c = form (FLet a b c)
pattern Proj :: Name -> Natural -> Expr -> Expr
pattern Proj n i a <- Expr _ _ _ (FProj n i a) _ _ where Proj n i a = form (FProj n i a)
pattern NatLit :: Natural -> Expr
pattern NatLit n <- Expr _ _ _ (FNatLit n) _ _ where NatLit n = form (FNatLit n)
pattern StrLit :: Text -> Expr
pattern StrLit x <- Expr _ _ _ (FStrLit x) _ _ where StrLit x = form (FStrLit x)
{-# COMPLETE Bound, Local, Sort, Const, App, Lam, Pi, Let, Proj, NatLit, StrLit #-}

loose :: Expr -> Natural
loose (Expr n _ _ _ _ _) = n

hasLocal :: Expr -> Bool
hasLocal (Expr _ b _ _ _ _) = b

form :: Form -> Expr
form f = case f of
  FBound i -> build (i + 1) False False
  FLocal _ -> build 0 True False
  FApp a b -> combine (loose b) a b
  FLam a b -> binder a b
  FPi a b -> binder a b
  FLet a v b -> build (loose a `max` loose v `max` below (loose b))
    (hasLocal a || hasLocal v || hasLocal b) (shared a || shared v || shared b)
  FProj _ _ a -> build (loose a) (hasLocal a) (shared a)
  _ -> build 0 False False
  where
    build n locals sharing = Expr n locals erased f Nothing Nothing
      where
        erased = if sharing then Just (under (const forget) 0 bare) else Nothing
        bare = Expr n locals Nothing f Nothing Nothing
    binder a b = combine (below (loose b)) a b
    combine n a b = build (loose a `max` n) (hasLocal a || hasLocal b) (shared a || shared b)
    below 0 = 0
    below n = n - 1

shared :: Expr -> Bool
shared (Expr _ _ erased _ _ _) = isJust erased

delayed :: Expr -> Maybe (Maybe Expr)
delayed (Expr _ _ _ _ v _) = v

share :: (Expr -> Maybe Expr) -> Expr -> Expr
share reduce t@(Expr n b _ f Nothing origin) = Expr n b (Just (forget t)) f (Just (reduce t)) origin
share _ t = t

forget :: Expr -> Expr
forget t@(Expr _ _ erased _ _ _) = fromMaybe t erased

sourceLocation :: Expr -> Maybe (Natural,Int)
sourceLocation (Expr _ _ _ _ _ location) = location >>= source
  where
    source (Source i w) = Just (i,w)
    source (Compiled old _) = old >>= source

atSource :: Natural -> Expr -> Expr
atSource i t@(Expr n b d f v _) =
  Expr n b d f v (Just (Source i (min sourceLimit (1 + sum (map cost (children t))))))
  where cost = maybe 1 snd . sourceLocation

children :: Expr -> [Expr]
children (App f a) = [f,a]
children (Lam a b) = [a,b]
children (Pi a b) = [a,b]
children (Let a v b) = [a,v,b]
children (Proj _ _ a) = [a]
children _ = []

sourceLimit :: Int
sourceLimit = 1000000

-- 輸出行にある項番号は一つの入力の中で一意である。
newtype SourceGraph = SourceGraph (M.Map Natural Expr)

sourceGraph :: Expr -> Maybe SourceGraph
sourceGraph root
  | Just (_, weight) <- sourceLocation root, weight == sourceLimit =
      Just (SourceGraph (collect M.empty root))
  | otherwise = Nothing
  where
    collect known e = case sourceLocation e of
      Just (i, _) | M.member i known -> known
                  | otherwise -> foldl' collect (M.insert i e known) (children e)
      Nothing -> foldl' collect known (children e)

shareSource :: Maybe SourceGraph -> (Expr -> a) -> Expr -> a
shareSource Nothing f = f
shareSource (Just (SourceGraph nodes)) f = reuse
  where
    results = trie (\i -> f <$> M.lookup i nodes)
    reuse e
      | Just (i, weight) <- sourceLocation e, weight >= 8
      , Just result <- lookupTrie i results = result
      | otherwise = f e

-- Compile the body once per shared universe instance. The plan is lazy:
-- only the parts demanded by reduction will inspect their subterms.
prepareBeta :: Expr -> Expr
prepareBeta e@(Lam _ _) = withPlan (lambdaPlan 0 e) e
prepareBeta e = e

withPlan :: (Int, BetaPlan) -> Expr -> Expr
withPlan plan (Expr n b d f v origin) = Expr n b d f v (Just (Compiled origin plan))

plannedBeta :: (Expr -> Expr) -> Expr -> [Expr] -> Maybe (Expr, [Expr])
plannedBeta suspend (Expr _ _ _ _ _ (Just (Compiled _ (k, apply)))) args =
  apply (map suspend args) <$> remaining k args
  where
    remaining 0 xs = Just xs
    remaining n (_:xs) = remaining (n-1) xs
    remaining _ [] = Nothing
plannedBeta _ _ _ = Nothing

-- Outer and inner arguments are in application order (outermost first).
lambdaPlan :: Int -> Expr -> (Int, BetaPlan)
lambdaPlan outer = peel 0
  where
    peel k (Lam _ body) = peel (k+1) body
    peel k body = (k, compileBody (outer+k) body)

compileBody :: Int -> Expr -> BetaPlan
compileBody arity body = headPlan body (const id)
  where
    headPlan e@(App f a) push | loose e > 0 =
      let argument = term 0 a
      in headPlan f (\args rest -> argument args : push args rest)
    headPlan e push = let h = term 0 e in \args rest -> (h args, push args rest)

    term d e | loose e <= fromIntegral d = pure e
    term d (Bound i)
      | slot < fromIntegral arity = liftBy d . (!! (arity - 1 - fromIntegral slot))
      | otherwise = pure (Bound (i - fromIntegral arity))
      where slot = i - fromIntegral d
    term d (App f a) = App <$> term d f <*> term d a
    term d (Pi a b) = Pi <$> term d a <*> term (d+1) b
    term d (Let a v b) = Let <$> term d a <*> term d v <*> term (d+1) b
    term d (Proj n i a) = Proj n i <$> term d a
    term d e@(Lam a b)
      | d == 0 =
          let (k, apply) = lambdaPlan arity e
              attach outer = withPlan (k, \inner -> apply (take arity outer ++ inner))
          in attach <$> id <*> rebuilt
      | otherwise = rebuilt
      where rebuilt = Lam <$> term d a <*> term (d+1) b
    term _ e = pure e

type Telescope = [(Int, Expr)]
type Result = Either Failure

data Failure = Invalid String | Unsupported String deriving (Eq, Show)
data Safety = Safe | Unsafe | Partial deriving (Eq, Show)
data QuotKind = QType | QMake | QLift | QInd deriving (Eq, Show)

data Header = Header
  { name :: Name, levelParams :: [Name], typeOf :: Expr, safety :: Safety }
  deriving (Eq, Show)

data Family = Family Header Int Int [Name] [Name] Int Bool Bool
  deriving (Eq, Show)
data Constructor = Constructor Header Name Int Int Int deriving (Eq, Show)
data Rule a = Rule Name Int a deriving (Eq, Show, Functor)
data Recursor a = Recursor Header [Name] Int Int Int Int Bool [Rule a]
  deriving (Eq, Show, Functor)

-- 展開の優先度が高いヒントほど大きい。
data ReducibilityHint = OpaqueHint | Regular Natural | Abbrev
  deriving (Eq, Ord, Show)

data Decl
  = Axiom Header | DefinitionWithHint Header ReducibilityHint Expr | Theorem Header Expr
  | Opaque Header Expr | Mutual [Decl] | Quotients [(Header, QuotKind)]
  | Inductive [Family] [Constructor] [Recursor Expr]
  deriving (Eq, Show)

pattern Definition :: Header -> Expr -> Decl
pattern Definition h value <- DefinitionWithHint h _ value where
  Definition h value = DefinitionWithHint h OpaqueHint value

{-# COMPLETE Axiom, Definition, Theorem, Opaque, Mutual, Quotients, Inductive #-}

data Kind
  = Postulate | Transparent ReducibilityHint ([Level] -> Expr) | Sealed | IsFamily Family
  | IsConstructor Constructor | IsRecursor (Recursor ([Level] -> Expr)) | IsQuot QuotKind

apps :: Expr -> [Expr] -> Expr
apps = foldl' App

spine :: Expr -> (Expr, [Expr])
spine = spineOnto []

spineOnto :: [Expr] -> Expr -> (Expr, [Expr])
spineOnto args (App f a) = spineOnto (a : args) f
spineOnto args headExpr = (headExpr, args)
```

置換が束縛を通過すると、置換対象の番号と、挿入する項の自由な番号が
どちらも一つ深くなる。同じ深さに挿入する項は、持ち上げた結果を
共有する。また各項に裸の添字の範囲を持たせる。訪問中の深さに
その範囲が収まる部分式には置換対象がないので、元の項を再利用する。
束縛の型、let の値、射影対象も同じ走査で扱う。
輸出された項の展開が大きい場合、同じ開き方で参照される部分式は
行番号と内部の束縛の深さごとに結果を共有する。表は参照された場所だけ
遅延評価で作る。一つの表に入る結果はすべて同じ局所変数列で開く。

```haskell
under :: (Int -> Expr -> Expr) -> Int -> Expr -> Expr
under f d expr = case expr of
  App a b -> App (f d a) (f d b)
  Lam a b -> Lam (f d a) (f (d + 1) b)
  Pi a b -> Pi (f d a) (f (d + 1) b)
  Let a b c -> Let (f d a) (f d b) (f (d + 1) c)
  Proj n i a -> Proj n i (f d a)
  _ -> expr

liftBy :: Int -> Expr -> Expr
liftBy 0 = id
liftBy amount = go 0 where
  go d (Bound i) | i >= fromIntegral d = Bound (i + fromIntegral amount)
  go d e | loose e <= fromIntegral d = e
         | otherwise = under go d e

instantiate :: Expr -> Expr -> Expr
instantiate arg = go 0 where
  lifted = iterate (liftBy 1) arg
  go d (Bound i)
    | i == fromIntegral d = fromMaybe arg (at d lifted)
    | i > fromIntegral d = Bound (i - 1)
  go d e | loose e <= fromIntegral d = e
         | otherwise = under go d e

instantiateMany :: [Expr] -> Expr -> Expr
instantiateMany [] = id
instantiateMany [e] = instantiate e
instantiateMany values = go 0
  where
    count = fromIntegral (length values)
    lifted = iterate (map (liftBy 1)) values
    go d e | loose e <= fromIntegral d = e
    go d (Bound i)
      | i < depth + count
      , Just replacement <- at d lifted >>= at (fromIntegral (i - depth)) = replacement
      | otherwise = Bound (i - count)
      where depth = fromIntegral d
    go d e = under go d e

openLocals :: Maybe SourceGraph -> [Int] -> Expr -> Expr
openLocals _ [] = id
openLocals graph locals = open 0
  where
    count = fromIntegral (length locals)
    open d e
      | loose e <= fromIntegral d = e
      | Just reuse <- at d replacements = reuse e
      | otherwise = replace d e
    replacements = case graph of
      Just _ -> [shareSource graph (replace d) | d <- [0..]]
      Nothing -> []
    replace d (Bound i)
      | i < fromIntegral d + count
      , Just j <- at (fromIntegral (i - fromIntegral d)) locals = Local j
      | otherwise = Bound (i - count)
    replace d e = under open d e

data Trie a = Trie a (Trie a) (Trie a)

trie :: (Natural -> a) -> Trie a
trie f = Trie (f 0) (trie (f . (+1) . (*2))) (trie (f . (+2) . (*2)))

lookupTrie :: Natural -> Trie a -> a
lookupTrie 0 (Trie a _ _) = a
lookupTrie n (Trie _ odds evens) =
  lookupTrie ((n - 1) `div` 2) (if odd n then odds else evens)

abstract :: Int -> Expr -> Expr
abstract var = go 0 where
  go d (Local i) | i == var = Bound (fromIntegral d)
  go d (Bound i) | i >= fromIntegral d = Bound (i + 1)
  go d e | loose e <= fromIntegral d, not (hasLocal e) = e
         | otherwise = under go d e

bind :: (Expr -> Expr -> Expr) -> Telescope -> Expr -> Expr
bind binder tel body = foldr (\(i, ty) rest -> binder ty (abstract i rest)) body tel

pis, lams :: Telescope -> Expr -> Expr
pis = bind Pi
lams = bind Lam

at :: Int -> [a] -> Maybe a
at i xs | i >= 0, x : _ <- drop i xs = Just x
at _ _ = Nothing

require :: String -> Bool -> Result ()
require message condition = if condition then Right () else Left (Invalid message)

found :: String -> Maybe a -> Result a
found message = maybe (Left (Invalid message)) Right

around :: String -> Result a -> Result a
around context = either (Left . addContext) Right where
  addContext (Invalid s) = Invalid (context ++ ": " ++ s)
  addContext (Unsupported s) = Unsupported (context ++ ": " ++ s)
```

<!-- vim: set filetype=markdown : -->
