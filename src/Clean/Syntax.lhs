    {- -*- mode: markdown; -*- -}

# 項と束縛

Lean の型と証明を同じ項として表す。束縛変数の番号は、出現位置から
束縛までの距離である。型検査中に開いた束縛には局所変数を使う。
局所変数は輸出形式には現れない。

```haskell
module Clean.Syntax where

import Data.Text (Text)
import qualified Data.Text as T
import Numeric.Natural (Natural)

data Name = Anonymous | Segment Name Text | Number Name Natural
  deriving (Eq, Ord, Show)

named :: Text -> Name
named = foldl Segment Anonymous . T.splitOn (T.pack ".")

data Level = Zero | Succ Level | Max Level Level | IMax Level Level | Param Name
  deriving (Eq, Ord, Show)

data Expr
  = Bound Natural | Local Int | Sort Level | Const Name [Level]
  | App Expr Expr | Lam Expr Expr | Pi Expr Expr | Let Expr Expr Expr
  | Proj Name Natural Expr | NatLit Natural | StrLit Text
  deriving (Eq, Show)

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
data Rule = Rule Name Int Expr deriving (Eq, Show)
data Recursor = Recursor Header [Name] Int Int Int Int Bool [Rule]
  deriving (Eq, Show)

data Decl
  = Axiom Header | Definition Header Expr | Theorem Header Expr
  | Opaque Header Expr | Mutual [Decl] | Quotients [(Header, QuotKind)]
  | Inductive [Family] [Constructor] [Recursor]
  deriving (Eq, Show)

data Kind
  = Postulate | Transparent Expr | Sealed | IsFamily Family
  | IsConstructor Constructor | IsRecursor Recursor | IsQuot QuotKind
  deriving (Eq, Show)

apps :: Expr -> [Expr] -> Expr
apps = foldl App

spine :: Expr -> (Expr, [Expr])
spine = go [] where
  go args (App f a) = go (a : args) f
  go args headExpr = (headExpr, args)
```

置換が束縛を通過すると、置換対象の番号と、挿入する項の自由な番号が
どちらも一つ深くなる。束縛の型、let の値、射影対象も同じ走査で扱う。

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
liftBy amount = go 0 where
  go d (Bound i) | i >= fromIntegral d = Bound (i + fromIntegral amount)
  go d e = under go d e

instantiate :: Expr -> Expr -> Expr
instantiate arg = go 0 where
  go d (Bound i)
    | i == fromIntegral d = liftBy d arg
    | i > fromIntegral d = Bound (i - 1)
  go d e = under go d e

abstract :: Int -> Expr -> Expr
abstract var = go 0 where
  go d (Local i) | i == var = Bound (fromIntegral d)
  go d (Bound i) | i >= fromIntegral d = Bound (i + 1)
  go d e = under go d e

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
