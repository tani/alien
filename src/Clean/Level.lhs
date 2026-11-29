    {- -*- mode: markdown; -*- -}

# 宇宙レベルを比較する

`imax a b` は `b` がゼロならゼロ、それ以外なら `max a b` になる。
右辺のゼロ判定に現れる変数だけを分岐させる。各分岐で、式全体は
定数と「変数に定数を足したもの」の最大値になる。

```haskell
module Clean.Level where

import Clean.Syntax
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Numeric.Natural (Natural)

params :: Level -> S.Set Name
params Zero = S.empty
params (Param n) = S.singleton n
params (Succ a) = params a
params (Max a b) = params a <> params b
params (IMax a b) = params a <> params b

replaceLevel :: M.Map Name Level -> Level -> Level
replaceLevel env level = case level of
  Zero -> Zero
  Param n -> M.findWithDefault level n env
  Succ a -> Succ (go a)
  Max a b -> Max (go a) (go b)
  IMax a b -> IMax (go a) (go b)
  where go = replaceLevel env

substituteLevels :: [Name] -> [Level] -> Expr -> Expr
substituteLevels ns ls
  | null ns || map Param ns == ls = id
  | otherwise = go 0
  where
    f = replaceLevel (M.fromList (zip ns ls))
    go _ (Sort u) = Sort (f u)
    go _ (Const n us) = Const n (map f us)
    go d e = under go d e

```

透明な定義と recursor の計算規則では、宇宙代入後の右辺を共有する。
宇宙引数が三つ以下なら、各引数が 0 または 1 の場合を遅延評価の二分木に置く。
一般の宇宙引数には通常の置換を使う。

```haskell
data SmallInstances a = Instance a | Instances (SmallInstances a) (SmallInstances a)

levelInstances :: Header -> Expr -> [Level] -> Expr
levelInstances h e
  | null names = const (prepareBeta e)
  | length names > 3 = substitute
  | otherwise = \levels -> maybe (substitute levels) id (atLevels levels table)
  where
    names = levelParams h
    substitute levels = substituteLevels names levels e
    table = build names []
    build [] seen = Instance (prepareBeta (substitute (reverse seen)))
    build (_:ns) seen = Instances (build ns (Zero:seen)) (build ns (Succ Zero:seen))
    atLevels [] (Instance result) = Just result
    atLevels (Zero:us) (Instances l _) = atLevels us l
    atLevels (Succ Zero:us) (Instances _ r) = atLevels us r
    atLevels _ _ = Nothing

positive :: S.Set Name -> Level -> Bool
positive _ Zero = False
positive xs (Param n) = S.member n xs
positive _ (Succ _) = True
positive xs (Max a b) = positive xs a || positive xs b
positive xs (IMax _ b) = positive xs b

zeroVariables :: Level -> Maybe (S.Set Name)
zeroVariables Zero = Just S.empty
zeroVariables (Param n) = Just (S.singleton n)
zeroVariables (Succ _) = Nothing
zeroVariables (Max a b) = (<>) <$> zeroVariables a <*> zeroVariables b
zeroVariables (IMax _ b) = zeroVariables b

branches :: Level -> S.Set Name
branches (Succ a) = branches a
branches (Max a b) = branches a <> branches b
branches (IMax a b) = maybe S.empty id (zeroVariables b) <> branches a <> branches b
branches _ = S.empty

pieces :: S.Set Name -> S.Set Name -> Level -> [(Maybe Name, Natural)]
pieces zeros positives level = case level of
  Zero -> [(Nothing, 0)]
  Param n | S.member n zeros -> [(Nothing, 0)]
          | otherwise -> [(Just n, if S.member n positives then 1 else 0)]
  Succ a -> [(n, k + 1) | (n, k) <- go a]
  Max a b -> go a ++ go b
  IMax a b | positive positives b -> go a ++ go b
           | otherwise -> go Zero
  where go = pieces zeros positives
```

下界の定数は、すべての正の変数を最小値に置いた場合で比較できる。
変数を含む成分には同じ変数の成分が要る。その変数だけを任意に
大きくできるからである。

```haskell
levelLE :: Level -> Level -> Bool
levelLE a b
  | a == b = True
  | otherwise = all compareCase (S.powerSet choices)
  where
    choices = branches a <> branches b
    compareCase xs = all covered (normalize a)
      where
        normalize = pieces (S.difference choices xs) xs
        right = normalize b
        covered (Nothing, k) = any ((>= k) . snd) right
        covered (Just n, k) = any (\(v, j) -> v == Just n && j >= k) right

levelEq :: Level -> Level -> Bool
levelEq a b = levelLE a b && levelLE b a

isZero :: Level -> Bool
isZero a = levelLE a Zero

evalLevel :: (Name -> Natural) -> Level -> Natural
evalLevel env level = case level of
  Zero -> 0
  Param n -> env n
  Succ a -> 1 + go a
  Max a b -> max (go a) (go b)
  IMax a b -> case go b of
    0 -> 0
    k -> max (go a) k
  where go = evalLevel env
```

<!-- vim: set filetype=markdown : -->
