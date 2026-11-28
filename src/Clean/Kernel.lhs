    {- -*- mode: markdown; -*- -}

# 型の推論と変換

大域環境には検査済みの宣言を置く。局所文脈を一つ広げるときは、
束縛の本体を新しい局所変数で開く。let の値も局所文脈に記録し、
その変数の値が必要になったときに簡約する。

```haskell
{-# LANGUAGE OverloadedStrings #-}
module Clean.Kernel where

import Clean.Level
import Clean.Syntax
import Data.Bits ((.&.), (.|.), xor, shiftL, shiftR)
import Data.Char (ord)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import qualified Data.Text as T
import Numeric.Natural (Natural)

type Env = M.Map Name (Header, Kind)
data Context = Context Safety [Name] Telescope [(Int, Expr)]

context :: Header -> Context
context h = Context (safety h) (levelParams h) [] []

fresh :: Context -> Int
fresh (Context _ _ [] _) = 0
fresh (Context _ _ ((i, _) : _) _) = i + 1

extend :: Context -> Expr -> Context
extend c@(Context s us locals defs) a = Context s us ((fresh c, a) : locals) defs

extendLet :: Context -> Expr -> Expr -> Context
extendLet c a v = case extend c a of
  Context s us locals defs -> Context s us locals ((fresh c, v) : defs)

inScope :: Context -> Level -> Bool
inScope (Context _ us _ _) u = params u `S.isSubsetOf` S.fromList us

constant :: T.Text -> Expr
constant n = Const (named n) []

lookupConst :: Env -> Name -> Result (Header, Kind)
lookupConst env n = found ("undeclared constant " ++ show n) (M.lookup n env)
```

適用では、関数の型を Π 型まで簡約する。引数の型が定義的に等しければ、
余域の束縛を引数で置換できる。Π 型の宇宙は、余域が命題のとき
命題になるため、最大値の代わりに imax を使う。

```haskell
infer :: Env -> Context -> Expr -> Result Expr
infer = inferWith True

inferWith :: Bool -> Env -> Context -> Expr -> Result Expr
inferWith verify env c@(Context mode _ locals _) expr = case expr of
  Bound _ -> Left (Invalid "unbound de Bruijn index")
  Local j -> found "unbound local variable" (lookup j locals)
  Sort u -> Sort (Succ u) <$ require "undeclared universe parameter" (inScope c u)
  Const n us -> lookupConst env n >>= \(h, _) ->
    substituteLevels (levelParams h) us (typeOf h) <$
      (require "wrong number of universe arguments" (length us == length (levelParams h)) *>
       require "undeclared universe parameter" (all (inScope c) us) *>
       require ("forbidden reference to " ++ show n)
         (mode == Unsafe || safety h == Safe || (mode == Partial && safety h == Partial)))
  App f a -> synth c f >>= \ft -> case whnf env c ft of
    Pi t b -> instantiate a b <$ whenChecking (check env c a t)
    _ -> Left (Invalid ("function expected in application to " ++ show (fst (spine f))))
  Lam a b -> whenChecking (sort c a) *>
    (Pi a . abstract i <$> synth (extend c a) (instantiate (Local i) b))
  Pi a b -> Sort <$> (IMax <$> sort c a <*>
    sort (extend c a) (instantiate (Local i) b))
  Let a v b -> whenChecking (sort c a *> check env c v a) *>
    (instantiate v . abstract i <$> synth (extendLet c a v) (instantiate (Local i) b))
  Proj n j a -> projectionType verify env c n j a
  NatLit _ -> constant "Nat" <$ lookupConst env (named "Nat")
  StrLit _ -> constant "String" <$ lookupConst env (named "String")
  where
    i = fresh c
    synth = inferWith verify env
    sort = sortOfWith verify env
    whenChecking action = if verify then () <$ action else Right ()

sortOf :: Env -> Context -> Expr -> Result Level
sortOf = sortOfWith True

sortOfWith :: Bool -> Env -> Context -> Expr -> Result Level
sortOfWith verify env c e = inferWith verify env c e >>= \t -> case whnf env c t of
  Sort u -> Right u
  _ -> Left (Invalid "type expected")

check :: Env -> Context -> Expr -> Expr -> Result ()
check env c e expected = infer env c e >>= \actual ->
  require "type mismatch" (defEq env c actual expected)

telescope :: Env -> Context -> Expr -> (Telescope, Expr, Context)
telescope env c expr = case whnf env c expr of
  Pi a b -> let i = fresh c
                (xs, result, c') = telescope env (extend c a) (instantiate (Local i) b)
            in ((i, a) : xs, result, c')
  e -> ([], e, c)

projectionType :: Bool -> Env -> Context -> Name -> Natural -> Expr -> Result Expr
projectionType verify env c n j a = inferWith verify env c a >>= \ty ->
  case spine (whnf env c ty) of
    (Const m us, args) | m == n -> lookupConst env n >>= \(_, kind) -> case kind of
      IsFamily (Family _ np ni _ [ctor] _ _ _) | length args == np + ni ->
        lookupConst env ctor >>= \(h, _) ->
          sortOfWith verify env c ty >>= \u ->
            consume (take np args) (substituteLevels (levelParams h) us (typeOf h)) >>= field (isZero u) 0
      _ -> Left (Invalid "projection requires a single constructor")
    _ -> Left (Invalid "projection has the wrong structure type")
  where
    consume [] t = Right t
    consume (x : xs) t = case whnf env c t of
      Pi _ b -> consume xs (instantiate x b)
      _ -> Left (Invalid "malformed constructor telescope")
    field prop i t = case whnf env c t of
      Pi domain body
        | i == j -> domain <$ permitted prop domain
        | otherwise -> permitted (prop && mentionsBinder 0 body) domain *>
            field prop (i + 1) (instantiate (Proj n i a) body)
      _ -> Left (Invalid "projection index is out of range")
    permitted False _ = Right ()
    permitted True ty = sortOfWith verify env c ty >>= require "projection out of Prop" . isZero

mentionsBinder :: Natural -> Expr -> Bool
mentionsBinder d expr = case expr of
  Bound i -> i == d
  App a b -> mentionsBinder d a || mentionsBinder d b
  Pi a b -> mentionsBinder d a || mentionsBinder (d+1) b
  Lam a b -> mentionsBinder d a || mentionsBinder (d+1) b
  Let a b body -> mentionsBinder d a || mentionsBinder d b || mentionsBinder (d+1) body
  Proj _ _ a -> mentionsBinder d a
  _ -> False
```

弱頭簡約は、先頭の関数、定数、射影、recursor が計算できる間だけ進む。
帰納型の計算規則には、環境への追加時に導出した右辺を使う。変換中は
すでに型付けされた項の型を合成し、引数の検査を繰り返さない。

```haskell
whnf :: Env -> Context -> Expr -> Expr
whnf env c e = maybe e (whnf env c) (headStep env c e)

headStep :: Env -> Context -> Expr -> Maybe Expr
headStep env c@(Context _ _ _ defs) expr = case spine expr of
  (Local i, as) -> (\v -> apps v as) <$> lookup i defs
  (Lam _ body, a : as) -> Just (apps (instantiate a body) as)
  (Let _ v body, as) -> Just (apps (instantiate v body) as)
  (Proj n i target, as) ->
    let v = reduce target in case view v of
      (Const cn _, xs)
        | Just (_, IsConstructor (Constructor _ parent _ np _)) <- M.lookup cn env
        , parent == n, i < fromIntegral (length xs)
        , Just x <- at (np + fromIntegral i) xs -> Just (apps x as)
      _ | v /= target -> Just (apps (Proj n i v) as)
        | otherwise -> Nothing
  (Const n us, as) -> M.lookup n env >>= \(h, kind) -> step n h kind us as
  _ -> Nothing
  where
    reduce = whnf env c
    view lit@(StrLit _) = let (fn, args) = constructorView lit in spine (reduce (apps fn args))
    view e = constructorView e
    step n h kind us as = case kind of
      Transparent body -> case nativeNat reduce n as of
        Just result -> Just result
        Nothing -> Just (apps (substituteLevels (levelParams h) us body) as)
      IsRecursor (Recursor _ families np ni nm nb k rules) ->
        let prefix = np + nm + nb in case splitAt (prefix + ni) as of
          (xs, major : rest) ->
            let (headExpr, fields) = view (reduce major)
                ruleFor cn = case [r | r@(Rule rn _ _) <- rules, rn == cn] of
                  [Rule _ nf rhs] | length fields >= nf ->
                    Just (apps (substituteLevels (levelParams h) us rhs)
                      (take prefix xs ++ drop (length fields - nf) fields ++ rest))
                  _ -> Nothing
            in case headExpr of
              Const cn _ | Just result <- ruleFor cn -> Just result
              _ | [Rule expected nf rhs] <- rules
                , isStructureCtor env expected
                , Right ty <- inferWith False env c major
                , Just (cn, _, fs) <- structure env c ty major
                , cn == expected, nf == length fs
                , Right u <- sortOfWith False env c ty, not (isZero u) ->
                  Just (apps (substituteLevels (levelParams h) us rhs) (take prefix xs ++ fs ++ rest))
              _ | k, [Rule cn 0 rhs] <- rules
                , Right ty <- inferWith False env c major
                , (Const fam u, args) <- spine (reduce ty)
                , fam `elem` families
                , Right ctorTy <- inferWith False env c (apps (Const cn u) (take np args))
                , defEq env c ty ctorTy ->
                  Just (apps (substituteLevels (levelParams h) us rhs) (take prefix xs ++ rest))
              _ -> Nothing
          _ -> Nothing
      IsConstructor _ | n == named "Nat.succ", [x] <- as -> NatLit . (+1) <$> numeral (reduce x)
      IsQuot QLift -> quotient 5 3 as
      IsQuot QInd -> quotient 4 3 as
      _ -> Nothing
    quotient major fn as = case splitAt major as of
      (xs, target : rest)
        | (Const n _, [_, _, a]) <- spine (reduce target)
        , n == named "Quot.mk", Just f <- at fn xs -> Just (apps (App f a) rest)
      _ -> Nothing

constructorView :: Expr -> (Expr, [Expr])
constructorView (NatLit 0) = (constant "Nat.zero", [])
constructorView (NatLit n) = (constant "Nat.succ", [NatLit (n - 1)])
constructorView (StrLit s) = (constant "String.ofList", [chars s])
  where
    char = constant "Char"
    list n = Const (named n) [Zero]
    cons c cs = apps (list "List.cons") [char, App (constant "Char.ofNat") (NatLit (fromIntegral (ord c))), cs]
    chars = T.foldr cons (App (list "List.nil") char)
constructorView e = spine e

numeral :: Expr -> Maybe Natural
numeral (NatLit k) = Just k
numeral e | e == constant "Nat.zero" = Just 0
numeral _ = Nothing

nativeNat :: (Expr -> Expr) -> Name -> [Expr] -> Maybe Expr
nativeNat reduce n xs
  | [x, y] <- xs, Just op <- lookup n operations =
      numeral (reduce x) >>= \a -> numeral (reduce y) >>= op a
  | otherwise = Nothing
  where
    nat f a b = Just (NatLit (f a b))
    bool f a b = Just (constant (if f a b then "Bool.true" else "Bool.false"))
    operations = [(named key, f) | (key, f) <-
      [("Nat.add", nat (+)), ("Nat.sub", nat (\a b -> a - min a b)),
       ("Nat.mul", nat (*)), ("Nat.pow", nat (^)), ("Nat.gcd", nat gcd),
       ("Nat.mod", nat (\a b -> if b == 0 then a else mod a b)),
       ("Nat.div", nat (\a b -> if b == 0 then 0 else div a b)),
       ("Nat.beq", bool (==)), ("Nat.ble", bool (<=)),
       ("Nat.land", nat (.&.)), ("Nat.lor", nat (.|.)), ("Nat.xor", nat xor),
       ("Nat.shiftLeft", shiftLeft), ("Nat.shiftRight", shiftRight)]]
    shiftLeft a b
      | b <= fromIntegral (maxBound :: Int) = nat shiftL a (fromIntegral b)
      | otherwise = Nothing
    shiftRight a b
      | b <= fromIntegral (maxBound :: Int) = nat shiftR a (fromIntegral b)
      | otherwise = Just (NatLit 0)
```

変換は、頭部が同じ項の引数から比較する。形だけで決まらなければ
頭部を簡約して比較する。証明無関係性は両方の型が同じ命題であることに依存する。

```haskell
isStructureCtor :: Env -> Name -> Bool
isStructureCtor env n = case M.lookup n env of
  Just (_, IsConstructor (Constructor _ f _ _ _)) -> case M.lookup f env of
    Just (_, IsFamily (Family _ _ 0 _ [_] _ False _)) -> True
    _ -> False
  _ -> False

structure :: Env -> Context -> Expr -> Expr -> Maybe (Name,[Expr],[Expr])
structure env c ty term = case spine (whnf env c ty) of
  (Const f _, ps)
    | Just (_, IsFamily (Family _ np 0 _ [ctor] _ False _)) <- M.lookup f env
    , Just (_, IsConstructor (Constructor _ parent _ _ nf)) <- M.lookup ctor env
    , parent == f, length ps == np ->
      Just (ctor,ps,[Proj f (fromIntegral i) term | i <- [0..nf-1]])
  _ -> Nothing

defEq :: Env -> Context -> Expr -> Expr -> Bool
defEq env c a b =
  congruent a b || congruent x y || eta x y || eta y x
  || proofIrrelevant || structEta x y || structEta y x || unitEta
  where
    x = whnf env c a
    y = whnf env c b
    eq = defEq env c
    congruent t s | t == s = True
    congruent (Sort u) (Sort v) = levelEq u v
    congruent (Const n us) (Const m vs) =
      n == m && length us == length vs && and (zipWith levelEq us vs)
    congruent t@(App _ _) s@(App _ _) =
      let (f,args) = spine t
          (g,bs) = spine s
      in length args == length bs && congruent f g && and (zipWith eq args bs)
    congruent (Pi t p) (Pi s q) = binder t p s q
    congruent (Lam t p) (Lam s q) = binder t p s q
    congruent (Proj n i t) (Proj m j s) = n == m && i == j && eq t s
    congruent (NatLit n) t = literal (NatLit n) t
    congruent t (NatLit n) = literal (NatLit n) t
    congruent (StrLit _) (StrLit _) = False
    congruent lit@(StrLit _) t = literal lit t || eq (expandString lit) t
    congruent t lit@(StrLit _) = literal lit t || eq t (expandString lit)
    congruent _ _ = False
    expandString s = uncurry apps (constructorView s)
    literal lit t =
      let (f, args) = constructorView lit
          (g, bs) = spine t
      in f == g && length args == length bs && and (zipWith eq args bs)
    binder t p s q =
      eq t s && defEq env (extend c t) (instantiate local p) (instantiate local q)
    local = Local (fresh c)
    eta (Lam t p) term = case inferWith False env c term of
      Right ty | Pi s _ <- whnf env c ty, eq t s ->
        defEq env (extend c t) (instantiate local p) (App term local)
      _ -> False
    eta _ _ = False
    typeA = inferWith False env c a
    typeB = inferWith False env c b
    proofIrrelevant = case typeA of
      Right ta | Right u <- sortOfWith False env c ta, isZero u, Right tb <- typeB -> eq ta tb
      _ -> False
    unitEta = case typeA of
      Right ta | Just (_,_,[]) <- structure env c ta a, Right tb <- typeB -> eq ta tb
      _ -> False
    structEta t s = case (constructorView t, inferWith False env c s) of
      ((Const n _, args), Right ty)
        | Just (_, IsConstructor (Constructor _ f _ np nf)) <- M.lookup n env
        , Just (_, IsFamily (Family _ _ 0 _ [_] _ False _)) <- M.lookup f env
        , length args == np + nf, Right ty' <- inferWith False env c t, eq ty ty' ->
          and [eq w (Proj f i s) | (i, w) <- zip [0..] (drop np args)]
      _ -> False
```

<!-- vim: set filetype=markdown : -->
