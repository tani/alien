    {- -*- mode: markdown; -*- -}

# 型の推論と変換

大域環境には検査済みの宣言を置く。局所文脈を一つ広げるときは、
束縛の番号と新しい局所変数の対応を記録し、必要になった項を開く。
let の値も局所文脈に記録する。期待型が Π 型なら、λ 式の本体を
その余域で直接検査する。let の本体は局所文脈を広げて直接検査する。

```haskell
{-# LANGUAGE OverloadedStrings #-}
module Clean.Kernel where

import Clean.Level
import Clean.Syntax
import Data.Bits ((.&.), (.|.), xor, shiftL, shiftR)
import Data.Char (ord)
import qualified Data.Map.Strict as M
import Data.Maybe (fromMaybe, isJust)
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
inScope (Context _ universes _ _) = (`S.isSubsetOf` allowed) . params
  where allowed = S.fromList universes

constant :: T.Text -> Expr
constant n = Const (named n) []

lookupConst :: Env -> Name -> Result (Header, Kind)
lookupConst env n = found ("undeclared constant " ++ show n) (M.lookup n env)
```

適用では、関数の型を Π 型まで簡約する。引数の型が定義的に等しければ、
余域の束縛を引数で置換できる。Π 型の宇宙は、余域が命題のとき
命題になるため、最大値の代わりに imax を使う。
同じ局所文脈で同じ輸出項を参照する箇所では、型合成の結果を共有する。
宇宙パラメータは束縛を開いても共通なので、許される名前の集合を共有する。
射影では、局所文脈で合成した対象の型を使う。対象とコンストラクタの
型は検査済みなので、命題かどうかの判定には型合成だけで足りる。

```haskell
infer :: Env -> Context -> Expr -> Result Expr
infer = inferWith True

inferWith :: Bool -> Env -> Context -> Expr -> Result Expr
inferWith verify env c root = fst (typing verify env c root) root

typing :: Bool -> Env -> Context -> Expr -> (Expr -> Result Expr, Expr -> Expr -> Result ())
typing verify env c0 root = scope [] c0
  where
    graph = if verify then sourceGraph root else Nothing
    allowsLevel = inScope c0

    scope vars c@(Context mode _ locals _) = (inferNode, judge)
      where
        inferNode = shareSource graph inferExpr
        inferExpr expr = case expr of
          Bound j
            | j < varCount, Just local <- at (fromIntegral j) vars ->
                found "unbound local variable" (lookup local locals)
            | otherwise -> Left (Invalid "unbound de Bruijn index")
          Local j -> found "unbound local variable" (lookup j locals)
          Sort u -> Sort (Succ u) <$ require "undeclared universe parameter" (allowsLevel u)
          Const n us -> lookupConst env n >>= \(h, _) ->
            substituteLevels (levelParams h) us (typeOf h) <$
              (require "wrong number of universe arguments" (length us == length (levelParams h)) *>
               require "undeclared universe parameter" (all allowsLevel us) *>
               require ("forbidden reference to " ++ show n)
                 (mode == Unsafe || safety h == Safe || (mode == Partial && safety h == Partial)))
          App f a -> inferNode f >>= \ft -> case whnf env c ft of
            Pi t b -> instantiate (opened a) b <$ whenChecking (judge a t)
            _ -> Left (Invalid ("function expected in application to " ++ show (fst (spine f))))
          Lam a b ->
            let dom = opened a
            in whenChecking (sort c inferNode a) *>
               (Pi dom . abstract i <$> fst (scope (i:vars) (extend c dom)) b)
          Pi a b ->
            let c' = extend c (opened a)
            in Sort <$> (IMax <$> sort c inferNode a <*> sort c' (fst (scope (i:vars) c')) b)
          Let a v b ->
            let dom = opened a
                value = opened v
            in whenChecking (sort c inferNode a *> judge v dom) *>
               (instantiate value . abstract i <$>
                fst (scope (i:vars) (extendLet c dom value)) b)
          Proj n j a -> inferNode a >>= projectionTypeOf env c n j (opened a)
          NatLit _ -> constant "Nat" <$ lookupConst env (named "Nat")
          StrLit _ -> constant "String" <$ lookupConst env (named "String")
        i = fresh c
        varCount = fromIntegral (length vars)
        opened = openLocals graph vars
        judge (Lam a b) (Pi t p) =
          let dom = opened a in
          (() <$ sort c inferNode a) *> require "type mismatch" (defEq env c dom t) *>
          snd (scope (i:vars) (extend c dom)) b (instantiate (Local i) p)
        judge (Let a v b) expected =
          let dom = opened a in
          (() <$ sort c inferNode a) *> judge v dom *>
          snd (scope (i:vars) (extendLet c dom (opened v))) b expected
        judge argument expected = inferNode argument >>= \actual ->
          require "type mismatch" (defEq env c actual expected)
    sort c compute a = compute a >>= ensureSort env c
    whenChecking action = if verify then () <$ action else Right ()

sortOf :: Env -> Context -> Expr -> Result Level
sortOf = sortOfWith True

sortOfWith :: Bool -> Env -> Context -> Expr -> Result Level
sortOfWith verify env c e = inferWith verify env c e >>= ensureSort env c

ensureSort :: Env -> Context -> Expr -> Result Level
ensureSort env c t = case whnf env c t of
  Sort u -> Right u
  _ -> Left (Invalid "type expected")

check :: Env -> Context -> Expr -> Expr -> Result ()
check env c e expected = snd (typing True env c e) e expected

telescope :: Env -> Context -> Expr -> (Telescope, Expr, Context)
telescope env c expr = case whnf env c expr of
  Pi a b -> let i = fresh c
                (xs, result, c') = telescope env (extend c a) (instantiate (Local i) b)
            in ((i, a) : xs, result, c')
  e -> ([], e, c)

projectionType :: Bool -> Env -> Context -> Name -> Natural -> Expr -> Result Expr
projectionType verify env c n j a =
  inferWith verify env c a >>= projectionTypeOf env c n j a

projectionTypeOf :: Env -> Context -> Name -> Natural -> Expr -> Expr -> Result Expr
projectionTypeOf env c n j a ty = case spine (whnf env c ty) of
  (Const m us, args) | m == n -> lookupConst env n >>= \(_, kind) -> case kind of
    IsFamily (Family _ np ni _ [ctor] _ _ _) | length args == np + ni ->
      lookupConst env ctor >>= \(h, _) ->
        sortOfWith False env c ty >>= \u ->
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
    permitted True t = sortOfWith False env c t >>= require "projection out of Prop" . isZero

mentionsBinder :: Natural -> Expr -> Bool
mentionsBinder d expr
  | loose expr <= d = False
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
すでに型付けされた項から型を合成する。β 簡約と let の展開では、
置換する引数に弱頭簡約の遅延計算を添える。複数の出現が同じ引数を
参照するので、必要になった計算は一度で済む。遅延計算は現在の大域環境と
局所文脈を閉じ込めるため、弱頭簡約の境界で項から取り除く。
同じ部分項を指す箇所では、取り除いた後の項も共有する。
連続する λ に適用する引数は、本体を一度たどってまとめて置換する。
頭部で計算が一歩でも進んだ場合に、簡約結果を返す。
変換と射影はこの結果を使って、次に調べる項を選ぶ。

```haskell
whnf :: Env -> Context -> Expr -> Expr
whnf env c e = fromMaybe (forget e) (whnfChanged env c e)

whnfChanged :: Env -> Context -> Expr -> Maybe Expr
whnfChanged env c = fmap forget . advance . forget
  where
    advance t = fromMaybe (compute t) (delayed t)
    reduce t = fromMaybe t (advance t)
    compute t = reduce <$> headStep (Just (advance, share compute)) env c t

headStep :: Maybe (Expr -> Maybe Expr, Expr -> Expr) -> Env -> Context -> Expr -> Maybe Expr
headStep evaluation env c@(Context _ _ _ defs) expr = case spine expr of
  (Local i, as) -> (\v -> apps v as) <$> lookup i defs
  (Lam _ body, a : as)
    | deep -> Just (beta [suspend a] body as)
    | otherwise -> Just (apps (instantiate a body) as)
  (Let _ v body, as) -> Just (apps (instantiate (suspend v) body) as)
  (Proj n i target, as) ->
    let target' = advance target in case view (fromMaybe target target') of
      (Const cn _, xs)
        | Just (_, IsConstructor (Constructor _ parent _ np _)) <- M.lookup cn env
        , parent == n, i < fromIntegral (length xs)
        , Just x <- at (np + fromIntegral i) xs -> Just (apps x as)
      _ | deep -> (\v -> apps (Proj n i v) as) <$> target'
        | otherwise -> (\t -> apps (Proj n i t) as) <$> shallow target
  (Const n us, as) -> M.lookup n env >>= \(_, kind) -> step n kind us as
  _ -> Nothing
  where
    beta values (Lam _ body) (a : as) = beta (suspend a : values) body as
    beta values body as = apps (instantiateMany values body) as
    deep = isJust evaluation
    (advance, suspend) = fromMaybe (const Nothing, id) evaluation
    reduce t = fromMaybe t (advance t)
    shallow t = if deep then Nothing else headStep Nothing env c t
    view lit@(StrLit _) | deep = spine (reduce (uncurry apps (constructorView lit)))
    view e = constructorView e
    step n kind us as = case kind of
      Transparent body -> case if deep then nativeNat reduce n as else Nothing of
        Just result -> Just result
        Nothing -> Just (apps (body us) as)
      IsRecursor (Recursor _ families np ni nm nb k rules) ->
        let prefix = np + nm + nb in case splitAt (prefix + ni) as of
          (xs, major : rest) ->
            let (headExpr, fields) = view (reduce major)
                ruleFor cn = case [r | r@(Rule rn _ _) <- rules, rn == cn] of
                  [Rule _ nf rhs] | length fields >= nf ->
                    Just (apps (rhs us)
                      (take prefix xs ++ drop (length fields - nf) fields ++ rest))
                  _ -> Nothing
            in case headExpr of
              Const cn _ | Just result <- ruleFor cn -> Just result
              _ | not deep -> (\t -> apps (Const n us) (xs ++ (t : rest))) <$> shallow major
              _ | [Rule expected nf rhs] <- rules
                , isStructureCtor env expected
                , Right ty <- inferWith False env c major
                , Just (cn, _, fs) <- structure env c ty major
                , cn == expected, nf == length fs
                , Right u <- sortOfWith False env c ty, not (isZero u) ->
                  Just (apps (rhs us) (take prefix xs ++ fs ++ rest))
              _ | k, [Rule cn 0 rhs] <- rules
                , Right ty <- inferWith False env c major
                , (Const fam u, args) <- spine (reduce ty)
                , fam `elem` families
                , Right ctorTy <- inferWith False env c (apps (Const cn u) (take np args))
                , defEq env c ty ctorTy ->
                  Just (apps (rhs us) (take prefix xs ++ rest))
              _ -> Nothing
          _ -> Nothing
      IsConstructor _ | deep, n == named "Nat.succ", [x] <- as -> NatLit . (+1) <$> numeral (reduce x)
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
頭が違う場合でも、短い展開で同じ項に到達することがある。まず
片側の展開を少しずつ進め、もう一方と途中で一致するかを調べる。
同じ定数に到達した場合は引数を比較する。局所変数を含まない
引数は、その引数だけを簡約して比較できる。
外側の試行は左右それぞれの一歩簡約の列を共有し、必要な分だけ評価する。
この試行で一致しなければ通常の弱頭簡約に移る。
簡約で項が変わった場合に、構造をもう一度比較する。
証明無関係性は両方の型が同じ命題であることに依存する。
片側を簡約する途中で相手と同じ定義の適用に到達したら、
その引数を比較する。この照合は途中の項を残さずに進む。
両側を一歩ずつ進める照合では、片側だけが変わったときの比較は一度で足りる。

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
defEq env c@(Context _ _ _ defs) a b
  | a == b = True
  | Local i <- a, Just t <- lookup i defs = eq t b
  | Local i <- b, Just t <- lookup i defs = eq a t
  | Pi t p <- a, Pi s q <- b = binder t p s q
  | Lam t p <- a, Lam s q <- b = binder t p s q
  | Sort u <- a, Sort v <- b = levelEq u v
  | otherwise =
      advanceTogether (24 :: Int) (a : leftSteps) (b : rightSteps) || congruent a b
      || meets b leftSteps || meets a rightSteps || proofIrrelevant
      || resolveApplication a b rightSteps || resolveApplication b a leftSteps
      || ((isJust x' || isJust y') && congruent x y)
      || eta x y || eta y x || structEta x y || structEta y x || unitEta
  where
    advanceTogether 0 _ _ = False
    advanceTogether fuel left@(t : ts) right@(s : ss) = case ts of
      u : _ -> u == s || case ss of
        [] -> next ts right
        v : _ -> t == v || u == v || next ts ss
      [] -> case ss of
        [] -> False
        v : _ -> t == v || next left ss
      where next = advanceTogether (fuel - 1)
    advanceTogether _ _ _ = False
    leftSteps = steps a
    rightSteps = steps b
    steps t = case headStep Nothing env c t of
      Just u -> u : steps u
      Nothing -> []
    resolveApplication expected t ts = case spine expected of
      (f@(Const n _), _ : _)
        | fst (spine t) /= f, Just (_, Transparent _) <- M.lookup n env ->
            advances 384 (\u -> fst (spine u) == f && congruent u expected) ts
      _ -> False
    meets expected = advances 32 reached
      where
        reached t = t == expected || case (spine t, spine expected) of
          ((Const n us, as), (Const m vs, bs)) ->
            n == m && us == vs && length as == length bs && and (zipWith close as bs)
          _ -> False
        close t s = t == s || advances 16 (== s) (steps t) || advances 16 (== t) (steps s)
          || (not (hasLocal t) && not (hasLocal s) && congruent (whnf env c t) (whnf env c s))
    advances limit accept = any accept . take limit
    x' = whnfChanged env c a
    y' = whnfChanged env c b
    x = fromMaybe (forget a) x'
    y = fromMaybe (forget b) y'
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
