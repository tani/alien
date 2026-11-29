    {- -*- mode: markdown; -*- -}

# 型の推論と変換

大域環境には検査済みの宣言を置く。局所文脈を一つ広げるときは、
束縛の番号と新しい局所変数の対応を記録し、必要になった項を開く。
宣言の先頭の λ 式と、余域が束縛に依存する λ 式は、期待型に沿って
本体を検査する。単純な関数を引数として使う場合は、型を合成して
局所文脈ごとに共有する。輸出項の共有表があるとき、自由な de Bruijn 添字も
局所変数も含まない項は、束縛を追加する前の文脈で型を推論できる。
その結果は同じ宣言の内側の文脈からも参照する。
let の本体は値を記録した局所文脈で検査する。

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
typing verify env c0 root = rootScope
  where
    rootScope = scope [] c0
    graph = if verify then sourceGraph root else Nothing
    allowsLevel = inScope c0

    scope vars c@(Context mode _ locals _) = (inferNode, checkAgainst)
      where
        inferNode e
          | not (null vars), Just _ <- graph, loose e == 0, not (hasLocal e) = fst rootScope e
          | otherwise = inferHere e
        inferHere = shareSource graph inferExpr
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
        checkAgainst (Lam a b) (Pi t p) =
          let dom = opened a
          in (() <$ sort c inferNode a) *> require "type mismatch" (defEq env c dom t) *>
             snd (scope (i:vars) (extend c dom)) b (instantiate (Local i) p)
        checkAgainst argument expected = judge argument expected
        judge abstraction@(Lam _ _) expected@(Pi _ body)
          | loose body > 0 = checkAgainst abstraction expected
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
続けて簡約するときは、頭部と残りの引数を持ち回る。
次の簡約が止まったところで適用を組み立てる。
頭部で計算が一歩でも進んだ場合に、簡約結果を返す。
変換と射影はこの結果を使って、次に調べる項を選ぶ。

```haskell
whnf :: Env -> Context -> Expr -> Expr
whnf env c e = fromMaybe (forget e) (whnfChanged env c e)

whnfChanged :: Env -> Context -> Expr -> Maybe Expr
whnfChanged = normalize Full

data Reduction = Shallow | Core | Projections | Full deriving Eq

normalize :: Reduction -> Env -> Context -> Expr -> Maybe Expr
normalize mode env c = fmap forget . advance . forget
  where
    advance t
      | mode == Full = fromMaybe (compute t) (delayed t)
      | otherwise = compute t
    suspend = if mode == Full then share compute else id
    step = headStep mode (advance, suspend) env c
    compute t = finish <$> step (spine t)
    finish (t, []) = fromMaybe t (advance t)
    finish (t, args) = maybe (apps t args) finish (step (spineOnto args t))

headStep :: Reduction -> (Expr -> Maybe Expr, Expr -> Expr) -> Env -> Context
  -> (Expr, [Expr]) -> Maybe (Expr, [Expr])
headStep mode (advance, suspend) env c@(Context _ _ _ defs) parts = case parts of
  (Local i, as) -> (\v -> (v, as)) <$> lookup i defs
  (lam@(Lam _ body), args@(a : as)) -> Just $
    fromMaybe (beta [suspend a] body as) (plannedBeta suspend lam args)
  (Let _ v body, as) -> Just (instantiate (suspend v) body, as)
  (Proj n i target, as) ->
    let target' = if mode == Projections then whnfChanged env c target else advance target
    in case view (fromMaybe target target') of
      (Const cn _, xs)
        | Just (_, IsConstructor (Constructor _ parent _ np _)) <- M.lookup cn env
        , parent == n, i < fromIntegral (length xs)
        , Just x <- at (np + fromIntegral i) xs -> Just (x, as)
      _ -> (\v -> (Proj n i v, as)) <$> target'
  (Const n us, as) -> M.lookup n env >>= \(_, kind) -> step n kind us as
  _ -> Nothing
  where
    beta values (Lam _ body) (a : as) = beta (suspend a : values) body as
    beta values body as = (instantiateMany values body, as)
    full = mode == Full
    shallow = mode == Shallow
    reduce t = fromMaybe t (advance t)
    majorForm
      | shallow = id
      | full = reduce
      | otherwise = whnf env c
    view lit@(StrLit _) | full = spine (reduce (uncurry apps (constructorView lit)))
    view e = constructorView e
    step n kind us as = case kind of
      Transparent _ body
        | shallow -> Just (body us, as)
        | full -> case nativeNat reduce n as of
            Just result -> Just (result, [])
            Nothing -> Just (body us, as)
      IsRecursor (Recursor _ families np ni nm nb k rules) ->
        let prefix = np + nm + nb in case splitAt (prefix + ni) as of
          (xs, major : rest) ->
            let (headExpr, fields) = view (majorForm major)
                ruleFor cn = case [r | r@(Rule rn _ _) <- rules, rn == cn] of
                  [Rule _ nf rhs] | length fields >= nf ->
                    Just (rhs us, take prefix xs ++ drop (length fields - nf) fields ++ rest)
                  _ -> Nothing
            in case headExpr of
              Const cn _ | Just result <- ruleFor cn -> Just result
              _ | shallow ->
                  (\target -> (Const n us, xs ++ (target : rest))) <$> advance major
              _ | [Rule expected nf rhs] <- rules
                , isStructureCtor env expected
                , Right ty <- inferWith False env c major
                , Just (cn, _, fs) <- structure env c ty major
                , cn == expected, nf == length fs
                , Right u <- sortOfWith False env c ty, not (isZero u) ->
                  Just (rhs us, take prefix xs ++ fs ++ rest)
              _ | k, [Rule cn 0 rhs] <- rules
                , Right ty <- inferWith False env c major
                , (Const fam u, args) <- spine (majorForm ty)
                , fam `elem` families
                , Right ctorTy <- inferWith False env c (apps (Const cn u) (take np args))
                , defEq env c ty ctorTy ->
                  Just (rhs us, take prefix xs ++ rest)
              _ -> Nothing
          _ -> Nothing
      IsConstructor _ | full, n == named "Nat.succ", [x] <- as ->
        (\k -> (NatLit (k + 1), [])) <$> numeral (reduce x)
      IsQuot QLift -> quotient 5 3 as
      IsQuot QInd -> quotient 4 3 as
      _ -> Nothing
    quotient major fn as = case splitAt major as of
      (xs, target : rest)
        | (Const n _, [_, _, a]) <- spine (majorForm target)
        , n == named "Quot.mk", Just f <- at fn xs -> Just (f, a : rest)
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

変換は、頭部の定義の展開を保留して簡約する。同じ通常定義の適用は、
引数を先頭から比較し、一致すれば本体を調べずに済む。本体が引数を使わないと分かる
場合は適用を先に簡約する。展開するときは、ヒントが優先する
側を一段進めて比較を繰り返す。優先度が同じなら両側を進める。
射影と定義の適用を比べるときは、射影の対象を簡約して該当する
フィールドを取り出す。取り出した定義の展開順は次の比較で決める。フィールドを返す同じ射影の
適用同士では、片側を保ったまま他方を浅く簡約し、同じ形に届くかを先に見る。
自然数の再帰に達したら通常の変換に移る。再帰子の主要引数は通常の弱頭簡約で評価する。展開できる定義がなくなれば、
残った頭部を比べ、必要に応じて通常の弱頭簡約や η 規則を試す。

`Bool.true` との比較は計算で証明を反映する場合にも使われるため、
通常の弱頭簡約を先に試す。証明同士の比較はそれぞれの型を比べれば決まる。
再帰子の構造体簡約、η 展開、末尾のフィールドによる早期判定は、
添字のない非再帰型でコンストラクタが一つの場合に使う。
飽和したデータ構造の末尾のフィールドは、適用の外側で読める。
両方が同じデータ型の異なる零引数コンストラクタなら、
そのフィールドへの射影が異なるので、他のフィールドを調べずに済む。

```haskell
structureFamily :: Env -> Name -> Maybe (Header, Int, Name)
structureFamily env f
  | Just (_, IsFamily (Family h np 0 _ [ctor] _ False _)) <- M.lookup f env =
      Just (h, np, ctor)
  | otherwise = Nothing

structureCtor :: Env -> Name -> Maybe (Header, Constructor)
structureCtor env n
  | Just (_, IsConstructor ctor@(Constructor _ f _ _ _)) <- M.lookup n env
  , Just (header, _, _) <- structureFamily env f = Just (header, ctor)
  | otherwise = Nothing

isStructureCtor :: Env -> Name -> Bool
isStructureCtor env = isJust . structureCtor env

structure :: Env -> Context -> Expr -> Expr -> Maybe (Name,[Expr],[Expr])
structure env c ty term = case spine (whnf env c ty) of
  (Const f _, ps)
    | Just (_, np, ctor) <- structureFamily env f
    , Just (_, IsConstructor (Constructor _ parent _ _ nf)) <- M.lookup ctor env
    , parent == f, length ps == np ->
      Just (ctor,ps,[Proj f (fromIntegral i) term | i <- [0..nf-1]])
  _ -> Nothing

defEq :: Env -> Context -> Expr -> Expr -> Bool
defEq env c a b = fromMaybe start (quick a b)
  where
    quick t s | t == s = Just True
    quick (Pi t p) (Pi s q) = Just (binder t p s q)
    quick (Lam t p) (Lam s q) = Just (binder t p s q)
    quick (Sort u) (Sort v) = Just (levelEq u v)
    quick (NatLit _) (NatLit _) = Just False
    quick (StrLit _) (StrLit _) = Just False
    quick _ _ = Nothing

    start = matchesProjection a b || fromMaybe (initial x y) (quick x y)
    matchesProjection t s = case (spine t, spine s) of
      ((Const n us, args), (Const m _, _))
        | n == m, Just (_, Transparent _ body) <- M.lookup n env, accessor (body us) args ->
            or (interleave (map (reaches s) (headPath t)) (map (reaches t) (headPath s)))
      _ -> False
    accessor (Lam _ body) (_ : args) = accessor body args
    accessor (Proj _ _ _) [] = True
    accessor _ _ = False
    interleave [] ys = ys
    interleave (x1 : xs) ys = x1 : interleave ys xs
    reaches expected t = t == expected || case (spine t, spine expected) of
      ((Const n us, as), (Const m vs, bs)) ->
        n == m && us == vs && length as == length bs && and (zipWith near as bs)
      _ -> False
    near t s = t == s || any (== s) (headPath t) || any (== t) (headPath s)
      || not (hasLocal t || hasLocal s) && congruent (whnf env c t) (whnf env c s)
    shallow = fmap (uncurry apps) . headStep Shallow (shallow, id) env c . spine
    headPath t
      | naturalRecursion t = []
      | Just u <- shallow t = u : headPath u
      | otherwise = []
    naturalRecursion t = case spine t of
      (Proj _ _ target, _) -> naturalRecursion target
      (Const n _, args)
        | Just (_, IsRecursor (Recursor _ families np ni nm nb _ _)) <- M.lookup n env
        , Just major <- at (np + ni + nm + nb) args ->
            named "Nat" `elem` families || naturalRecursion major
      _ -> False
    x = core a
    y = core b
    initial t s = fromMaybe (compareHeads t s) (proofEquality t s)
    core t = fromMaybe t (normalize Core env c t)
    next t s = fromMaybe (compareHeads t s) (quick t s)
    compareHeads t s
      | t == boolTrue, Just v <- fullRight = next t v
      | s == boolTrue, Just u <- fullLeft = next u s
      | otherwise = case (delta t, delta s) of
          (Just (h, erases, u), Just (k, _, v)) -> case compare h k of
            GT -> next (core u) s
            LT -> next t (core v)
            EQ
              | Regular _ <- h, not erases, congruent t s -> True
              | otherwise -> next (core u) (core v)
          (Just (_, _, u), Nothing)
            | Just v <- project s -> next t v
            | otherwise -> next (core u) s
          (Nothing, Just (_, _, v))
            | Just u <- project t -> next u s
            | otherwise -> next t (core v)
          (Nothing, Nothing) -> not (differentLastField t s) && (agrees || finish)
      where
        agrees = congruent t s
        fullLeft = whnfChanged env c t
        fullRight = whnfChanged env c s
        finish
          | Just u <- project t = next u s
          | Just v <- project s = next t v
          | Just u <- fullLeft = next u s
          | Just v <- fullRight = next t v
          | otherwise = stringEq t s || stringEq s t ||
              eta t s || eta s t || structEta t s || structEta s t || unitEta
    boolTrue = constant "Bool.true"
    project t = case fst (spine t) of
      Proj {} -> normalize Projections env c t
      _ -> Nothing
    erasesArgument (Lam _ body) (_ : _) = loose body == 0
    erasesArgument _ _ = False
    delta t = case spine t of
      (Const n us, args)
        | Just (_, Transparent hint body) <- M.lookup n env ->
            let definition = body us
            in Just (hint, erasesArgument definition args,
                fromMaybe (apps definition args) (nativeNat (whnf env c) n args))
      _ -> Nothing
    differentLastField t@(App _ (Const left _)) s@(App _ (Const right _))
      | left /= right
      , Just f <- nullaryFamily left, Just g <- nullaryFamily right
      , f == g, dataFamily f
      , (Const n _, as) <- spine t, (Const m _, bs) <- spine s, n == m
      , Just (header, Constructor _ _ _ np nf) <- structureCtor env n
      , nf > 0, length as == np + nf, length bs == np + nf
      , typeResult (typeOf header) = True
    differentLastField _ _ = False
    nullaryFamily n = case M.lookup n env of
      Just (_, IsConstructor (Constructor _ f _ 0 0)) -> Just f
      _ -> Nothing
    dataFamily n = case M.lookup n env of
      Just (_, IsFamily (Family h _ _ _ _ _ _ _)) -> typeResult (typeOf h)
      _ -> False
    typeResult (Pi _ body) = typeResult body
    typeResult (Sort u) = positive S.empty u
    typeResult _ = False
    eq = defEq env c
    congruent t s | t == s = True
    congruent (Sort u) (Sort v) = levelEq u v
    congruent (Const n us) (Const m vs) =
      n == m && length us == length vs && and (zipWith levelEq us vs)
    congruent t@(App _ _) s@(App _ _) =
      let (f,args) = spine t
          (g,bs) = spine s
      in length args == length bs && congruent f g && and (zipWith eq args bs)
    congruent (Proj n i t) (Proj m j s) = n == m && i == j && eq t s
    congruent (NatLit _) (NatLit _) = False
    congruent (NatLit n) t = literal (NatLit n) t
    congruent t (NatLit n) = literal (NatLit n) t
    congruent (StrLit _) (StrLit _) = False
    congruent lit@(StrLit _) t = literal lit t
    congruent t lit@(StrLit _) = literal lit t
    congruent _ _ = False
    stringEq (StrLit _) (StrLit _) = False
    stringEq lit@(StrLit _) t = eq (uncurry apps (constructorView lit)) t
    stringEq _ _ = False
    literal lit t =
      let (f, args) = constructorView lit
          (g, bs) = spine t
      in f == g && length args == length bs && and (zipWith eq args bs)
    binder t p s q =
      eq t s && defEq env (extend c t) (instantiate local p) (instantiate local q)
    local = Local (fresh c)
    eta (Lam _ _) (Lam _ _) = False
    eta (Lam t p) term = case inferWith False env c term of
      Right ty | Pi s _ <- whnf env c ty, eq t s ->
        defEq env (extend c t) (instantiate local p) (App term local)
      _ -> False
    eta _ _ = False
    typeA = inferWith False env c a
    typeB = inferWith False env c b
    proofEquality t s = case inferWith False env c t of
      Right ta | Right u <- sortOfWith False env c ta, isZero u
        , Right tb <- inferWith False env c s -> Just (eq ta tb)
      _ -> Nothing
    unitEta = case typeA of
      Right ta | Just (_,_,[]) <- structure env c ta a, Right tb <- typeB -> eq ta tb
      _ -> False
    structEta t s = case constructorView t of
      (Const n _, args)
        | Just (_, Constructor _ f _ np nf) <- structureCtor env n
        , length args == np + nf
        , Right ty <- inferWith False env c s, Right ty' <- inferWith False env c t
        , eq ty ty' ->
          and [eq w (Proj f i s) | (i, w) <- zip [0..] (drop np args)]
      _ -> False
```

<!-- vim: set filetype=markdown : -->
