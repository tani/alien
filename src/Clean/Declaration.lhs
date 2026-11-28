    {- -*- mode: markdown; -*- -}

# 宣言から環境を作る

宣言の名前と宇宙引数は、型を読む前に検査する。定義や証明は、
宣言した型を持つことを確かめて初めて環境に入れる。
定理の型が命題かどうかは、型の検査で求めた宇宙レベルから分かる。
定数の出現は、対象の名前を見つけた時点で判定できる。
依存グラフの頂点には宣言の番号を置く。検査する宣言を保留中の表から
取り除くと、環境に残す必要のない証明本体は回収できる。

```haskell
{-# LANGUAGE OverloadedStrings #-}
module Clean.Declaration (checkDeclarations, checkDeclarationsWith) where

import Clean.Kernel
import Clean.Level
import Clean.Syntax
import Control.Monad (foldM)
import Data.Graph (SCC(..), stronglyConnComp)
import qualified Data.IntMap.Strict as IM
import Data.List (find)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import qualified Data.Text as T

entries :: Decl -> [Header]
entries decl = case decl of
  Axiom h -> [h]
  DefinitionWithHint h _ _ -> [h]
  Theorem h _ -> [h]
  Opaque h _ -> [h]
  Mutual ds -> concatMap entries ds
  Quotients _ -> map fst quotientHeaders
  Inductive fs cs rs -> [h | Family h _ _ _ _ _ _ _ <- fs] ++
    [h | Constructor h _ _ _ _ <- cs] ++ [h | Recursor h _ _ _ _ _ _ _ <- rs]

referencesAny :: S.Set Name -> Expr -> Bool
referencesAny names = mentions
  where
    included = (`S.member` names)
    mentions expr = case expr of
      Const n _ -> included n
      Proj n _ target -> included n || mentions target
      NatLit _ -> included (named "Nat")
      StrLit value -> any included (stringLiteralNames value)
      _ -> any mentions (children expr)

unique :: Ord a => [a] -> Bool
unique xs = S.size (S.fromList xs) == length xs

checkDeclarations :: [(Int, Decl, S.Set Name)] -> Result ()
checkDeclarations = checkDeclarationsWith addDecl M.empty

checkDeclarationsWith :: (s -> Decl -> Result s) -> s -> [(Int, Decl, S.Set Name)] -> Result ()
checkDeclarationsWith add initial ds =
  require "duplicate declaration name" (unique names) *>
  verify (stronglyConnComp graph) pending initial
  where
    indexed = zip [0 :: Int ..] ds
    owners = M.fromList [(name h, key) | (key, (_, d, _)) <- indexed, h <- entries d]
    names = [name h | (_, d, _) <- ds, h <- entries d]
    graph = [(key, key, [other | n <- S.toList deps,
              Just other <- [M.lookup n owners], other /= key])
            | (key, (_, _, deps)) <- indexed]
    pending = IM.fromDistinctAscList [(key, (line, d)) | (key, (line, d, _)) <- indexed]
    verify [] _ _ = Right ()
    verify (CyclicSCC _ : _) _ _ = Left (Invalid "cyclic declarations")
    verify (AcyclicSCC key : rest) remaining env =
      case IM.updateLookupWithKey (\_ _ -> Nothing) key remaining of
        (Just (line, d), next) ->
          around ("line " ++ show line) (add env d) >>= verify rest next
        (Nothing, _) -> Left (Invalid "missing declaration in dependency graph")

entry :: Header -> Kind -> (Name, (Header, Kind))
entry h k = (name h, (h, k))

insert :: Env -> [(Name, (Header, Kind))] -> Env
insert env xs = M.union (M.fromList xs) env

headerSort :: Env -> Header -> Result Level
headerSort env h =
  require ("duplicate or anonymous name " ++ show (name h))
    (name h /= Anonymous && M.notMember (name h) env) *>
  require "duplicate universe parameter" (unique (levelParams h)) *>
  sortOf env (context h) (typeOf h)

bodyOK :: Env -> Header -> Expr -> Result ()
bodyOK env h value = check env (context h) value (typeOf h)

addDecl :: Env -> Decl -> Result Env
addDecl env d = case d of
  Axiom h -> single h Postulate (headerSort env h)
  Theorem h value -> single h Sealed
    ((headerSort env h >>= require "theorem is not a proposition" . isZero) *>
     bodyOK env h value)
  Opaque h value -> single h Sealed
    (headerSort env h *> bodyOK env h { safety = Safe } value)
  DefinitionWithHint h hint value -> single h kind
    (headerSort env checkedHeader *> bodyOK checking checkedHeader value)
    where
      checkedHeader = h { safety = if safety h == Unsafe then Unsafe else Safe }
      kind = if safety h /= Safe then Sealed else Transparent hint (levelInstances h value)
      checking = if safety h == Unsafe then insert env [entry h Sealed] else env
  Mutual ds -> case traverse definition ds of
    Just pairs@((first, _) : _) ->
      let group = insert env [entry h Sealed | (h, _) <- pairs]
      in group <$ (require "invalid mutual definition"
            (safety first /= Safe && all (\(h, _) -> safety h == safety first &&
              levelParams h == levelParams first) pairs) *>
          traverse (headerSort env . fst) pairs *>
          traverse (uncurry (bodyOK group)) pairs)
    _ -> Left (Invalid "empty or malformed mutual definition")
  Quotients xs -> addQuot env xs
  Inductive fs cs rs -> addInductive env fs cs rs
  where
    single h k valid = insert env [entry h k] <$ around (show (name h)) valid
    definition (DefinitionWithHint h _ v) = Just (h, v)
    definition _ = Nothing
```

## 商型

商型は四つの定数をまとめて導入する。関係を保つ関数だけが商を通って
因数分解できる。その条件は lift の型に現れる。

```haskell
quotientHeaders :: [(Header, QuotKind)]
quotientHeaders = [(Header (named n) levels ty Safe, k) | (n, levels, ty, k) <-
  [("Quot", [u], pis ar (Sort lu), QType),
   ("Quot.mk", [u], pis (ar ++ [(2, a)]) q, QMake),
   ("Quot.lift", [u,v], pis (ar ++ [(2, Sort lv), (3, Pi a b),
      (4, respects), (5, q)]) b, QLift),
   ("Quot.ind", [u], pis (ar ++ [(2, Pi q prop), (3, induction), (4, q)])
      (App (Local 2) (Local 4)), QInd)]]
  where
    u = named "u"
    v = named "v"
    lu = Param u
    lv = Param v
    prop = Sort Zero
    a = Local 0
    r = Local 1
    b = Local 2
    f = Local 3
    ar = [(0, Sort lu), (1, Pi a (Pi a prop))]
    q = apps (Const (named "Quot") [lu]) [a,r]
    qmk x = apps (Const (named "Quot.mk") [lu]) [a,r,x]
    eq x y = apps (Const (named "Eq") [lv]) [b,x,y]
    respects = pis [(6,a),(7,a),(8,apps r [Local 6,Local 7])]
      (eq (App f (Local 6)) (App f (Local 7)))
    induction = pis [(6,a)] (App (Local 2) (qmk (Local 6)))

addQuot :: Env -> [(Header, QuotKind)] -> Result Env
addQuot env xs = lookupConst env (named "Eq") >>= \(eq, kind) ->
  case (levelParams eq, kind) of
    ([u], IsFamily (Family _ 2 1 _ [refl] _ _ _)) ->
      let a = Local 0
          expectedEq = pis [(0, Sort (Param u))] (Pi a (Pi a (Sort Zero)))
          expectedRefl = pis [(0, Sort (Param u)),(1,a)]
            (apps (Const (name eq) [Param u]) [a, Local 1, Local 1])
      in lookupConst env refl >>= \(rh, _) ->
          result <$ (require "invalid Eq for quotient" (typeOf eq == expectedEq &&
            levelParams rh == [u] && typeOf rh == expectedRefl) *>
          require "missing or duplicate Quot declaration" (unique (map (name . fst) xs) &&
            any ((== QType) . snd) xs) *>
          traverse checkHeader quotientHeaders *> traverse checkExported xs)
    _ -> Left (Invalid "Quot requires Eq")
  where
    result = insert env [entry h (IsQuot k) | (h,k) <- quotientHeaders]
    checkHeader (h, _) = headerSort (M.delete (name h) result) h *>
      require "quotient name already exists" (M.notMember (name h) env)
    checkExported (h,k) = require "invalid quotient metadata" ((h,k) `elem` quotientHeaders)
```

## 帰納型のコンストラクタ

ブロック全体でパラメータを共有する。コンストラクタの結果は、
そのパラメータを先頭に持つ帰納型の適用である。再帰するフィールドは
引数に帰納型を含まない関数を経由して、そのような適用に到達する。

```haskell
data DataType = DataType Header [Header] deriving (Eq, Show)
data Aux = Aux Name Expr [(Name, Name)] deriving (Eq, Show)
data Shape = Shape Header Telescope Expr deriving (Eq, Show)
data Field = Field Int Expr (Maybe (Telescope, Name, [Expr])) deriving (Eq, Show)
data Intro = Intro Constructor [Field] [Expr] deriving (Eq, Show)

shapeName :: Shape -> Name
shapeName (Shape h _ _) = name h

vars :: Telescope -> [Expr]
vars = map (Local . fst)

recName :: Name -> Name
recName n = Segment n "rec"

withParams :: Env -> Context -> Telescope -> Expr -> Result Expr
withParams env base = go base
  where
    go _ [] t = Right t
    go c ((i, ty) : ps) t = case whnf env c t of
      Pi a body -> require "parameter type mismatch" (defEq env c a ty) *>
        go (extend c ty) ps (instantiate (Local i) body)
      _ -> Left (Invalid "fewer binders than parameters")

cleanBinder :: (Int, Expr) -> (Int, Expr)
cleanBinder (i, ty) = (i, strip ty)
  where
    strip t = case spine t of
      (Const n _, a : _) | n `elem` map named ["optParam","autoParam","outParam","semiOutParam"] -> strip a
      _ -> t

lookupFamily :: Name -> [Shape] -> Result Shape
lookupFamily n = found ("unknown family " ++ show n) . find ((== n) . shapeName)

familyApp :: [Shape] -> [Expr] -> [Level] -> Expr -> Result (Name,[Expr])
familyApp shapes ps us t = case spine t of
  (Const n vs, args) -> lookupFamily n shapes >>= \(Shape _ indices _) ->
    let (as, ix) = splitAt (length ps) args
        names = S.fromList (map shapeName shapes)
    in (n, ix) <$ require "invalid recursive or constructor result application"
      (us == vs && ps == as && length ix == length indices &&
        all (not . referencesAny names) ix)
  _ -> Left (Invalid "inductive application expected")

checkIntro :: Env -> Context -> Context -> Telescope -> [Level] -> Level -> [Shape]
           -> Name -> (Int, Header) -> Result Intro
checkIntro env base cp ps us universe shapes family (i,h) =
  sortOf env base (typeOf h) *>
  (withParams env base ps (typeOf h) >>= \body ->
    let (fs, result, cf) = telescope env cp body
        Context mode universes _ _ = base
        ctor = Constructor (h { levelParams = universes, safety = mode }) family i (length ps) (length fs)
    in familyApp shapes (vars ps) us result >>= \(target, ix) ->
        require "constructor returns the wrong family" (target == family) *>
        (Intro ctor <$> traverse (checkField cf) fs <*> pure ix))
  where
    names = S.fromList (map shapeName shapes)
    mentions = referencesAny names
    checkField c (j,t) = sortOf env c t >>= \u ->
      require "constructor field universe is too large" (isZero universe || levelLE u universe) *>
      if not (mentions t) then Right (Field j t Nothing) else
        let (args, result, _) = telescope env c t
        in require "nonpositive occurrence" (all (not . mentions . snd) args) *>
          (familyApp shapes (vars ps) us result >>= \(target, ix) ->
           Right (Field j t (Just (args, target, ix))))
```

## 動機とマイナー前提

各帰納型に、添字と対象の上の動機を置く。各コンストラクタの
マイナー前提は、フィールドと再帰フィールドに対する帰納法の仮定から、
そのコンストラクタにおける動機を示す。同じブロックから生成する
計算規則は、動機とマイナー前提の束縛を共有する。

```haskell
generate :: Env -> Context -> Telescope -> Level -> [DataType] -> [Shape] -> [Intro]
         -> Result [Recursor Expr]
generate env cp ps universe datatypes shapes intros = elimination >>= \(elim, k) ->
  let prefix = ps ++ motiveBinders elim
      recursors minorTypes =
        let binders = prefix ++ minorTypes
        in map (makeRecursor elim k binders) motives
  in recursors <$> traverse minorType minors
  where
    targets = [Shape h ix (apps (Const (name h) us) (vars ps ++ vars ix)) | Shape h ix _ <- shapes]
    names = map shapeName shapes
    Context mode universes _ _ = cp
    us = map Param universes
    used = S.fromList universes
    elimName = choose (0 :: Integer)
    choose i = let n = named (if i == 0 then "u" else "u_" <> T.pack (show i))
               in if S.member n used then choose (i+1) else n
    elimination
      | positive S.empty universe = Right (Param elimName, False)
      | otherwise = case (datatypes, intros) of
          ([_], []) -> Right (Param elimName, False)
          ([_], [Intro _ fields ix]) ->
            let cf = foldl' extend cp [ty | Field _ ty _ <- fields]
                permitted (Field i ty _) =
                  (\u -> isZero u || Local i `elem` ix) <$> sortOf env cf ty
                result allowed =
                  (if and allowed then Param elimName else Zero, isZero universe && null fields)
            in result <$> traverse permitted fields
          _ -> Right (Zero, False)
    motives = zip [-1,-2..] targets
    minors = zip [negate (length shapes + 1), negate (length shapes + 2)..] intros
    fieldBinders fields = [cleanBinder (i,t) | Field i t _ <- fields]
    motiveOf n = Local <$> found "missing motive" (lookup n [(shapeName sh,i) | (i,sh) <- motives])
    makeRecursor elim k binders (m, Shape h indices target) =
      let recUs = case elim of
            Param u -> u : universes
            _ -> universes
          major = (length ps + length indices, target)
          ty = pis (binders ++ map cleanBinder indices ++ [major])
            (apps (Local m) (vars indices ++ [Local (fst major)]))
          hd = Header (recName (name h)) recUs ty mode
          selected = [candidate | candidate@(_, Intro (Constructor _ n _ _ _) _ _) <- minors, n == name h]
      in Recursor hd names (length ps) (length indices) (length motives) (length minors) k
           (map (makeRule recUs binders) selected)
    motiveBinders elim =
      [(i,pis (map cleanBinder ix ++ [(length ps + length ix, target)]) (Sort elim)) |
        (i, Shape _ ix target) <- motives]
    minorType (j, Intro (Constructor h family _ _ _) fields ix) =
      let fs = fieldBinders fields
          value = apps (Const (name h) us) (vars ps ++ vars fs)
          recursive = [(i, args, n, is) | Field i _ (Just (args,n,is)) <- fields]
          hypothesisIds = [j - length minors, j - length minors - 1..]
          minor motive hypotheses = (j, pis (fs ++ hypotheses) (apps motive (ix ++ [value])))
      in minor <$> motiveOf family <*> traverse ih (zip hypothesisIds recursive)
    ih (j,(i,args,n,ix)) =
      let hypothesis m = pis (map cleanBinder args) (apps m (ix ++ [apps (Local i) (vars args)]))
      in (\m -> (j, hypothesis m)) <$> motiveOf n
    makeRule recUs bs (j, Intro (Constructor h _ _ _ nf) fields _) =
      let fs = fieldBinders fields
          call i args n ix = lams (map cleanBinder args)
            (apps (Const (recName n) (map Param recUs)) (vars bs ++ ix ++ [apps (Local i) (vars args)]))
          recCalls = [call i args n ix | Field i _ (Just (args,n,ix)) <- fields]
      in Rule (name h) nf (lams (bs ++ fs) (apps (Local j) (vars fs ++ recCalls)))
```

## 照合してから公開する

輸出データが指定した recursor をそのまま環境に登録すると、任意の
追加簡約を許してしまう。環境には生成した宣言だけを追加し、
輸出データの冗長な部分が生成結果と一致するか調べる。

```haskell
addInductive :: Env -> [Family] -> [Constructor] -> [Recursor Expr] -> Result Env
addInductive env inputFamilies inputCtors inputRecs = case inputFamilies of
  [] -> Left (Invalid "empty inductive block")
  Family first np _ _ _ _ _ _ : _ ->
    let base = context first
        us = map Param (levelParams first)
        names = [name h | Family h _ _ _ _ _ _ _ <- inputFamilies]
        (allParams, _, _) = telescope env base (typeOf first)
        ps = take np allParams
        cp = foldl' extend base (map snd ps)
        source (Family h n _ allNames cn _ _ _) =
          require "inconsistent inductive header" (np == n && levelParams h == levelParams first &&
            safety h == safety first && names == allNames) *>
          (DataType h <$> traverse (\c -> found "missing constructor"
            (lookup c [(name ch,ch) | Constructor ch _ _ _ _ <- inputCtors])) cn)
    in require "invalid number of inductive parameters" (length ps == np) *>
       traverse source inputFamilies >>= \original ->
         let familyEnv = insert env [entry h Sealed | DataType h _ <- original]
             checkConstructor h = checkUniform names us np (typeOf h) *>
               sortOf familyEnv base (typeOf h)
         in traverse (\(DataType h hs) -> headerSort env h *> traverse checkConstructor hs) original *>
         expandNested env base ps original >>= \(types, aux) ->
           derive env base cp ps us types >>= \(families, ctors, recs) ->
             let (fs,cs,rs) = restore ps names aux families ctors recs
                 result = insert env
                   ([entry h (IsFamily f) | f@(Family h _ _ _ _ _ _ _) <- fs] ++
                    [entry h (IsConstructor c) | c@(Constructor h _ _ _ _) <- cs] ++
                    [entry h (IsRecursor (fmap (levelInstances h) r)) | r@(Recursor h _ _ _ _ _ _ _) <- rs])
             in result <$ (require "inductive metadata mismatch" (fs == inputFamilies) *>
               require "constructor metadata mismatch" (sameBy ctorName cs inputCtors) *>
               compareRecursors rs inputRecs *>
               traverse (\r -> sortOf result (context r) (typeOf r)) (map recHeader rs))
  where
    ctorName (Constructor h _ _ _ _) = name h
    recHeader (Recursor h _ _ _ _ _ _ _) = h
    recHeaderName = name . recHeader
    compareRecursors generated supplied =
      require "recursor names mismatch" (S.fromList (map recHeaderName generated) ==
        S.fromList (map recHeaderName supplied)) *>
      traverse (\r -> around (show (recHeaderName r))
        (found "missing recursor" (find ((== recHeaderName r) . recHeaderName) supplied) >>= \s ->
          require ("recursor metadata mismatch: " ++ firstDiff (typeOf (recHeader r)) (typeOf (recHeader s)))
            (r == s))) generated
    firstDiff a b | a == b = "types match"
    firstDiff (Pi a b) (Pi x y) = firstDiff (if a == x then b else a) (if a == x then y else x)
    firstDiff (Lam a b) (Lam x y) = firstDiff (if a == x then b else a) (if a == x then y else x)
    firstDiff (App a b) (App x y) = firstDiff (if a == x then b else a) (if a == x then y else x)
    firstDiff a b = take 350 (show a) ++ " / " ++ take 350 (show b)
    sameBy f a b = length a == length b && M.fromList [(f x,x) | x <- a] ==
      M.fromList [(f x,x) | x <- b]

checkUniform :: [Name] -> [Level] -> Int -> Expr -> Result ()
checkUniform families us np = visit 0
  where
    visit d e = case spine e of
      (Const n ls,args) | n `elem` families ->
        require "nonuniform inductive parameters"
          (ls == us && d >= np && length args >= np &&
            take np args == [Bound (fromIntegral (d - 1 - i)) | i <- [0..np-1]]) *>
        (() <$ traverse (visit d) (drop np args))
      (Const n _, _) | reserved n -> Left (Invalid "reserved nested inductive name")
      _ -> case e of
        App a b -> visit d a *> visit d b
        Pi a b -> visit d a *> visit (d+1) b
        Lam a b -> visit d a *> visit (d+1) b
        Let a b t -> visit d a *> visit d b *> visit (d+1) t
        Proj n _ a -> require "reserved nested projection" (not (reserved n)) *> visit d a
        _ -> Right ()
    reserved (Segment Anonymous n) = n == "_nested"
    reserved (Segment n _) = reserved n
    reserved (Number n _) = reserved n
    reserved Anonymous = False

derive :: Env -> Context -> Context -> Telescope -> [Level] -> [DataType]
       -> Result ([Family],[Constructor],[Recursor Expr])
derive env base cp ps us types =
  traverse shape types >>= \shapes ->
    case [u | Shape _ _ (Sort u) <- shapes] of
      universe : rest ->
        require "mutual inductive universes differ" (all (levelEq universe) rest) *>
        (concat <$> traverse (intros shapes universe) types) >>= \constructors ->
          generate withTypes cp (map cleanBinder ps) universe types shapes constructors >>= \rs ->
            let forms = [f | Intro _ ff _ <- constructors, f <- ff]
                recursive = or [True | Field _ _ (Just _) <- forms]
                reflexive = or [True | Field _ (Pi _ _) (Just _) <- forms]
                fs = [Family h (length ps) (length ix) (map shapeName shapes)
                       (map name cs) 0 recursive reflexive |
                       (DataType _ cs, Shape h ix _) <- zip types shapes]
            in Right (fs, [c | Intro c _ _ <- constructors], rs)
      _ -> Left (Invalid "missing inductive sort")
  where
    withTypes = insert env [entry h Sealed | DataType h _ <- types]
    shape (DataType h _) = headerSort env h *>
      (withParams env base ps (typeOf h) >>= \body ->
        case telescope env cp body of
          (ix, Sort u, _) -> Right (Shape h ix (Sort u))
          _ -> Left (Invalid "inductive type does not end in a sort"))
    intros shapes universe (DataType h cs) =
      let targets = [Shape sh ix (apps (Const (name sh) us) (vars ps ++ vars ix)) |
                       Shape sh ix _ <- shapes]
      in traverse (checkIntro withTypes base cp ps us universe targets (name h)) (zip [0..] cs)
```

入れ子の出現は、外側の型のパラメータを固定した補助帰納型に展開する。
その相互ブロックを通常の規則で検査し、最後に補助型と
コンストラクタをもとの適用へ戻す。

```haskell
expandNested :: Env -> Context -> Telescope -> [DataType] -> Result ([DataType],[Aux])
expandNested env base ps original = walk [] original []
  where
    own = S.fromList [name h | DataType h _ <- original]
    Context mode universes _ _ = base
    us = map Param universes
    walk done [] aux = Right (reverse done, aux)
    walk done (DataType h cs : rest) aux =
      foldM constructor ([],aux,[]) cs >>= \(cts, aux', extra) ->
        walk (DataType h (reverse cts) : done) (rest ++ extra) aux'
    constructor (cs, aux, extra) h = peel base (length ps) (typeOf h) >>= \(binders, body) ->
      rewrite aux body >>= \(value, aux', freshTypes) ->
        let ty = if value == body then typeOf h else pis binders value
        in Right (h { typeOf = ty } : cs, aux', extra ++ freshTypes)
    peel _ 0 t = Right ([],t)
    peel c k t = case whnf env c t of
      Pi dom body -> let i = fresh c in
        peel (extend c dom) (k-1) (instantiate (Local i) body) >>= \(ds, result) ->
          Right ((i,dom) : ds,result)
      _ -> Left (Invalid "missing nested constructor parameter")
    rewrite aux expr = case spine expr of
      (Const n levels, args)
        | Just (_, IsFamily (Family _ np _ group _ _ _ _)) <- M.lookup n env
        , let (as, ix) = splitAt np args, length as == np
        , any (referencesAny own) as ->
          let key = apps (Const n levels) as
              apply a = apps (Const a us) (vars ps ++ ix)
          in require "nested parameters depend on a constructor field" (all (closedAt 0) as) *>
            case find (\(Aux _ k _) -> k == key) aux of
              Just (Aux a _ _) -> Right (apply a,aux,[])
              Nothing -> traverse (specialize levels as) (zip [length aux + 1..] group) >>= \pairs ->
                let additions = map fst pairs
                in found "nested family not found" (find (\(Aux _ k _) -> k == key) additions) >>= \(Aux a _ _) ->
                  Right (apply a,aux ++ additions,map snd pairs)
      _ -> descend aux expr
    descend aux expr = case expr of
      App x y -> pair App aux x y
      Pi x y -> pair Pi aux x y
      Lam x y -> pair Lam aux x y
      Let x y z -> pair (,) aux x y >>= \((x',y'), aux', a) ->
        rewrite aux' z >>= \(z', aux'', b) -> Right (Let x' y' z',aux'',a ++ b)
      Proj n j x -> rewrite aux x >>= \(x', aux', a) -> Right (Proj n j x',aux',a)
      _ -> Right (expr,aux,[])
    pair :: (Expr -> Expr -> a) -> [Aux] -> Expr -> Expr -> Result (a, [Aux], [DataType])
    pair f aux x y = rewrite aux x >>= \(x', aux', a) ->
      rewrite aux' y >>= \(y', aux'', b) -> Right (f x' y',aux'',a ++ b)
    specialize lvls args (i,n) = lookupConst env n >>= \(h,kind) -> case kind of
      IsFamily (Family _ _ _ _ cn _ _ _) ->
        let a = Number (named "_nested") (fromIntegral i)
            ctorNames = zip (map (Number a) [0..]) cn
            spec new old = consume args (substituteLevels (levelParams old) lvls (typeOf old)) >>= \ty ->
              Right (Header new universes (pis ps ty) mode)
        in spec a h >>= \t ->
          traverse (\(new,old) -> lookupConst env old >>= spec new . fst) ctorNames >>= \ctors ->
            Right (Aux a (apps (Const n lvls) args) ctorNames, DataType t ctors)
      _ -> Left (Invalid "nested parameter is not an inductive type")
    consume [] t = Right t
    consume (v:vs) (Pi _ b) = consume vs (instantiate v b)
    consume _ _ = Left (Invalid "nested type is missing a parameter")
    closedAt d e = case e of
      Bound i -> i < d
      Local i -> i `elem` map fst ps
      App a b -> closedAt d a && closedAt d b
      Pi a b -> closedAt d a && closedAt (d+1) b
      Lam a b -> closedAt d a && closedAt (d+1) b
      Let a b t -> closedAt d a && closedAt d b && closedAt (d+1) t
      Proj _ _ a -> closedAt d a
      _ -> True

restore :: Telescope -> [Name] -> [Aux] -> [Family] -> [Constructor] -> [Recursor Expr]
        -> ([Family],[Constructor],[Recursor Expr])
restore _ _ [] fs cs rs = (fs,cs,rs)
restore ps names aux fs cs rs = case names of
  [] -> ([],[],[])
  first : _ ->
    let recNames = [(recName a, Segment first ("rec_" <> T.pack (show i))) |
                    (i, Aux a _ _) <- zip [1 :: Int ..] aux]
        mappings = [(a,key) | Aux a key _ <- aux] ++
          [(new,apps (Const old ls) args) |
            Aux _ key pairs <- aux, (Const _ ls,args) <- [spine key], (new,old) <- pairs]
        ctorNames = M.fromList [pair | Aux _ _ pairs <- aux, pair <- pairs]
        originalCtor n = M.findWithDefault n n ctorNames
        rewrite d e = case spine e of
          (Const n ls,args)
            | Just new <- lookup n recNames -> apps (Const new ls) (map (rewrite d) args)
            | Just key <- lookup n mappings, length args >= length ps ->
                let (as, rest) = splitAt (length ps) args
                    replace j (Local i) | Just v <- lookup i (zip (map fst ps) as) = liftBy j v
                    replace j v = under replace j v
                in apps (replace 0 key) (map (rewrite d) rest)
          _ -> under rewrite d e
        fix h = h { typeOf = rewrite 0 (typeOf h) }
        allFamilies = [Family h p i names cn (length aux) r f |
                         Family h p i _ cn _ r f <- fs, name h `elem` names]
        allCtors = [Constructor (fix h) n i p f | Constructor h n i p f <- cs, n `elem` names]
        allRecs = [Recursor ((fix h) {name = maybe (name h) id (lookup (name h) recNames)})
                     names p i m nb k [Rule (originalCtor cn) nf (rewrite 0 rhs) | Rule cn nf rhs <- rules] |
                     Recursor h _ p i m nb k rules <- rs]
    in (allFamilies,allCtors,allRecs)
```

<!-- vim: set filetype=markdown : -->
