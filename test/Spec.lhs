    {- -*- mode: markdown; -*- -}

# 規則を小さい項で確かめる

具体例で境界を押さえ、生成した項で置換と宇宙レベルの性質を調べる。
変数の添字がスコープに収まるよう、生成器に束縛の深さを渡す。

```haskell
{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import Clean.Export (checkExport, checkExportWith)
import Clean.Kernel (context, defEq, extendLet, infer, whnf, whnfChanged)
import Clean.Level
import Clean.Syntax
import qualified Data.ByteString.Lazy.Char8 as B
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import System.Exit (exitFailure)
import Test.QuickCheck hiding (Result)
import Test.QuickCheck.Random (mkQCGen)

scoped :: Int -> Expr -> Bool
scoped d expr = case expr of
  Bound n -> n < fromIntegral d
  App f a -> scoped d f && scoped d a
  Lam a b -> scoped d a && scoped (d+1) b
  Pi a b -> scoped d a && scoped (d+1) b
  Let a v b -> scoped d a && scoped d v && scoped (d+1) b
  Proj _ _ a -> scoped d a
  _ -> True

term :: Int -> Int -> Gen Expr
term d size = oneof (atoms ++ compounds)
  where
    atoms = [pure (Sort Zero)] ++ [Bound . fromIntegral <$> chooseInt (0,d-1) | d > 0]
    sub n = term n (size `div` 2)
    compounds = [g | size > 0, g <- [App <$> sub d <*> sub d,
                   Lam <$> sub d <*> sub (d+1), Pi <$> sub d <*> sub (d+1),
                   Let <$> sub d <*> sub d <*> sub (d+1), Proj (named "S") 0 <$> sub d]]

level :: Int -> Gen Level
level size = oneof (atoms ++ [g | size > 0, g <- [Succ <$> sub, Max <$> sub <*> sub, IMax <$> sub <*> sub]])
  where
    atoms = [pure Zero, Param <$> elements [named "u", named "v", named "w"]]
    sub = level (size `div` 2)

substitution :: Property
substitution =
  forAllShrink (sized (term 0)) (smallerTerm 0) $ \a ->
    forAllShrink (sized (term 1)) (smallerTerm 1) $ scoped 0 . instantiate a

batchSubstitution :: Property
batchSubstitution = forAll (chooseInt (0, 5)) $ \depth ->
  forAll (chooseInt (0, 5)) $ \arity ->
  forAll (sized (term (depth + arity))) $ \body ->
  forAll (vectorOf arity (sized (term depth))) $ \arguments ->
    let lambda = foldr (\_ -> Lam (Sort Zero)) body arguments
        apply (Lam _ rest) argument = instantiate argument rest
        apply f argument = App f argument
    in instantiateMany (reverse arguments) body === foldl apply lambda arguments

plannedSubstitution :: Property
plannedSubstitution = forAll (chooseInt (1,6)) $ \arity ->
  forAll (sized (term (arity+3))) $ \body ->
  forAll (vectorOf arity (sized (term 3))) $ \args ->
    let lambda = foldr (\_ -> Lam (Sort Zero)) body args
        -- Keep the generated body below an application, so that its leading
        -- lambdas cannot extend the arity chosen here.
        wrapper = App (Bound 0) body
        prepared = prepareBeta (foldr (\_ -> Lam (Sort Zero)) wrapper args)
        extra = [Local 42]
        scalar = apps (instantiateMany (reverse args) wrapper) extra
    in case plannedBeta id prepared (args ++ extra) of
      Just (h,rest) -> conjoin [apps h rest === scalar,
        plannedBeta id prepared (take (arity-1) args) === Nothing]
      Nothing -> counterexample ("no plan for " ++ show lambda) False

nestedSubstitution :: Property
nestedSubstitution = forAll (chooseInt (1,4)) $ \outerArity ->
  forAll (chooseInt (1,4)) $ \innerArity ->
  forAll (sized (term (outerArity+innerArity+3))) $ \body ->
  forAll (vectorOf outerArity (sized (term 3))) $ \outer ->
  forAll (vectorOf innerArity (sized (term 3))) $ \inner ->
    let binders = foldr (const (Lam (Sort Zero)))
        template = App (Bound (fromIntegral innerArity)) body
        lambda = binders template inner
        root = prepareBeta (binders (App (Bound 0) lambda) outer)
        rest = [Local 42]
        expected = apps (instantiateMany (reverse inner ++ reverse outer) template) rest
    in case plannedBeta id root (outer ++ rest) of
      Just (_, innerResult : tailArgs) -> case plannedBeta id innerResult (inner ++ rest) of
        Just (h,remaining) -> conjoin [tailArgs === rest, apps h remaining === expected]
        Nothing -> counterexample "missing nested plan" False
      _ -> counterexample "missing outer plan" False

scopeRange :: Property
scopeRange = forAll (chooseInt (0, 6)) $ \d ->
  forAll (sized (term 6)) $ \t ->
    (loose t <= fromIntegral d) === scoped d t

opening :: Property
opening = forAll (chooseInt (0, 6)) $ \n ->
  forAll (sized (term 7)) $ \e ->
    let locals = take n [12,11..]
    in openLocals Nothing locals e === foldl (flip (instantiate . Local)) e locals

smallerTerm :: Int -> Expr -> [Expr]
smallerTerm d e = filter (scoped d) $ case e of
  App f a -> [f,a]
  Lam a b -> [a,b]
  Pi a b -> [a,b]
  _ -> []

universes :: Property
universes = forAllShrink (sized level) smallerLevel $ \a -> forAllShrink (sized level) smallerLevel $ \b ->
  let assignments = traverse (\n -> [(n,k) | k <- [0,1,2,10,100]]) (S.toList (params a <> params b))
      evaluates xs = let env n = M.findWithDefault 0 n (M.fromList xs)
                     in evalLevel env a <= evalLevel env b
  in levelLE a b === all evaluates assignments

universeInstances :: Property
universeInstances = forAll (chooseInt (0, 4)) $ \arity ->
  forAll (vectorOf arity (sized level)) $ \arguments ->
    let names = take arity (map named ["u", "v", "w", "x"])
        e = Pi (Sort (foldr (Max . Param) Zero names)) (Const (named "T") (map Param names))
        h = Header (named "test") names e Safe
        instantiateAt = levelInstances h e
        small = sequence (replicate arity [Zero, Succ Zero])
    in conjoin [instantiateAt us === substituteLevels names us e | us <- arguments : small]

smallerLevel :: Level -> [Level]
smallerLevel (Succ a) = [a]
smallerLevel (Max a b) = [a,b]
smallerLevel (IMax a b) = [a,b]
smallerLevel _ = []
```

同じ入力形から、受理される公理と、未出現の項・型の付かない項を
使うため拒否される公理を作る。

```haskell
runExport :: [B.ByteString] -> Result ()
runExport = checkExport . exportRows

exportRows :: [B.ByteString] -> B.ByteString
exportRows = B.unlines . ("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}" :)

examples :: [(String, Bool)]
examples =
  [ ("capture avoidance", instantiate (Bound 0) (Lam (Sort Zero) (Bound 1)) == Lam (Sort Zero) (Bound 1))
  , ("planned substitution preserves wide indices",
      let j = fromIntegral (maxBound :: Int) + 7
      in plannedBeta id (prepareBeta (Lam (Sort Zero) (Bound j))) [Local 0] == Just (Bound (j-1), []))
  , ("source numbers are scoped to an export", sourceEquality)
  , ("open variables keep their binder during cached inference", cachedBinder)
  , ("weak-head sharing stays within a context", scopedSharing)
  , ("weak-head progress through a projection", weakHeadProgress)
  , ("weak-head beta reduction preserves the remaining arguments", betaArguments)
  , ("definition hints survive decoding", definitionHints)
  , ("same definition can ignore unequal arguments", ignoredArgument)
  , ("definitional equality follows a long chain of aliases", longAlias)
  , ("distinct natural literals compare directly", distinctLiterals)
  , ("data constructors distinguish structure fields", not (sameRecord (Succ Zero) (Succ Zero)))
  , ("proof constructors are irrelevant in data fields", sameRecord (Succ Zero) Zero)
  , ("data fields are irrelevant in proofs", sameRecord Zero (Succ Zero))
  , ("proof field projection", project (Sort Zero) proofValue == Right field)
  , ("proof field projection at an equivalent universe",
      project (Sort (IMax (Succ Zero) Zero)) proofValue == Right field)
  , ("data field projection from Prop",
      project (Sort (Succ Zero)) proofValue == Left (Invalid "projection out of Prop"))
  , ("ill-typed projection target",
      project (Sort Zero) (App (Const ctor []) (Sort Zero)) == Left (Invalid "type mismatch"))
  , ("zero right imax", isZero (IMax (Succ Zero) Zero))
  , ("valid axiom", runExport [nm, ty, axiom] == Right ())
  , ("forward declaration dependency", runExport [nm, nmB, ty, constA, axiomB, axiom] == Right ())
  , ("cycle in declarations",
      runExport [nm, nmB, constA, constB, axiomB, axiomAt 1 3] == Left (Invalid "cyclic declarations"))
  , ("theorem of a non-proposition", rejected [nm, one, ty, type0, theorem])
  , ("duplicate name", rejected [nm,ty,axiom,axiom])
  , ("unknown expression", rejected [nm,axiom])
  , ("loose bound variable", rejected [nm,"{\"bvar\":0,\"ie\":1}",axiom])
  , ("malformed JSON", rejected ["{"])
  ]
  where
    sourceEquality =
      let shared = atSource 0 (Lam (Sort Zero) (Bound 0))
      in shared == atSource 1 shared &&
         shared == Lam (Sort Zero) (Bound 0) &&
         shared /= atSource 0 (Lam (Sort Zero) (Sort Zero))
    cachedBinder =
      let domain = foldl (\t i -> atSource i (Pi t t)) (atSource 0 (Sort Zero)) [1..20]
          c = context (Header (named "test") [] domain Safe)
          identityType body = infer M.empty c (atSource 21 (Lam domain body))
      in all ((== Right (Pi domain domain)) . identityType) [Bound 0, Local 0]
    scopedSharing =
      let nat = Const (named "Nat") []
          c = context (Header (named "test") [] nat Safe)
          local k = extendLet c nat (NatLit k)
          termWithBinder = App (Lam nat (Lam nat (Bound 1))) (Local 0)
      in case whnf M.empty (local 0) termWithBinder of
        Lam _ body -> delayed body == Nothing && whnf M.empty (local 1) body == NatLit 1
        _ -> False
    weakHeadProgress =
      let c = context (Header (named "test") [] (Sort Zero) Safe)
          neutral = Local 0
          proj = Proj (named "S") 0
          redex = App (Lam (Sort Zero) (Bound 0)) neutral
      in whnfChanged M.empty c (proj neutral) == Nothing &&
         whnfChanged M.empty c (proj redex) == Just (proj neutral)
    betaArguments =
      let nat = Const (named "Nat") []
          f = Lam (Pi nat (Pi nat nat)) (App (Bound 0) (NatLit 17))
          first = Lam nat (Lam nat (Bound 1))
          h = Header (named "test") [] nat Safe
      in whnf M.empty (context h) (apps f [first, NatLit 29]) == NatLit 17
    definitionHints = and
      [ checkExportWith (inspect hint) () (exportRows [nm, one, ty, type0, definitionRow encoded]) == Right ()
      | (encoded, hint) <- [("{\"regular\":42}", Regular 42), ("\"abbrev\"", Abbrev), ("\"opaque\"", OpaqueHint)]
      ]
      where
        definitionRow hint =
          "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":2,\"value\":1,\"safety\":\"safe\",\"hints\":" <> hint <> "}}"
        inspect hint () (DefinitionWithHint _ actual _)
          | actual == hint = Right ()
        inspect _ () _ = Left (Invalid "unexpected definition hint")
    ignoredArgument =
      let f = named "ignore"
          ty' = Sort (Succ Zero)
          h = Header f [] (Pi ty' ty') Safe
          env = M.singleton f (h, Transparent (Regular 1) (const (Lam ty' (Sort Zero))))
      in defEq env (context h) (App (Const f []) (Sort Zero)) (App (Const f []) (Pi (Sort Zero) (Sort Zero)))
    longAlias =
      let alias i = Number (named "alias") i
          target = named "target"
          n = 400
          ty' = Sort (Succ Zero)
          h = Header target [] ty' Safe
          entry i = (alias i, (h { name = alias i }, Transparent (Regular (n - i)) (const (Const (next i) []))))
          next i = if i == n then target else alias (i + 1)
          env = M.fromList ((target, (h, Postulate)) : map entry [0..n])
      in defEq env (context h) (Const (alias 0) []) (Const target []) &&
         not (defEq env (context h) (Const (alias 0) []) (Sort Zero))
    distinctLiterals =
      let n = 10 ^ (100 :: Int)
          h = Header (named "test") [] (Sort Zero) Safe
      in not (defEq M.empty (context h) (NatLit n) (NatLit (n + 1)))
    sameRecord recordLevel fieldLevel =
      let record = named "Record"
          make = named "Record.mk"
          choice = named "Choice"
          left = named "Choice.left"
          right = named "Choice.right"
          h = Header record [] (Sort recordLevel) Safe
          familyEntry key universe ctors =
            let ty = Header key [] (Sort universe) Safe
            in (key, (ty, IsFamily (Family ty 0 0 [key] ctors 0 False False)))
          ctorEntry key parent nf ty =
            let ch = Header key [] ty Safe
            in (key, (ch, IsConstructor (Constructor ch parent 0 0 nf)))
          choiceType = Const choice []
          env = M.fromList
            [ familyEntry record recordLevel [make]
            , familyEntry choice fieldLevel [left, right]
            , ctorEntry make record 1 (Pi choiceType (Const record []))
            , ctorEntry left choice 0 choiceType
            , ctorEntry right choice 0 choiceType
            ]
          value n = App (Const make []) (Const n [])
      in defEq env (context h) (value left) (value right)
    family = named "S"
    ctor = named "S.mk"
    witnessName = named "witness"
    proofValue = Const witnessName []
    field = Const (named "A") []
    project sort value =
      let h = Header family [] (Sort Zero) Safe
          constructor = Header ctor [] (Pi field (Const family [])) Safe
          env = M.fromList
            [(family, (h, IsFamily (Family h 0 0 [family] [ctor] 0 False False))),
             (ctor, (constructor, IsConstructor (Constructor constructor family 0 0 1))),
             (named "A", (Header (named "A") [] sort Safe, Postulate)),
             (witnessName, (Header witnessName [] (Const family []) Safe, Postulate))]
      in infer env (context h) (Proj family 0 value)
    rejected xs = case runExport xs of
      Left (Invalid _) -> True
      _ -> False
    nm = "{\"str\":{\"pre\":0,\"str\":\"a\"},\"in\":1}"
    ty = "{\"sort\":0,\"ie\":1}"
    one = "{\"succ\":0,\"il\":1}"
    type0 = "{\"sort\":1,\"ie\":2}"
    theorem = "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":2,\"value\":1}}"
    nmB = "{\"str\":{\"pre\":0,\"str\":\"b\"},\"in\":2}"
    constA = "{\"const\":{\"name\":1,\"us\":[]},\"ie\":2}"
    constB = "{\"const\":{\"name\":2,\"us\":[]},\"ie\":3}"
    axiom = axiomAt 1 1
    axiomB = axiomAt 2 2
    axiomAt :: Int -> Int -> B.ByteString
    axiomAt n t = B.pack ("{\"axiom\":{\"name\":" ++ show n ++
      ",\"levelParams\":[],\"type\":" ++ show t ++ ",\"isUnsafe\":false}}")

main :: IO ()
main =
  mapM_ assert examples >>
  traverse (quickCheckWithResult stdArgs { maxSuccess = 500, replay = Just (mkQCGen 41035, 0) })
    [substitution,batchSubstitution,plannedSubstitution,nestedSubstitution,scopeRange,opening,universes,universeInstances] >>= \results ->
      if all isSuccess results then pure () else exitFailure
  where
    assert (description, ok) = if ok then pure () else putStrLn description >> exitFailure
```

<!-- vim: set filetype=markdown : -->
