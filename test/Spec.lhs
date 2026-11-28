    {- -*- mode: markdown; -*- -}

# 規則を小さい項で確かめる

具体例で境界を押さえ、生成した項で置換と宇宙レベルの性質を調べる。
変数の添字がスコープに収まるよう、生成器に束縛の深さを渡す。

```haskell
{-# LANGUAGE OverloadedStrings #-}
module Main (main) where

import Clean.Export (checkExport)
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
  _ -> True

term :: Int -> Int -> Gen Expr
term d size = oneof (atoms ++ compounds)
  where
    atoms = [pure (Sort Zero)] ++ [Bound . fromIntegral <$> chooseInt (0,d-1) | d > 0]
    sub n = term n (size `div` 2)
    compounds = [g | size > 0, g <- [App <$> sub d <*> sub d,
                   Lam <$> sub d <*> sub (d+1), Pi <$> sub d <*> sub (d+1)]]

level :: Int -> Gen Level
level size = oneof (atoms ++ [g | size > 0, g <- [Succ <$> sub, Max <$> sub <*> sub, IMax <$> sub <*> sub]])
  where
    atoms = [pure Zero, Param <$> elements [named "u", named "v", named "w"]]
    sub = level (size `div` 2)

substitution :: Property
substitution =
  forAllShrink (sized (term 0)) (smallerTerm 0) $ \a ->
    forAllShrink (sized (term 1)) (smallerTerm 1) $ scoped 0 . instantiate a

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
runExport xs = checkExport (B.unlines
  ("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}" : xs))

examples :: [(String, Bool)]
examples =
  [ ("capture avoidance", instantiate (Bound 0) (Lam (Sort Zero) (Bound 1)) == Lam (Sort Zero) (Bound 1))
  , ("zero right imax", isZero (IMax (Succ Zero) Zero))
  , ("valid axiom", runExport [nm, ty, axiom] == Right ())
  , ("duplicate name", rejected [nm,ty,axiom,axiom])
  , ("unknown expression", rejected [nm,axiom])
  , ("loose bound variable", rejected [nm,"{\"bvar\":0,\"ie\":1}",axiom])
  , ("malformed JSON", rejected ["{"])
  ]
  where
    rejected xs = case runExport xs of
      Left (Invalid _) -> True
      _ -> False
    nm = "{\"str\":{\"pre\":0,\"str\":\"a\"},\"in\":1}"
    ty = "{\"sort\":0,\"ie\":1}"
    axiom = "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}"

main :: IO ()
main =
  mapM_ assert examples >>
  traverse (quickCheckWithResult stdArgs { maxSuccess = 500, replay = Just (mkQCGen 41035, 0) })
    [substitution,universes] >>= \results ->
      if all isSuccess results then pure () else exitFailure
  where
    assert (description, ok) = if ok then pure () else putStrLn description >> exitFailure
```

<!-- vim: set filetype=markdown : -->
