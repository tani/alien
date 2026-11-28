module Main (main) where

import qualified Clean_Isabelle as Kernel
import System.Exit (die)

main :: IO ()
main =
  if Kernel.kernel_smoke
    then putStrLn "Isabelle/HOL kernel smoke tests passed"
    else die "Isabelle/HOL kernel smoke tests failed"
