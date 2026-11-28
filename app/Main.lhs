    {- -*- mode: markdown; -*- -}

# コマンドから検査する

ファイルを読むところだけが入出力である。検査結果は、Arena の契約に
従って終了コードに変換する。

```haskell
module Main (main) where

import Clean.Export (checkExport)
import Clean.Syntax (Failure(..))
import Control.Exception (IOException, evaluate, try)
import qualified Data.ByteString.Lazy as B
import System.Environment (getArgs)
import System.Exit (ExitCode(..), exitWith)
import System.IO (hPutStrLn, stderr, IOMode(ReadMode), withBinaryFile)

main :: IO ()
main = getArgs >>= \args -> case args of
  [file] -> readExport file >>= finish
  _ -> die 64 "usage: clean FILE"

readExport :: FilePath -> IO (Either IOException (Either Failure ()))
readExport file = try (withBinaryFile file ReadMode (\handle ->
  B.hGetContents handle >>= evaluate . checkExport))

finish :: Either IOException (Either Failure ()) -> IO ()
finish result = case result of
  Left err -> die 3 (show err)
  Right (Left (Invalid err)) -> die 1 err
  Right (Left (Unsupported err)) -> die 2 err
  Right (Right ()) -> pure ()

die :: Int -> String -> IO ()
die status message = hPutStrLn stderr message >> exitWith (ExitFailure status)
```

<!-- vim: set filetype=markdown : -->
