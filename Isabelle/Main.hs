module Main (main) where

import Clean.Export (checkExportWith)
import qualified Clean.Syntax as Wire
import qualified Clean_Isabelle as HOL
import Control.Exception (IOException, evaluate, try)
import qualified Data.ByteString.Lazy as Bytes
import Data.Char (ord)
import qualified Data.Text as Text
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (IOMode (ReadMode), hPutStrLn, stderr, withBinaryFile)

main :: IO ()
main = getArgs >>= dispatch
  where
    dispatch [file] = readExport file >>= finish
    dispatch _ = failWith 64 "usage: clean-isabelle FILE.ndjson"

readExport :: FilePath -> IO (Either IOException (Wire.Result ()))
readExport file = try (withBinaryFile file ReadMode (\handle ->
  Bytes.hGetContents handle >>= evaluate . checkExportWith add HOL.empty_env))
  where
    add env decl = case HOL.add_decl env (declaration decl) of
      HOL.Accepted next -> Right next
      HOL.Rejected reason -> Left (Wire.Invalid reason)

finish :: Either IOException (Wire.Result ()) -> IO ()
finish verdict = case verdict of
  Left err -> failWith 3 (show err)
  Right (Left (Wire.Invalid reason)) -> failWith 1 reason
  Right (Left (Wire.Unsupported reason)) -> failWith 2 reason
  Right (Right ()) -> pure ()

failWith :: Int -> String -> IO ()
failWith status message = hPutStrLn stderr message >> exitWith (ExitFailure status)

nat :: Integral a => a -> HOL.Nat
nat = HOL.nat_of_integer . toInteger

characters :: Text.Text -> [HOL.Nat]
characters = map (nat . ord) . Text.unpack

name :: Wire.Name -> HOL.Name
name n = case n of
  Wire.Anonymous -> HOL.Anonymous
  Wire.Segment parent segment -> HOL.Segment (name parent) (characters segment)
  Wire.Number parent index -> HOL.Number (name parent) (nat index)

level :: Wire.Level -> HOL.Level
level l = case l of
  Wire.Zero -> HOL.Zero
  Wire.Succ a -> HOL.Succ (level a)
  Wire.Max a b -> HOL.Max (level a) (level b)
  Wire.IMax a b -> HOL.IMax (level a) (level b)
  Wire.Param n -> HOL.Param (name n)

expr :: Wire.Expr -> HOL.Expr
expr root = convert root
  where
    convert = Wire.shareSource (Wire.sourceGraph root) node
    node e = case e of
      Wire.Bound i -> HOL.BVar (nat i)
      Wire.Local i -> HOL.FVar (HOL.local_id (toInteger i))
      Wire.Sort u -> HOL.Sort (level u)
      Wire.Const n us -> HOL.Const (name n) (map level us)
      Wire.App f a -> HOL.App (convert f) (convert a)
      Wire.Lam a b -> HOL.Lam (convert a) (convert b)
      Wire.Pi a b -> HOL.Pi (convert a) (convert b)
      Wire.Let a v b -> HOL.LetE (convert a) (convert v) (convert b)
      Wire.Proj n i a -> HOL.Proj (name n) (nat i) (convert a)
      Wire.NatLit k -> HOL.NatLit (nat k)
      Wire.StrLit s -> HOL.StrLit (characters s)

safety :: Wire.Safety -> HOL.Safety
safety s = case s of
  Wire.Safe -> HOL.Safe
  Wire.Unsafe -> HOL.Unsafe
  Wire.Partial -> HOL.Partial

quotKind :: Wire.QuotKind -> HOL.Quot_kind
quotKind k = case k of
  Wire.QType -> HOL.QType
  Wire.QMake -> HOL.QMake
  Wire.QLift -> HOL.QLift
  Wire.QInd -> HOL.QInd

header :: Wire.Header -> HOL.Header
header (Wire.Header n us t mode) = HOL.Header (name n) (map name us) (expr t) (safety mode)

family :: Wire.Family -> HOL.Family
family (Wire.Family h np ni group constructors nn rec reflexive) =
  HOL.Family (header h) (nat np) (nat ni) (map name group) (map name constructors)
    (nat nn) rec reflexive

constructor :: Wire.Constructor -> HOL.Ctor
constructor (Wire.Constructor h parent i np nf) =
  HOL.Constructor (header h) (name parent) (nat i) (nat np) (nat nf)

rule :: Wire.Rule Wire.Expr -> HOL.Rule HOL.Expr
rule (Wire.Rule n nf body) = HOL.Rule (name n) (nat nf) (expr body)

recursor :: Wire.Recursor Wire.Expr -> HOL.Recursor HOL.Expr
recursor (Wire.Recursor h group np ni nm nb k rules) =
  HOL.Recursor (header h) (map name group) (nat np) (nat ni) (nat nm) (nat nb)
    k (map rule rules)

declaration :: Wire.Decl -> HOL.Lean_decl
declaration d = case d of
  Wire.Axiom h -> HOL.Axiom (header h)
  Wire.Definition h value -> HOL.Definition (header h) (expr value)
  Wire.Theorem h value -> HOL.Theorem (header h) (expr value)
  Wire.Opaque h value -> HOL.Opaque (header h) (expr value)
  Wire.Mutual declarations -> HOL.Mutual (map declaration declarations)
  Wire.Quotients headers -> HOL.Quotients [(header h, quotKind k) | (h, k) <- headers]
  Wire.Inductive families constructors recursors ->
    HOL.Inductive (map family families) (map constructor constructors) (map recursor recursors)
