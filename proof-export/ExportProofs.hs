{-# OPTIONS_GHC -Wall #-}
-- | export-proofs [--lean] [--isabelle] OUTDIR FILE.pipe ...
--
-- With --lean only the Lean files are written, with --isabelle only the
-- Isabelle theories; with neither, both.
-- For each proof file that lemmon-checker's parser reads, writes a Lean file
-- and an Isabelle theory under OUTDIR (see Export), and prints the checker's
-- verdict.
module Main (main) where

import Export (Target(..), exportProof)

import Data.Char (isAlphaNum, toUpper)
import GHC.IO.Encoding (setLocaleEncoding, utf8)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.FilePath (takeBaseName)
import Control.Monad (forM_)

proofName :: FilePath -> String
proofName f = case filter isAlphaNum (takeBaseName f) of
  c : cs -> "Proof" ++ toUpper c : cs
  [] -> "Proof"

main :: IO ()
main = do
  setLocaleEncoding utf8
  args <- getArgs
  let (flags, rest) = span ((== "--") . take 2) args
      target
        | null flags = Target True True
        | otherwise = Target ("--lean" `elem` flags) ("--isabelle" `elem` flags)
      known = all (`elem` ["--lean", "--isabelle"]) flags
  case rest of
    out : files@(_ : _) | known ->
      forM_ files $ \f -> do
        msg <- readFile f >>= exportProof target out (proofName f) f
        putStrLn (f ++ ": " ++ msg)
    _ -> putStrLn "usage: export-proofs [--lean] [--isabelle] OUTDIR FILE.pipe ..." >> exitFailure
