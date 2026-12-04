{-# OPTIONS_GHC -Wall #-}
-- | export-proofs OUTDIR FILE.pipe ...
--
-- For each proof file that lemmon-checker's parser reads, writes a Lean file
-- and an Isabelle theory under OUTDIR (see Export), and prints the checker's
-- verdict.
module Main (main) where

import Export (exportProof)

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
  case args of
    out : files@(_ : _) ->
      forM_ files $ \f -> do
        msg <- readFile f >>= exportProof out (proofName f) f
        putStrLn (f ++ ": " ++ msg)
    _ -> putStrLn "usage: export-proofs OUTDIR FILE.pipe ..." >> exitFailure
