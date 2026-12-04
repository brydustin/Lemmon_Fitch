{-# OPTIONS_GHC -Wall #-}
-- | suite-export OUTDIR
--
-- Exports each case of lemmon-checker's regression suite (test/Tests.hs), as
-- export-proofs does for a proof file.  Cases are numbered by their place in
-- their group.  run.sh
-- compiles a copy of Tests.hs renamed to the module Tests; the original is
-- not changed.
module Main (main) where

import Tests (suite, Case(..))
import Export (Target(..), exportProof)

import Data.Char (isAlphaNum, toUpper)
import GHC.IO.Encoding (setLocaleEncoding, utf8)
import System.Environment (getArgs)
import System.Exit (exitFailure)
import Control.Monad (forM_)

main :: IO ()
main = do
  setLocaleEncoding utf8
  args <- getArgs
  case args of
    [out] ->
      forM_ suite $ \(group, cases) ->
        forM_ (zip [1 :: Int ..] cases) $ \(n, c) -> do
          let name = "Suite" ++ camel group ++ show n
              source = "lemmon-checker test/Tests.hs, " ++ group ++ ": " ++ caseName c
          msg <- exportProof (Target True True) out name source (caseText c)
          putStrLn (group ++ " " ++ show n ++ ": " ++ msg)
    _ -> putStrLn "usage: suite-export OUTDIR" >> exitFailure
  where
    camel = concatMap cap . words . map (\ch -> if isAlphaNum ch then ch else ' ')
    cap (ch : cs) = toUpper ch : cs
    cap [] = []
