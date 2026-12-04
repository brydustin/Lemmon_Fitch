{-# OPTIONS_GHC -Wall #-}
-- | Facts about a source proof that both printers state.
module Source (Verdict(..), rows, openPremises) where

import ProofTypes
import qualified Data.Set as S
import Data.Char (isSpace, toUpper)

-- | What lemmon-checker says about a proof: accepted, with whether the proof
-- is also hlPaperCorrect, or rejected, with its verdict on each line.
data Verdict = Accepted Bool | Rejected [Bool]

-- | The rows the parser reads: nonempty, trimmed, without a PROOF header.
rows :: String -> [String]
rows txt = case filter (not . null) (map trim (lines txt)) of
  h : rest | map toUpper h == "PROOF" -> rest
  rs -> rs
  where trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace

-- | The premises the last line depends on, in proof order: what
-- hlOpenPremises computes in Lean and in Isabelle.
openPremises :: Proof -> [PredFormula]
openPremises [] = []
openPremises p =
  [ formula l | l <- p, justification l == Assumption
              , lineNumber l `S.member` references (last p) ]
