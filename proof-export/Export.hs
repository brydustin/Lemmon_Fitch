{-# OPTIONS_GHC -Wall #-}
-- | Parse a proof with lemmon-checker's parser and check it with its checker,
-- then write OUTDIR/lean/<name>.lean, OUTDIR/isabelle/<name>.thy, or both.  For an
-- accepted proof they state that it is accepted and sound; whether it is also
-- hlPaperCorrect, and so has the Fitch translation theorem, is decided by the
-- Isabelle-generated kernel.  For a rejected proof they state the checker's
-- verdict on each line.
module Export (Target(..), exportProof) where

import PipeParse (parsePipeProof)
import LemmonChecker (checkProof, proofValid, LineReport(..))
import qualified LemmonFitch as L
import Adapter (adaptProof)
import LeanExport (proofToLean)
import IsabelleExport (proofToIsabelle)
import Source (Verdict(..), rows)

import Control.Monad (when)
import System.Directory (createDirectoryIfMissing)
import System.FilePath ((</>))

-- | Which files to write.
data Target = Target { lean :: Bool, isabelle :: Bool }

exportProof :: Target -> FilePath -> String -> String -> String -> IO String
exportProof target out name source text =
  case parsePipeProof text of
    Left e -> pure ("parse error: " ++ e)
    Right [] -> pure "empty"
    Right p -> do
      let rep = checkProof p
          verdict
            | proofValid rep = Accepted (L.hlPaperCorrect (adaptProof p))
            | otherwise = Rejected [ either (const False) (const True) (lrNote r) | r <- rep ]
          srcRows = rows text
      when (lean target) $ do
        createDirectoryIfMissing True (out </> "lean")
        writeFile (out </> "lean" </> name ++ ".lean") (proofToLean name source srcRows verdict p)
      isa <- if not (isabelle target) then pure "" else
        case proofToIsabelle name source srcRows verdict p of
          Right thy -> do
            createDirectoryIfMissing True (out </> "isabelle")
            writeFile (out </> "isabelle" </> name ++ ".thy") thy
            pure ""
          Left e -> pure (", no Isabelle theory: " ++ e)
      pure $ case verdict of
        Accepted paper -> "accepted" ++ isa
          ++ if paper then "" else " (not hlPaperCorrect: no Fitch theorem)"
        Rejected _ -> case [ (lrNum r, e) | r <- rep, Left e <- [lrNote r] ] of
          (n, e) : _ -> "rejected at line " ++ show n ++ isa ++ ": " ++ firstLine e
          [] -> "rejected" ++ isa
  where firstLine = takeWhile (/= '\n')
