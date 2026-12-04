{-# OPTIONS_GHC -Wall -Werror=incomplete-patterns #-}
-- | The Isabelle theory for a proof that lemmon-checker accepts.
--
-- The proof is written in the hl_* datatypes of LF_HLW_Formula.thy and
-- LF_HLW.thy, which the Isabelle-generated kernel exports and
-- differential/Adapter.hs targets, so every clause below is forced.  The
-- theory states the same theorems as the Lean file, with the same names,
-- proved by evaluation and by hlCorrect_sound and hlPaperCorrect_toFitch.
module IsabelleExport (proofToIsabelle) where

import ProofTypes
import Source (Verdict(..), openPremises)
import qualified Data.Set as S
import Data.Char (isAscii, isPrint)
import Data.List (intercalate)

-- | A name as a String.literal, which holds printable ASCII only.
str :: String -> Either String String
str s
  | all ok s  = Right ("(STR ''" ++ s ++ "'')")
  | otherwise = Left ("the name " ++ show s ++ " is not printable ASCII")
  where ok c = isAscii c && isPrint c && c `notElem` "'\\"

int :: Int -> String
int n
  | n < 0     = "(- " ++ show (negate n) ++ ")"
  | otherwise = show n

paren :: String -> String
paren s = "(" ++ s ++ ")"

term :: Term -> Either String String
term (Var x)   = ("HL_Var " ++) <$> str x
term (Const a) = ("HL_Const " ++) <$> str a

fm :: PredFormula -> Either String String
fm (Predicate p ts) = do
  p' <- str p
  ts' <- mapM term ts
  pure ("HL_Predicate " ++ p' ++ " [" ++ intercalate ", " ts' ++ "]")
fm (Boolean b)   = Right ("HL_Boolean " ++ if b then "True" else "False")
fm (Not p)       = ("HL_Not " ++) <$> arg p
fm (And p q)     = bin "HL_And" p q
fm (Or p q)      = bin "HL_Or" p q
fm (Implies p q) = bin "HL_Implies" p q
fm (Iff p q)     = bin "HL_Iff" p q
fm (ForAll x p)  = quant "HL_ForAll" x p
fm (Exists x p)  = quant "HL_Exists" x p

arg :: PredFormula -> Either String String
arg p = paren <$> fm p

bin :: String -> PredFormula -> PredFormula -> Either String String
bin c p q = do
  p' <- arg p
  q' <- arg q
  pure (c ++ " " ++ p' ++ " " ++ q')

quant :: String -> String -> PredFormula -> Either String String
quant c x p = do
  x' <- str x
  p' <- arg p
  pure (c ++ " " ++ x' ++ " " ++ p')

just :: Justification -> String
just Assumption         = "HL_Assumption"
just (MP a b)           = "HL_MP " ++ ints [a, b]
just (MT a b)           = "HL_MT " ++ ints [a, b]
just (DN a)             = "HL_DN " ++ int a
just (CP a b)           = "HL_CP " ++ ints [a, b]
just (AndIntro a b)     = "HL_AndIntro " ++ ints [a, b]
just (AndElim a)        = "HL_AndElim " ++ int a
just (OrIntro a)        = "HL_OrIntro " ++ int a
just (OrElim a b c d e) = "HL_OrElim " ++ ints [a, b, c, d, e]
just (RAA a b)          = "HL_RAA " ++ ints [a, b]
just (ForallElim a)     = "HL_ForallElim " ++ int a
just (ExistsIntro a)    = "HL_ExistsIntro " ++ int a
just (ForallIntro a)    = "HL_ForallIntro " ++ int a
just (ExistsElim a b c) = "HL_ExistsElim " ++ ints [a, b, c]
just EqIntro            = "HL_EqIntro"
just (EqElim a b)       = "HL_EqElim " ++ ints [a, b]
just LEM                = "HL_LEM"
just (PropTaut ms)      = "HL_PropTaut [" ++ intercalate ", " (map int ms) ++ "]"
just (IffIntro a b)     = "HL_IffIntro " ++ ints [a, b]
just (IffElim a b)      = "HL_IffElim " ++ ints [a, b]
just (QN a)             = "HL_QN " ++ int a

ints :: [Int] -> String
ints = unwords . map int

refs :: S.Set Int -> String
refs s = "{" ++ intercalate ", " (map int (S.toList s)) ++ "}"

line :: ProofLine -> Either String String
line l = do
  f <- fm (formula l)
  pure ("HL_ProofLine " ++ int (lineNumber l) ++ " (" ++ f ++ ") "
        ++ atom (just (justification l)) ++ " " ++ refs (references l))
  where atom j = if ' ' `elem` j then paren j else j

-- | A source row in Isabelle symbols, for the theory's text.
symbols :: String -> String
symbols = concatMap sym
  where
    sym '¬' = "\\<not>"
    sym '→' = "\\<rightarrow>"
    sym '∧' = "\\<and>"
    sym '∨' = "\\<or>"
    sym '∀' = "\\<forall>"
    sym '∃' = "\\<exists>"
    sym '↔' = "\\<leftrightarrow>"
    sym '⊥' = "\\<bottom>"
    sym '⊤' = "\\<top>"
    sym c | isAscii c = [c]
          | otherwise = "?"

-- | The theory for a proof.  @name@ is the theory name, @source@ the file it
-- came from, and @srcRows@ the source rows, one per line.
proofToIsabelle :: String -> FilePath -> [String] -> Verdict -> Proof -> Either String String
proofToIsabelle name source srcRows verdict p = do
  ls <- mapM line p
  prems <- mapM fm (openPremises p)
  concl <- fm (formula (last p))
  let premList = "[" ++ intercalate ", " prems ++ "]"
      body = case verdict of
        Accepted paper ->
          [ "text \\<open>The checker's rules, run on every line, accept the proof.\\<close>"
          , "theorem accepted: \"hlCorrect source\""
          , "  by eval"
          , ""
          , "text \\<open>The premises the last line depends on, and its formula.\\<close>"
          , "lemma open_premises: \"hlOpenPremises source = " ++ premList ++ "\""
          , "  by eval"
          , ""
          , "lemma conclusion: \"hlConclusion source = Some (" ++ concl ++ ")\""
          , "  by eval"
          , ""
          , "text \\<open>The conclusion follows from the premises in every standard interpretation.\\<close>"
          , "theorem sound:"
          , "  assumes \"hlStandardInterpretation M\""
          , "  shows \"hlModelEntails M " ++ premList
          , "           (" ++ concl ++ ")\""
          , "  unfolding hlModelEntails_def open_premises [symmetric]"
          , "  using hlCorrect_sound [OF accepted assms conclusion] by blast"
          , ""
          ] ++ fitch paper
        Rejected vs ->
          [ "text \\<open>The checker's rules, run on each line, reach the checker's verdict"
          , "  on every one.\\<close>"
          , "theorem verdicts: \"map (hlLineOK source) source = ["
              ++ intercalate ", " [ if v then "True" else "False" | v <- vs ] ++ "]\""
          , "  by eval"
          , ""
          , "text \\<open>So the proof is rejected.\\<close>"
          , "theorem rejected: \"\\<not> hlCorrect source\""
          , "  by eval"
          , ""
          ]
  pure $ unlines $
    [ "(* Generated by proof-export from " ++ symbols source ++ ","
    , "   which lemmon-checker " ++ said ++ ". *)"
    , ""
    , "theory " ++ name
    , "  imports Lemmon_Fitch.Lemmon_Fitch"
    , "begin"
    , ""
    , "text \\<open>The source rows, one for each line of \\<open>source\\<close>:"
    ] ++ map (("  \\<open>" ++) . (++ "\\<close>") . symbols) srcRows ++
    [ "\\<close>"
    , ""
    , "definition source :: hl_proof where"
    , "  \"source ="
    ] ++ zipWith (\i l -> (if i == (0 :: Int) then "     [ " else "     , ") ++ l) [0 ..] ls ++
    [ "     ]\""
    , ""
    ] ++ body ++
    [ "end"
    ]
  where
    said = case verdict of
      Accepted _ -> "accepts"
      Rejected vs -> "rejects at line " ++ intercalate ", "
        [ int (lineNumber l) | (l, False) <- zip p vs ]
    fitch True =
      [ "text \\<open>The proof also meets the paper's conditions on dependency sets and line order.\\<close>"
      , "lemma paperCorrect: \"hlPaperCorrect source\""
      , "  by eval"
      , ""
      , "lemma nonempty: \"source \\<noteq> []\""
      , "  by (simp add: source_def)"
      , ""
      , "text \\<open>So the checked translation gives a correct Fitch proof with the same conclusion.\\<close>"
      , "theorem fitch:"
      , "  \"\\<exists>route F. hlLemmonToFitchChecked source = Inr (route, F) \\<and>"
      , "     hlFitchCorrect F \\<and> hlFitchConclusion F = hlConclusion source\""
      , "  using hlPaperCorrect_toFitch [OF paperCorrect nonempty] by blast"
      , ""
      ]
    fitch False =
      [ "text \\<open>The proof is not \\<open>hlPaperCorrect\\<close>: it breaks the paper's"
      , "  conditions on dependency sets or line order, which the checker does not"
      , "  impose.  So no Fitch translation theorem is stated.\\<close>"
      , ""
      ]
