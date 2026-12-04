(* What the checked translation returns on the examples the paper displays. *)

theory LF_Construction_Examples
  imports LF_Round_Trip
begin

text \<open>On each source below the direct translation fails or returns an incorrect
  proof, so the checked translation takes the tree route.  @{thm [source] exE_repair}
  is in \<^file>\<open>LF_Examples.thy\<close> and \<open>ex12_unfolds\<close> in
  \<^file>\<open>LF_Citation_Graph.thy\<close>.\<close>

text \<open>Example 11 unfolds to two nested discharges, that of assumption 2 outside
  that of assumption 1.\<close>

definition ex11_deriv :: deriv where
  "ex11_deriv =
     Deriv (Qf \<longrightarrow>\<^sub>o (Pf \<longrightarrow>\<^sub>o (Pf \<and>\<^sub>o Qf))) (DCP 2 Qf
       (Deriv (Pf \<longrightarrow>\<^sub>o (Pf \<and>\<^sub>o Qf)) (DCP 1 Pf
         (Deriv (Pf \<and>\<^sub>o Qf) (DAndIntro (Deriv Pf (DAssume 1)) (Deriv Qf (DAssume 2)))))))"

lemma ex11_unfolds: "toDerivation ex11 = Inr ex11_deriv"
  by eval

text \<open>The emitted proof opens the subproof for \<open>Q\<close> first, so the discharges are
  last in, first out.\<close>

theorem ex11_tree_route:
  "lemmonToFitchChecked ex11 = Inr (ViaTree, ex11_tree) \<and> fitchCorrect ex11_tree"
  by eval

text \<open>Line 3 of Example 12 is emitted before the subproof, so nothing is trapped.\<close>

definition ex12_tree :: fitch_proof where
  "ex12_tree =
     [ \<langle>1, Pf, FPremise\<rangle>\<^sub>F
     , \<langle>2, Pf \<or>\<^sub>o Rf, FOrIntroL 1\<rangle>\<^sub>F
     , \<lbrakk>3 : Qf; [\<langle>4, Qf \<and>\<^sub>o Qf, FAndIntro 3 3\<rangle>\<^sub>F]\<rbrakk>\<^sub>F
     , \<langle>5, Qf \<longrightarrow>\<^sub>o (Qf \<and>\<^sub>o Qf), FCP (3, 4)\<rangle>\<^sub>F
     , \<langle>6, (Pf \<or>\<^sub>o Rf) \<and>\<^sub>o (Qf \<longrightarrow>\<^sub>o (Qf \<and>\<^sub>o Qf)), FAndIntro 2 5\<rangle>\<^sub>F ]"

theorem ex12_tree_route:
  "lemmonToFitchChecked ex12 = Inr (ViaTree, ex12_tree) \<and> fitchCorrect ex12_tree"
  by eval

text \<open>The unfolding keeps only the conclusion's ancestors: line 4 of @{const c27} is
  dropped, and what remains is the Section 2 proof.\<close>

theorem c27_tree_route: "lemmonToFitchChecked c27 = Inr (ViaTree, sec2_fitch)"
  by eval

text \<open>The repair renames \<open>a\<close> to the fresh name \<open>cc\<close> at line 3.\<close>

definition thm22_fitch_tree :: fitch_proof where
  "thm22_fitch_tree =
     [ \<langle>1, allx_G, FPremise\<rangle>\<^sub>F
     , \<lbrakk>2 : Ff an;
          [ \<langle>3, Gf (namedTerm (STR ''cc'')), FForallElim 1\<rangle>\<^sub>F
          , \<langle>4, ally_G, FForallIntro 3\<rangle>\<^sub>F
          , \<langle>5, Ff an \<and>\<^sub>o ally_G, FAndIntro 2 4\<rangle>\<^sub>F ]\<rbrakk>\<^sub>F
     , \<langle>6, Ff an \<longrightarrow>\<^sub>o (Ff an \<and>\<^sub>o ally_G), FCP (2, 5)\<rangle>\<^sub>F ]"

theorem thm22_tree_route:
  "lemmonToFitchChecked thm22_lemmon = Inr (ViaTree, thm22_fitch_tree) \<and>
   fitchCorrect thm22_fitch_tree"
  by eval

text \<open>Only the conclusion's ancestors remain: source lines 1 and 4, renumbered 1
  and 2.\<close>

theorem premMid_tree_route:
  "lemmonToFitchChecked premMid = Inr (ViaTree, premMid_tree) \<and> fitchCorrect premMid_tree"
  by eval

end
