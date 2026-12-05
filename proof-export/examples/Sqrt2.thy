(*  \<open>ProofSqrt2\<close> is the certificate proof-export writes for sqrt2.pipe, a Lemmon
    proof that lemmon-checker accepts.  Interpreting its premises in the natural
    numbers gives the irrationality of the square root of 2. *)

theory Sqrt2
  imports ProofSqrt2
begin

text \<open>The natural numbers, with \<open>Sxy\<close> for \<open>y = x\<^sup>2\<close>, \<open>Dxy\<close> for \<open>y = 2x\<close>,
  \<open>Lxy\<close> for \<open>x < y\<close>, and \<open>Zx\<close> for \<open>x = 0\<close>.\<close>

fun natPredicate :: "hl_name \<Rightarrow> nat list \<Rightarrow> bool" where
  "natPredicate P [x, y] \<longleftrightarrow>
     (if P = STR ''S'' then y = x * x
      else if P = STR ''D'' then y = 2 * x
      else if P = STR ''L'' then x < y
      else if P = STR ''='' then x = y
      else False)"
| "natPredicate P [x] \<longleftrightarrow> P = STR ''Z'' \<and> x = 0"
| "natPredicate P _ \<longleftrightarrow> False"

definition natModel :: "nat hl_interpretation" where
  "natModel = \<lparr>hlDomain = UNIV, hlConstantValue = (\<lambda>_. 0),
     hlPredicateValue = natPredicate\<rparr>"

lemma natModel_standard: "hlStandardInterpretation natModel"
  by (simp add: hlStandardInterpretation_def hlStandardEquality_def natModel_def)

text \<open>Premise 1: if \<open>m\<^sup>2\<close> is even, \<open>m\<close> is even.  Premises 2 to 4 are left
  to the simplifier.\<close>

lemma even_of_square_even: "m * m = 2 * (n :: nat) \<Longrightarrow> \<exists>k. m = 2 * k"
proof -
  assume "m * m = 2 * n"
  then have "even (m * m)" by simp
  then have "even m" by simp
  then show ?thesis by (auto elim: evenE)
qed

text \<open>Premise 5: infinite descent, for the solutions of \<open>m\<^sup>2 = 2x\<^sup>2\<close> with
  \<open>x \<noteq> 0\<close>.\<close>

lemma descent:
  assumes step: "\<forall>x :: nat. (\<exists>m. m * m = 2 * (x * x)) \<and> 0 < x \<longrightarrow>
                   (\<exists>y. (\<exists>m. m * m = 2 * (y * y)) \<and> 0 < y \<and> y < x)"
  shows "\<forall>m. m * m = 2 * (x * x) \<longrightarrow> (x :: nat) = 0"
proof (induction x rule: less_induct)
  case (less x)
  show ?case
  proof (intro allI impI, rule ccontr)
    fix m
    assume "m * m = 2 * (x * x)" and "x \<noteq> 0"
    then obtain y m' where "m' * m' = 2 * (y * y)" "0 < y" "y < x"
      using step by blast
    with less show False by blast
  qed
qed

lemma premises_hold: "list_all (hlSatisfies natModel a) (hlOpenPremises source)"
  unfolding open_premises
  apply (simp add: natModel_def)
  using even_of_square_even descent by blast

theorem sqrt_two_irrational: "\<nexists>x m :: nat. x \<noteq> 0 \<and> m * m = 2 * (x * x)"
proof -
  have "hlModelEntails natModel (hlOpenPremises source) (the (hlConclusion source))"
    using sound [OF natModel_standard] unfolding open_premises conclusion by simp
  then have "hlSatisfies natModel (\<lambda>_. 0) (the (hlConclusion source))"
    using premises_hold unfolding hlModelEntails_def by blast
  then have "\<forall>x :: nat. (\<forall>m. m * m \<noteq> 2 * (x * x)) \<or> x = 0"
    unfolding conclusion by (simp add: natModel_def)
  then show ?thesis by blast
qed

end
