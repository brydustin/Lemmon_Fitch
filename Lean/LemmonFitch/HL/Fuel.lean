/-
Port of LF_HLW_Fuel.thy: the fuelled emitter is independent of surplus fuel.
-/
import LemmonFitch.HL.Layout
import LemmonFitch.HL.Derivation

namespace LF

theorem hlEmitDerivationsUsing_cong {emit emit' : Int → Nat → HlDerivation → HlEmitResult} :
    ∀ {ds : List HlDerivation}, (∀ d ∈ ds, ∀ first count, emit first count d = emit' first count d) →
      ∀ first count, hlEmitDerivationsUsing emit first count ds = hlEmitDerivationsUsing emit' first count ds
  | [], _, _, _ => rfl
  | d :: ds, h, first, count => by
      simp only [hlEmitDerivationsUsing, h d List.mem_cons_self,
        hlEmitDerivationsUsing_cong (ds := ds) (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem hlListSize_mem : ∀ {ds : List HlDerivation} {e : HlDerivation}, e ∈ ds →
    hlDerivationSize e ≤ hlListSize ds
  | d :: ds, e, h => by
      simp only [hlListSize]
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := hlListSize_mem h; omega

theorem hlEmitDerivationFuel_stable : ∀ (fuel fuel2 : List Unit) (base : Nat) (env : HlLayoutEnvironment)
    (scope : List HlFormula) (first : Int) (count : Nat) (d : HlDerivation),
    hlDerivationSize d < fuel.length → hlDerivationSize d < fuel2.length →
      hlEmitDerivationFuel fuel base env scope first count d =
        hlEmitDerivationFuel fuel2 base env scope first count d
  | [], _, _, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: fs, _ :: gs, base, env, scope, first, count, .mk phi rule, h1, h2 => by
      have ih : ∀ e, hlDerivationSize e ≤ hlRuleSize rule → ∀ env scope first count,
          hlEmitDerivationFuel fs base env scope first count e =
            hlEmitDerivationFuel gs base env scope first count e := fun e he env scope first count =>
        hlEmitDerivationFuel_stable fs gs base env scope first count e
          (by simp only [hlDerivationSize, List.length_cons] at h1; omega)
          (by simp only [hlDerivationSize, List.length_cons] at h2; omega)
      cases rule with
      | propTaut ds =>
          simp only [hlEmitDerivationFuel]
          rw [hlEmitDerivationsUsing_cong (emit' := fun nx ct d => hlEmitDerivationFuel gs base env scope nx ct d)
            (fun e he first count => ih e (by simp only [hlRuleSize]; exact hlListSize_mem he) _ _ _ _)]
      | _ =>
          simp only [hlEmitDerivationFuel]
          try simp (disch := simp only [hlRuleSize, hlRepairDerivation_size]; omega) only [ih]

theorem hlEmitDerivationFuel_sufficient {fuel : List Unit} {d : HlDerivation} (base : Nat)
    (env : HlLayoutEnvironment) (scope : List HlFormula) (first : Int) (count : Nat)
    (h : hlDerivationSize d < fuel.length) :
    hlEmitDerivationFuel fuel base env scope first count d = hlEmitDerivation base env scope first count d :=
  hlEmitDerivationFuel_stable _ _ _ _ _ _ _ _ h (by simp)

end LF
