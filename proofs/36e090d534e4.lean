/-
  OpenGoat P vs NP hub - task 36e090d534e4
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 05:32 (UTC+2)
-/
import Mathlib

theorem OG.S4a5a837000e09cdb2b3f2e4a9c9307fd : ∀ (F : Type) [Field F] (m : ℕ) (α : Fin m → F), Function.Injective α → ∀ (q : Polynomial F), LT.lt q.natDegree m → ∀ z : F, q.eval z = ∑ j : Fin m, (∏ k ∈ Finset.univ.erase j, (z - α k) / (α j - α k)) * q.eval (α j) := by
  intro F _ m α hα q hq z
  have hinj : Set.InjOn α (Finset.univ : Finset (Fin m)) := fun a _ b _ h => hα h
  have hdeg : q.degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hq)
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, mul_comm, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl (fun k _ => ?_)
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]
