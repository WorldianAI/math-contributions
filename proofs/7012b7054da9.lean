/-
  OpenGoat P vs NP hub - task 7012b7054da9
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:09 (UTC+2)
-/
import Mathlib

theorem OG.S30a236b2a2ca85da542e878dea67caa5 : ∀ (a b z u v y t r n p : ℤ), b ≠ 0 → u ≠ 0 → t ≠ 0 → r ≠ 0 → n ≠ 0 → p ≠ 0 → (z=0 → u*t=v*y) → z*r*(p*b-n*a)=0 → v*r*(p*(n*b)-n*(p*b-n*a))=0 → (a=0 ∧ z=0) ∨ (a ≠ 0 ∧ z ≠ 0 ∧ p*b=n*a) := by
  intro a b z u v y t r n p hb hu ht hr hn hp hz h1 h2
  by_cases ha : a = 0
  · left
    refine ⟨ha, ?_⟩
    subst ha
    have : z*(r*(p*b)) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hr (mul_ne_zero hp hb))
  · right
    have e : v*(r*(n*n*a)) = 0 := by linear_combination h2
    have hv : v = 0 := (mul_eq_zero.mp e).resolve_right (mul_ne_zero hr (mul_ne_zero (mul_ne_zero hn hn) ha))
    have hz0 : z ≠ 0 := by
      intro h0
      have := hz h0
      rw [hv, zero_mul] at this
      exact mul_ne_zero hu ht this
    refine ⟨ha, hz0, ?_⟩
    have : p*b-n*a = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hz0 hr)
    linarith
