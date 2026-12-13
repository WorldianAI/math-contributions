/-
  OpenGoat P vs NP hub - task 38de93e002ae
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:57 (UTC+2)
-/
import Mathlib

theorem OG.Sb43c702ec47df47b630318cdebfa845d : ∀ a b c d : ℤ, c*a = -1 → c*b = 1 → d*a = 0 → (a = 1 ∧ b = -1 ∧ c = -1 ∧ d = 0) ∨ (a = -1 ∧ b = 1 ∧ c = 1 ∧ d = 0) := by
  intro a b c d h1 h2 h3
  have ha : a ≠ 0 := by rintro rfl; simp at h1
  have hd : d = 0 := (mul_eq_zero.mp h3).resolve_right ha
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one h1 with hc | hc
  · subst hc
    right
    exact ⟨by linarith, by linarith, rfl, hd⟩
  · subst hc
    left
    exact ⟨by linarith, by linarith, rfl, hd⟩
