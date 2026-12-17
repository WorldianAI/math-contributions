/-
  OpenGoat P vs NP hub - task ff5fef150501
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:59 (UTC+2)
-/
import Mathlib

theorem OG.S284f74f338abee70dd729f65b4bb8e14 : ∀ x y : ℚ, ((y ≤ x ∧ x < 0) ∨ (0 < x ∧ x ≤ y)) → 2 * (4*y*y + 5*y + 2) ≤ 4*x*x + 5*x + 2 → -1 < y ∧ 4*y < -1 := by
  intro x y hxy h
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · by_contra hc
      push_neg at hc
      by_cases hx : x ≤ -5/4
      · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℚ) ≤ -(4*(x+y)+5) by linarith), sq_nonneg (2*x+5/4)]
      · push_neg at hx
        nlinarith [mul_pos (neg_pos.mpr h2) (show (0:ℚ) < 4*x+5 by linarith)]
    · by_contra hc
      push_neg at hc
      nlinarith [mul_pos (neg_pos.mpr h2) (show (0:ℚ) < 4*x+5 by linarith), mul_nonneg (show (0:ℚ) ≤ 4*y+1 by linarith) (show (0:ℚ) ≤ 4*y+1 by linarith)]
  · exfalso
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show (0:ℚ) ≤ 4*(x+y)+5 by linarith), sq_nonneg (2*y+5/4)]
