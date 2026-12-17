/-
  OpenGoat P vs NP hub - task 19c064b4feb0
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 16:17 (UTC+2)
-/
import Mathlib

theorem OG.Sa8f244f3ba4359d9a75394e7e7af01ed : ∀ (x : ℚ) (L : ℕ), x = 309/500 → x + x^2 ≤ 1 + x^L ∧ x + x^2 ≠ 1 + x^L := by
  intro x L hx
  subst hx
  have hp : (0:ℚ) < (309/500)^L := by positivity
  have hv : (309/500:ℚ) + (309/500)^2 < 1 := by norm_num
  constructor
  · linarith
  · intro h; linarith
