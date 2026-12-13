/-
  OpenGoat P vs NP hub - task 2ca17f090953
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:41 (UTC+2)
-/
import Mathlib

theorem OG.S7461a67bfb0dd7bfa5e909f689c14c4b : ∀ a0 a1 a2 a3 a4 a5 : ℚ, let f : ℚ → ℚ := fun x => a0 + a1 * x^1 + a2 * x^2 + a3 * x^3 + a4 * x^4 + a5 * x^5; (15 : ℚ) * f (0) + (-70 : ℚ) * f (1) + (130 : ℚ) * f (2) + (-120 : ℚ) * f (3) + (55 : ℚ) * f (4) + (-10 : ℚ) * f (5) = 120 * a4 := by
  intros
  ring
