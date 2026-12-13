/-
  OpenGoat P vs NP hub - task f6469475b0d2
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:48 (UTC+2)
-/
import Mathlib

theorem OG.Secf30ccc968e002ad08e29216c25065a : ∀ a0 a1 a2 a3 a4 : ℚ, let f : ℚ → ℚ := fun x => a0 + a1 * x^1 + a2 * x^2 + a3 * x^3 + a4 * x^4; (-4 : ℚ) * f (-4) + (64 : ℚ) * f (-2) + (-120 : ℚ) * f (0) + (64 : ℚ) * f (2) + (-4 : ℚ) * f (4) = 384 * a2 := by
  intros
  ring
