/-
  OpenGoat P vs NP hub - task 9abc77c0f9f1
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:43 (UTC+2)
-/
import Mathlib

theorem OG.S5698a72ba039b1a702f55ae9b279840f : ∀ a0 a1 a2 a3 a4 a5 : ℚ, let f : ℚ → ℚ := fun x => a0 + a1 * x^1 + a2 * x^2 + a3 * x^3 + a4 * x^4 + a5 * x^5; (5 : ℚ) * f (-5) + (-15 : ℚ) * f (-3) + (10 : ℚ) * f (-1) + (10 : ℚ) * f (1) + (-15 : ℚ) * f (3) + (5 : ℚ) * f (5) = 3840 * a4 := by
  intros
  ring
