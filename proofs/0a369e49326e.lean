/-
  OpenGoat P vs NP hub - task 0a369e49326e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:38 (UTC+2)
-/
import Mathlib

theorem OG.Sdb864c710430ac955da053389652435e : ∀ a0 a1 a2 a3 a4 a5 : ℚ, let f : ℚ → ℚ := fun x => a0 + a1 * x^1 + a2 * x^2 + a3 * x^3 + a4 * x^4 + a5 * x^5; (-9 : ℚ) * f (-5) + (125 : ℚ) * f (-3) + (-2250 : ℚ) * f (-1) + (2250 : ℚ) * f (1) + (-125 : ℚ) * f (3) + (9 : ℚ) * f (5) = 3840 * a1 := by
  intros
  ring
