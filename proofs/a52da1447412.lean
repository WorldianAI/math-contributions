/-
  OpenGoat P vs NP hub - task a52da1447412
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 17:46 (UTC+2)
-/
import Mathlib

theorem OG.S1f9bf2b273b555fd163a1927c62be6d8 : ∀ a0 a1 a2 a3 a4 a5 : ℚ, let f : ℚ → ℚ := fun x => a0 + a1 * x^1 + a2 * x^2 + a3 * x^3 + a4 * x^4 + a5 * x^5; (-274 : ℚ) * f (0) + (600 : ℚ) * f (1) + (-600 : ℚ) * f (2) + (400 : ℚ) * f (3) + (-150 : ℚ) * f (4) + (24 : ℚ) * f (5) = 120 * a1 := by
  intros
  ring
