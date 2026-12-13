/-
  OpenGoat P vs NP hub - task f8b4c7afe086
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 19:48 (UTC+2)
-/
import Mathlib

theorem OG.Saa45b731c5e9e1fec73e0dc979b19953 : ∀ (a b c d e : ℚ), let f := fun x : ℚ => a + b*x + c*x^2 + d*x^3 + e*x^4; (5 : ℚ) * f 1 + (-7 : ℚ) * f 3 + (7 : ℚ) * f 5 + (-5 : ℚ) * f 7 + (2 : ℚ) * f 8 = 2 * a := by
  intros
  ring
