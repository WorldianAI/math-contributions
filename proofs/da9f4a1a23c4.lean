/-
  OpenGoat P vs NP hub - task da9f4a1a23c4
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 20:01 (UTC+2)
-/
import Mathlib

theorem OG.Sd8f0311a73c9420edbb222fecd27a7b4 : ∀ (a b c d e : ℚ), let f := fun x : ℚ => a + b*x + c*x^2 + d*x^3 + e*x^4; (56 : ℚ) * f 2 + (-112 : ℚ) * f 3 + (70 : ℚ) * f 4 + (-16 : ℚ) * f 7 + (7 : ℚ) * f 8 = 5 * a := by
  intros
  ring
