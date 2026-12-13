/-
  OpenGoat P vs NP hub - task ea51cc507847
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-11 19:54 (UTC+2)
-/
import Mathlib

theorem OG.Sc0f393e392256a1c4a711151cedef32a : ∀ (a b c d e : ℚ), let f := fun x : ℚ => a + b*x + c*x^2 + d*x^3 + e*x^4; (32 : ℚ) * f 1 + (-70 : ℚ) * f 4 + (168 : ℚ) * f 6 + (-160 : ℚ) * f 7 + (45 : ℚ) * f 8 = 15 * a := by
  intros
  ring
