/-
  OpenGoat P vs NP hub - task 67ee25557cad
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:15 (UTC+2)
-/
import Mathlib

theorem OG.S1c167692948fdc6b7bd20c6090432f1a : ∀ a b s : ℚ, let c : ℚ := 181/100; let z := c*(c-1)-1-1/(4*c); ∀ u : ℚ, 0 < u → -u/2 ≤ b-50/181 → b-50/181 ≤ u/2 → 1+a-c-b^2 ≤ u → 1+b+s-c*a ≤ u → s ≤ z+(c+1)*u+c*u^2/4 := by
  intro a b s
  dsimp only
  intro u hu h1 h2 h3 h4
  nlinarith [mul_nonneg (show (0:ℚ) ≤ u/2 - (b - 50/181) by linarith) (show (0:ℚ) ≤ u/2 + (b - 50/181) by linarith)]
