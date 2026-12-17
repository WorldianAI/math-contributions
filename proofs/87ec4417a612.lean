/-
  OpenGoat P vs NP hub - task 87ec4417a612
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:17 (UTC+2)
-/
import Mathlib

theorem OG.S4f454f5487779eb72883ffa7102cc149 : ∀ a b : ℚ, let c : ℚ := 181/100; 0 ≤ b → b ≤ 1/2 → c+b^2 ≤ 1+a → c*b < a := by
  intro a b
  dsimp only
  intro hb0 hb1 h
  nlinarith [mul_pos (show (0:ℚ) < 1 - b by linarith) (show (0:ℚ) < 81/100 - b by linarith)]
