/-
  OpenGoat P vs NP hub - task 041031473de8
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 21:05 (UTC+2)
-/
import Mathlib

theorem OG.Sa376212215c39bdad3a933e304e2e619 : ∀ n k t u d b : ℕ, 0 < b → 8*b ≤ k → 4*b*(k+2) ≤ n → k*t ≤ n → k*u ≤ n+k → b*d+n ≤ 2*b*n → d+2*u+2*(t+k+1) ≤ 2*n := by
  intro n k t u d b hb h1 h2 h3 h4 h5
  have hk : 0 < k := by omega
  have e1 := Nat.mul_le_mul_left (2*b) h3
  have e2 := Nat.mul_le_mul_left (2*b) h4
  have e3 := Nat.mul_le_mul_left k h5
  have e4 := Nat.mul_le_mul_right n h1
  have e5 := Nat.mul_le_mul_left k h2
  have key : b*k*(d+2*u+2*(t+k+1)) ≤ b*k*(2*n) := by nlinarith
  exact Nat.le_of_mul_le_mul_left key (by positivity)
