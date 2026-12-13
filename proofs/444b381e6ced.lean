/-
  OpenGoat P vs NP hub - task 444b381e6ced
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 23:36 (UTC+2)
-/
import Mathlib

theorem OG.Sec95c6b63ec567710c6c5beef2f7c852 : ∀ n w r : ℕ, n < 2^w → r ≤ 18*w^5 → r*n^2 < 2^(7*w+5) := by
  intro n w r hn hr
  have hw0 : w < 2^w := Nat.lt_two_pow_self
  have hw : w^5 ≤ 2^(5*w) := by
    calc w^5 ≤ (2^w)^5 := Nat.pow_le_pow_left hw0.le 5
      _ = 2^(5*w) := by rw [← pow_mul, mul_comm]
  have hn2 : n^2 < 2^(2*w) := by
    calc n^2 < (2^w)^2 := Nat.pow_lt_pow_left hn (by norm_num)
      _ = 2^(2*w) := by rw [← pow_mul, mul_comm]
  rcases Nat.eq_zero_or_pos r with h0 | hr0
  · rw [h0, zero_mul]; positivity
  calc r*n^2 < r*2^(2*w) := (Nat.mul_lt_mul_left hr0).mpr hn2
    _ ≤ 18*w^5*2^(2*w) := Nat.mul_le_mul_right _ hr
    _ ≤ 32*2^(5*w)*2^(2*w) := by gcongr; norm_num
    _ = 2^(7*w+5) := by
      rw [show (32:ℕ) = 2^5 by norm_num, ← pow_add, ← pow_add]; congr 1; ring
