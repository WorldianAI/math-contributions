/-
  OpenGoat P vs NP hub - task 341db635f078
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:09 (UTC+2)
-/
import Mathlib

theorem OG.Sfe7442f41426b2d20511aa8e45d17832 : ∀ k : ℕ, 1 ≤ k → let q : ℕ := 2^k - 1
2^(3*k) ≤ 8*q^3 := by
  intro k hk q
  have h2 : 2 ≤ 2^k := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
  have hq : 2^k ≤ 2 * q := by simp only [q]; omega
  calc 2^(3*k) = (2^k)^3 := by rw [mul_comm, pow_mul]
    _ ≤ (2*q)^3 := Nat.pow_le_pow_left hq 3
    _ = 8*q^3 := by ring
