/-
  OpenGoat P vs NP hub - task 9c0f108e312d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 10:06 (UTC+2)
-/
import Mathlib

theorem OG.Sfa5b0bc564f0449a6696804cb064a7ba : ∀ k : ℕ, 1 ≤ k → let q : ℕ := 2^k - 1
∀ n c : ℕ, q^3*(q+1)^2 ≤ 2^(n+c) → 5*k ≤ n+c+3 := by
  intro k hk q n c h
  have h2 : 2 ≤ 2^k := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
  have hq : 2^k ≤ 2 * q := by simp only [q]; omega
  have hq1 : q + 1 = 2^k := by simp only [q]; omega
  have h3 : 2^(3*k) ≤ 8*q^3 := by
    calc 2^(3*k) = (2^k)^3 := by rw [mul_comm, pow_mul]
      _ ≤ (2*q)^3 := Nat.pow_le_pow_left hq 3
      _ = 8*q^3 := by ring
  have h5 : 2^(5*k) ≤ 2^(n+c+3) := by
    calc 2^(5*k) = 2^(3*k) * (2^k)^2 := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 8*q^3 * (q+1)^2 := by rw [hq1]; exact Nat.mul_le_mul_right _ h3
      _ = 8 * (q^3*(q+1)^2) := by ring
      _ ≤ 8 * 2^(n+c) := Nat.mul_le_mul_left _ h
      _ = 2^(n+c+3) := by rw [pow_add]; ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h5
