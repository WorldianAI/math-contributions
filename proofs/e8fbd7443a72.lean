/-
  OpenGoat P vs NP hub - task e8fbd7443a72
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 19:55 (UTC+2)
-/
import Mathlib

theorem OG.Sf33a3b702f98e63f6f936dc279b227fd : ∀ n k i : ℕ, i ≤ k → k ≤ n → Nat.choose (n-i) (k-i) * n^i ≤ Nat.choose n k * k^i := by
  intro n k i hik hkn
  have lem : ∀ j, Nat.choose k j * n^j ≤ Nat.choose n j * k^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hpos : 0 < j + 1 := Nat.succ_pos j
      apply Nat.le_of_mul_le_mul_right _ hpos
      have e1 : Nat.choose k (j+1) * n^(j+1) * (j+1) = (Nat.choose k j * n^j) * ((k - j) * n) := by
        rw [show Nat.choose k (j+1) * n^(j+1) * (j+1) = (Nat.choose k (j+1) * (j+1)) * n^(j+1) by ring, Nat.choose_succ_right_eq]; ring
      have e2 : Nat.choose n (j+1) * k^(j+1) * (j+1) = (Nat.choose n j * k^j) * ((n - j) * k) := by
        rw [show Nat.choose n (j+1) * k^(j+1) * (j+1) = (Nat.choose n (j+1) * (j+1)) * k^(j+1) by ring, Nat.choose_succ_right_eq]; ring
      rw [e1, e2]
      apply Nat.mul_le_mul ih
      by_cases hjk : j ≤ k
      · rw [Nat.sub_mul, Nat.sub_mul, mul_comm k n]
        have : j * k ≤ j * n := Nat.mul_le_mul_left _ hkn
        omega
      · rw [show k - j = 0 by omega, zero_mul]; exact Nat.zero_le _
  have hcpos : 0 < Nat.choose n i := Nat.choose_pos (hik.trans hkn)
  apply Nat.le_of_mul_le_mul_left _ hcpos
  calc Nat.choose n i * (Nat.choose (n-i) (k-i) * n^i) = (Nat.choose n i * Nat.choose (n-i) (k-i)) * n^i := by ring
    _ = (Nat.choose n k * Nat.choose k i) * n^i := by rw [Nat.choose_mul hik]
    _ = Nat.choose n k * (Nat.choose k i * n^i) := by ring
    _ ≤ Nat.choose n k * (Nat.choose n i * k^i) := Nat.mul_le_mul_left _ (lem i)
    _ = Nat.choose n i * (Nat.choose n k * k^i) := by ring
