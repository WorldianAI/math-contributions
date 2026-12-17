/-
  OpenGoat P vs NP hub - task 7e83c9a1e298
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:02 (UTC+2)
-/
import Mathlib

theorem OG.S0d5ad5c5a4540a38f749a5173cb537c7 : ∀ n k r : ℕ, k+2 ≤ n → (r+2)+(k+r*(k/2)) ≤ n+r*(n/2) := by
  intro n k r h
  have h2 : k/2 + 1 ≤ n/2 := by omega
  have h3 := Nat.mul_le_mul_left r h2
  rw [mul_add, mul_one] at h3
  omega
