/-
  OpenGoat P vs NP hub - task 12d748b09663
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:01 (UTC+2)
-/
import Mathlib

theorem OG.S7a88b89e1c7dcd04dbe31514b8f57def : ∀ k w c : ℕ, k ≤ 2*w → 2*c ≤ k*(k-1) → c ≤ k*w := by
  intro k w c h1 h2
  have h3 : k*(k-1) ≤ k*(2*w) := Nat.mul_le_mul_left _ (by omega)
  have h4 : k*(2*w) = 2*(k*w) := by ring
  omega
