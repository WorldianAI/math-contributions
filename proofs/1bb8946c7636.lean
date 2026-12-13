/-
  OpenGoat P vs NP hub - task 1bb8946c7636
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 11:58 (UTC+2)
-/
import Mathlib

theorem OG.Se1d12a8dd382979410bc98eab2349dfc : ∀ n t a s : ℕ, n ≤ 2*t → t ≤ 2*a → 1 ≤ s → n^3 ≤ 64*a^3*s := by
  intro n t a s h1 h2 h3
  have h4 : n ≤ 4 * a := by omega
  calc n^3 ≤ (4*a)^3 := Nat.pow_le_pow_left h4 3
    _ = 64*a^3*1 := by ring
    _ ≤ 64*a^3*s := Nat.mul_le_mul_left _ h3
