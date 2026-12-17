/-
  OpenGoat P vs NP hub - task 939014c24297
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 19:46 (UTC+2)
-/
import Mathlib

theorem OG.Seaa6956a84765890a7fb43e7ddedf92f : ∀ m i : ℕ, 2 ≤ m → m ≥ 1 + i → ∀ p : ℕ, 2*m ≥ 1 + p → (if p % 2 = 0 then p/2 else (p/2+1)%m) = i → 2*i-1 ≤ p := by
  intro m i hm hi p hp h
  split_ifs at h with he
  · omega
  · by_cases hlt : p/2 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have heq : p/2 + 1 = m := by omega
      rw [heq, Nat.mod_self] at h
      omega
