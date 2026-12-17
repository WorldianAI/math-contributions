/-
  OpenGoat P vs NP hub - task 8b378a4c5acd
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 04:58 (UTC+2)
-/
import Mathlib

theorem OG.S54995bb71e76eaab97ab3aeaf2e211dc : ∀ k t n : ℕ, 16*k ≤ n → n < 16*(k+t+1) → ∃ j ≤ t, 16*(k+j) ≤ n ∧ n < 16*(k+j+1) := by
  intro k t n h1 h2
  exact ⟨n/16 - k, by omega, by omega, by omega⟩
