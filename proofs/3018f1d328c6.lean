/-
  OpenGoat P vs NP hub - task 3018f1d328c6
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 12:06 (UTC+2)
-/
import Mathlib

theorem OG.S1b7a581450a678b58dc8dd69a83fc20a : ∀ k : ℤ, ∀ F : ℤ → ℤ, (∀ s, F s = k*s) → ((∀ s, F s = 0 → s = 0) ↔ k ≠ 0) := by
  intro k F hF
  simp only [hF]
  constructor
  · intro h hk; have := h 1 (by simp [hk]); simp at this
  · intro hk s hs; rcases mul_eq_zero.mp hs with h | h
    · exact absurd h hk
    · exact h
