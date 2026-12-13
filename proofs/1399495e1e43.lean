/-
  OpenGoat P vs NP hub - task 1399495e1e43
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 17:41 (UTC+2)
-/
import Mathlib

theorem OG.Sd20f23fea095774433bc753289dedf34 : ∀ (score : ℕ → ℤ), (∀ idx, score (idx+2) - score (idx+1) = 0) → ∀ extra, score (extra+1) = score 1 := by
  intro s h e
  induction e with
  | zero => rfl
  | succ e ih => have := h e; rw [show e + 1 + 1 = e + 2 by ring]; linarith
