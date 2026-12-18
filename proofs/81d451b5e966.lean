/-
  OpenGoat P vs NP hub - task 81d451b5e966
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 05:53 (UTC+2)
-/
import Mathlib

theorem OG.Scfcac11d304fda22b53bdfbf8b3d9308 : ∀ k : ℕ, 1 ≤ k → (2 : ZMod 6) ^ k ≠ 0 ∧ (2 : ZMod 6) ^ k ≠ 1 := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have key : ∀ j : ℕ, (2 : ZMod 6) ^ (j + 1) = 2 ∨ (2 : ZMod 6) ^ (j + 1) = 4 := by
    intro j
    induction j with
    | zero => left; rfl
    | succ j ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rw [h] <;> decide
  rcases key j with h | h <;> rw [h] <;> decide
