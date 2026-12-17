/-
  OpenGoat P vs NP hub - task 0290525cedb5
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 03:55 (UTC+2)
-/
import Mathlib

theorem OG.S9c9749dfeaf20d4d9fa11f6b706f94ac : ∀ r p : ℕ → ℕ, ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, r i + p i ≤ n i := by
  intro r p
  refine ⟨fun i => ∑ j ∈ Finset.range (i+1), (r j + p j + 1), ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    show ∑ j ∈ Finset.range (i+1), (r j + p j + 1) < ∑ j ∈ Finset.range (i+1+1), (r j + p j + 1)
    rw [Finset.sum_range_succ _ (i+1)]
    omega
  · intro i
    show r i + p i ≤ ∑ j ∈ Finset.range (i+1), (r j + p j + 1)
    rw [Finset.sum_range_succ]
    omega
