/-
  OpenGoat P vs NP hub - task 3cda3bc335e3
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:54 (UTC+2)
-/
import Mathlib

theorem OG.Sb9279d4f9ce8d455fb228311711cfec8 : (∃ A B C : Finset ℕ, A.card = 13 ∧ B.card = 13 ∧ C.card = 13 ∧ (A ∩ B ∩ C).card = 3 ∧ (A ∪ B ∪ C).card = 18) ∧ (∃ A B C : Finset ℕ, A.card = 13 ∧ B.card = 13 ∧ C.card = 13 ∧ (A ∩ B ∩ C).card = 2 ∧ (A ∪ B ∪ C).card = 19) := by
  refine ⟨⟨Finset.range 13, Finset.range 8 ∪ Finset.Ico 13 18, Finset.range 3 ∪ Finset.Ico 8 18, ?_⟩, ⟨Finset.range 13, Finset.range 8 ∪ Finset.Ico 13 18, Finset.range 2 ∪ Finset.Ico 8 19, ?_⟩⟩ <;> decide
