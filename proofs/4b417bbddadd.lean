/-
  OpenGoat P vs NP hub - task 4b417bbddadd
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:18 (UTC+2)
-/
import Mathlib

theorem OG.Sac7953dfe23792c408e84e516a89cb4d : ∀ (V : Finset ℕ) (E : ℕ → ℕ → Bool), let D := fun i : ℕ => V.filter (fun j => i ≠ j ∧ E i j = false ∧ E j i = false); let P := fun i : ℕ => insert (i,true) ((D i).image (fun j => (j,false))); let A := fun i : ℕ => insert (i,false) (P i); ∀ i : ℕ, (P i).card = (D i).card + 1 := by
  intro V E D P A i
  simp only [P]
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro a b h; simpa using h
  · simp
