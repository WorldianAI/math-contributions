/-
  OpenGoat P vs NP hub - task adfc40cdf00d
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:36 (UTC+2)
-/
import Mathlib

theorem OG.Scaff1c5a3d7514dd4e64ddece2b283cf : ∀ (V : Finset ℕ) (E : ℕ → ℕ → Bool), let D := fun i : ℕ => V.filter (fun j => i ≠ j ∧ E i j = false ∧ E j i = false); let P := fun i : ℕ => insert (i,true) ((D i).image (fun j => (j,false))); let A := fun i : ℕ => insert (i,false) (P i); ∀ (F : Finset (Finset (ℕ × Bool))), let Q := F.filter (fun S => ∃ i ∈ V, (i,false) ∈ S ∧ S ⊆ A i); ∀ (f : ℕ → Finset (ℕ × Bool)), (∀ i ∈ V, f i ∈ Q ∧ (i,false) ∈ f i ∧ f i ⊆ A i) → (V.image f).card ≤ Q.card := by
  intro V E D P A F Q f hf
  apply Finset.card_le_card
  intro S hS
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
  exact (hf i hi).1
