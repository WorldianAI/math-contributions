/-
  OpenGoat P vs NP hub - task 3bb64343c121
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:16 (UTC+2)
-/
import Mathlib

theorem OG.S9b960ba6b51f0bb4ef69af149e66a5e4 : ∀ (V : Finset ℕ) (E : ℕ → ℕ → Bool), let D := fun i : ℕ => V.filter (fun j => i ≠ j ∧ E i j = false ∧ E j i = false); let P := fun i : ℕ => insert (i,true) ((D i).image (fun j => (j,false))); let A := fun i : ℕ => insert (i,false) (P i); ∀ (F : Finset (Finset (ℕ × Bool))), let Q := F.filter (fun S => ∃ i ∈ V, (i,false) ∈ S ∧ S ⊆ A i); ∀ (f : ℕ → Finset (ℕ × Bool)), (∀ i ∈ V, f i ∈ Q ∧ (i,false) ∈ f i ∧ f i ⊆ A i) → ∀ S ∈ V.image f, (V.filter (fun i => f i = S)).Nonempty ∧ ∀ i ∈ V, f i = S → (i,false) ∈ S := by
  intro V E D P A F Q f hf S hS
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
  exact ⟨⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩, fun k hk hfk => hfk ▸ (hf k hk).2.1⟩
