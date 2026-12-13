/-
  OpenGoat P vs NP hub - task 72d3786520a1
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:23 (UTC+2)
-/
import Mathlib

theorem OG.S23ec56ccc66dfbafc0e85a1cfd50133d : ∀ (V : Finset ℕ) (E : ℕ → ℕ → Bool), let D := fun i : ℕ => V.filter (fun j => i ≠ j ∧ E i j = false ∧ E j i = false); let P := fun i : ℕ => insert (i,true) ((D i).image (fun j => (j,false))); let A := fun i : ℕ => insert (i,false) (P i); ∀ (F : Finset (Finset (ℕ × Bool))), let gen := fun S : Finset (ℕ × Bool) => ∃ J ⊆ F, J.biUnion id = S; (∀ i ∈ V, gen (P i) ∧ gen (A i)) → let Q := F.filter (fun S => ∃ i ∈ V, (i,false) ∈ S ∧ S ⊆ A i); ∃ (f : ℕ → Finset (ℕ × Bool)), (∀ i ∈ V, f i ∈ Q ∧ (i,false) ∈ f i ∧ f i ⊆ A i) := by
  intro V E D P A F gen hgen Q
  have key : ∀ i ∈ V, ∃ S, S ∈ Q ∧ (i,false) ∈ S ∧ S ⊆ A i := by
    intro i hi
    obtain ⟨J, hJF, hJ⟩ := (hgen i hi).2
    have hm : (i,false) ∈ J.biUnion id := by rw [hJ]; simp [A]
    obtain ⟨S, hSJ, hS⟩ := Finset.mem_biUnion.mp hm
    have hSA : S ⊆ A i := by rw [← hJ]; exact Finset.subset_biUnion_of_mem id hSJ
    exact ⟨S, Finset.mem_filter.mpr ⟨hJF hSJ, i, hi, hS, hSA⟩, hS, hSA⟩
  classical
  refine ⟨fun i => if h : i ∈ V then Classical.choose (key i h) else ∅, fun i hi => ?_⟩
  simp only [dif_pos hi]
  exact Classical.choose_spec (key i hi)
