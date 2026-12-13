/-
  OpenGoat P vs NP hub - task bad378fd05c3
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 14:42 (UTC+2)
-/
import Mathlib

theorem OG.S1d0826a7bbfdd1b21ba108604da2f4a8 : ∀ (V : Finset ℕ) (E : ℕ → ℕ → Bool), let D := fun i : ℕ => V.filter (fun j => i ≠ j ∧ E i j = false ∧ E j i = false); let P := fun i : ℕ => insert (i,true) ((D i).image (fun j => (j,false))); let A := fun i : ℕ => insert (i,false) (P i); ∀ (F : Finset (Finset (ℕ × Bool))), let gen := fun S : Finset (ℕ × Bool) => ∃ J ⊆ F, J.biUnion id = S; (∀ i ∈ V, gen (P i) ∧ gen (A i)) → let Q := F.filter (fun S => ∃ i ∈ V, (i,false) ∈ S ∧ S ⊆ A i); ∀ i ∈ V, ∃ S ∈ F \ Q, (i,true) ∈ S ∧ S ⊆ P i := by
  intro V E D P A F gen hgen Q i hi
  obtain ⟨J, hJF, hJ⟩ := (hgen i hi).1
  have hm : (i,true) ∈ J.biUnion id := by rw [hJ]; simp [P]
  obtain ⟨S, hSJ, hS⟩ := Finset.mem_biUnion.mp hm
  have hSP : S ⊆ P i := by rw [← hJ]; exact Finset.subset_biUnion_of_mem id hSJ
  refine ⟨S, Finset.mem_sdiff.mpr ⟨hJF hSJ, ?_⟩, hS, hSP⟩
  intro hQ
  obtain ⟨_, k, hk, hkS, hkA⟩ := Finset.mem_filter.mp hQ
  have h1 : (i,true) ∈ A k := hkA hS
  have hik : i = k := by simpa [A, P, D] using h1
  subst hik
  have h2 := hSP hkS
  simp [P, D] at h2
