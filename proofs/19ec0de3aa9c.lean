/-
  OpenGoat P vs NP hub - task 19ec0de3aa9c
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:20 (UTC+2)
-/
import Mathlib

theorem OG.Sf4cd1d73a0e11751ccaac27635c46dd8 : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ), (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) → 0 < A.permanent := by
  intro n A h0 hr hc
  classical
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => A i j ≠ 0)
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    set B := S.biUnion t with hB
    have row : ∀ i ∈ S, ∑ j ∈ B, A i j = 1 := by
      intro i hi
      rw [← hr i]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      by_contra hne
      exact hj (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩)
    have e1 : (S.card : ℚ) = ∑ i ∈ S, ∑ j ∈ B, A i j := by
      rw [Finset.sum_congr rfl row]; simp
    have e2 : ∑ i ∈ S, ∑ j ∈ B, A i j ≤ (B.card : ℚ) := by
      calc ∑ i ∈ S, ∑ j ∈ B, A i j = ∑ j ∈ B, ∑ i ∈ S, A i j := Finset.sum_comm
        _ ≤ ∑ j ∈ B, ∑ i, A i j := Finset.sum_le_sum (fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i j))
        _ = B.card := by rw [Finset.sum_congr rfl (fun j _ => hc j)]; simp
    exact_mod_cast e1 ▸ e2
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  rw [Matrix.permanent]
  apply Finset.sum_pos' (fun τ _ => Finset.prod_nonneg (fun i _ => h0 _ _))
  refine ⟨σ.symm, Finset.mem_univ _, Finset.prod_pos (fun j _ => ?_)⟩
  have hj : f (σ.symm j) = j := σ.apply_symm_apply j
  have := hf (σ.symm j)
  rw [hj] at this
  exact lt_of_le_of_ne (h0 _ _) (Ne.symm (Finset.mem_filter.1 this).2)
