/-
  OpenGoat P vs NP hub - task ba9620366a60
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:21 (UTC+2)
-/
import Mathlib

theorem OG.S71e0450add90cdc7278ed6584226add2 : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℕ), 1 ≤ k → (∀ i j, A i j ≤ 1) → (∀ i, ∑ j, A i j = k) → (∀ j, ∑ i, A i j = k) → 1 ≤ A.permanent := by
  intro n k A hk _ hr hc
  classical
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => A i j ≠ 0)
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    set B := S.biUnion t with hB
    have row : ∀ i ∈ S, ∑ j ∈ B, A i j = k := by
      intro i hi
      rw [← hr i]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      by_contra hne
      exact hj (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩)
    have e1 : S.card * k = ∑ i ∈ S, ∑ j ∈ B, A i j := by
      rw [Finset.sum_congr rfl row]; simp
    have e2 : ∑ i ∈ S, ∑ j ∈ B, A i j ≤ B.card * k := by
      calc ∑ i ∈ S, ∑ j ∈ B, A i j = ∑ j ∈ B, ∑ i ∈ S, A i j := Finset.sum_comm
        _ ≤ ∑ j ∈ B, ∑ i, A i j := Finset.sum_le_sum (fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => Nat.zero_le _))
        _ = B.card * k := by rw [Finset.sum_congr rfl (fun j _ => hc j)]; simp
    exact Nat.le_of_mul_le_mul_right (e1 ▸ e2) hk
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  rw [Matrix.permanent]
  have : 0 < ∏ j, A (σ.symm j) j := by
    apply Finset.prod_pos (fun j _ => ?_)
    have hj : f (σ.symm j) = j := σ.apply_symm_apply j
    have := hf (σ.symm j)
    rw [hj] at this
    exact Nat.pos_of_ne_zero (Finset.mem_filter.1 this).2
  exact this.trans_le (Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin n) => ∏ j, A (τ j) j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ.symm))
