/-
  OpenGoat P vs NP hub - task b3e015d709b3
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 12:40 (UTC+2)
-/
import Mathlib

theorem OG.Sf79298013ccd3dd89b464803c99ea32c : ∀ (M : Fin 21 → Fin 18 → ℤ) (S T : Finset (Fin 18)), let peel := fun (S : Finset (Fin 18)) (j : Fin 18) ↦ ∃ i, M i j = 1 ∧ ∀ k ∈ S, k ≠ j → M i k = 0; let iso := fun (S : Finset (Fin 18)) (k : Fin 18) ↦ ∃ w : Fin 21 → ℤ, ∀ j ∈ S, 2 ∣ ((∑ i, w i * M i j) - (if j = k then 1 else 0)); ∀ j ∈ S, peel S j → (∀ k, k ∈ T ↔ k ∈ S ∧ k ≠ j) → ∀ k ∈ T, iso T k → iso S k := by
  intro M S T peel iso j hj hpeel hT k hk hiso
  obtain ⟨i0, hi0, hz⟩ := hpeel
  obtain ⟨w, hw⟩ := hiso
  have hkj : k ≠ j := ((hT k).1 hk).2
  refine ⟨fun i => w i - if i = i0 then (∑ i', w i' * M i' j) else 0, ?_⟩
  intro j' hj'
  have hsum : (∑ i, (w i - if i = i0 then (∑ i', w i' * M i' j) else 0) * M i j') = (∑ i, w i * M i j') - (∑ i', w i' * M i' j) * M i0 j' := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsum]
  by_cases hjj : j' = j
  · rw [hjj, hi0, if_neg (Ne.symm hkj)]
    simp
  · have hj'T : j' ∈ T := (hT j').2 ⟨hj', hjj⟩
    rw [hz j' hj' hjj, mul_zero, sub_zero]
    exact hw j' hj'T
