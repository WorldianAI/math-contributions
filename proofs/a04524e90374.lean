/-
  OpenGoat P vs NP hub - task a04524e90374
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 12:03 (UTC+2)
-/
import Mathlib

theorem OG.Sbae2e9d9dec0a58f5b1f0eda5616c3a7 : let B : Finset (Fin 25) := {5,13,17,20}
∀ R : Fin 12 → Finset (Fin 25), ∀ C : Fin 12 → Finset (Fin 30), ∀ W : Fin 25 → Finset (Fin 30), let H := fun i : Fin 25 ↦ Finset.univ.filter (fun t ↦ i ∈ R t)
(∀ i ∈ B, ∀ j ∈ W i, ∃ t, i ∈ R t ∧ j ∈ C t) → (∑ i ∈ B, (W i).card) ≤ ∑ t : Fin 12, (B ∩ R t).card * (C t).card := by
  intro B R C W H h
  have hi : ∀ i ∈ B, (W i).card ≤ ∑ t : Fin 12, if i ∈ R t then (C t).card else 0 := by
    intro i hiB
    calc (W i).card ≤ (((Finset.univ : Finset (Fin 12)).filter (fun t => i ∈ R t)).biUnion C).card := by
          apply Finset.card_le_card
          intro j hj
          obtain ⟨t, ht, hj'⟩ := h i hiB j hj
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨t, ht, hj'⟩
      _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin 12)).filter (fun t => i ∈ R t), (C t).card := Finset.card_biUnion_le
      _ = ∑ t : Fin 12, if i ∈ R t then (C t).card else 0 := by rw [Finset.sum_filter]
  calc (∑ i ∈ B, (W i).card) ≤ ∑ i ∈ B, ∑ t : Fin 12, (if i ∈ R t then (C t).card else 0) := Finset.sum_le_sum hi
    _ = ∑ t : Fin 12, ∑ i ∈ B, (if i ∈ R t then (C t).card else 0) := Finset.sum_comm
    _ = ∑ t : Fin 12, (B ∩ R t).card * (C t).card := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, smul_eq_mul]
