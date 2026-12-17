/-
  OpenGoat P vs NP hub - task 9e9ea157e1c6
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 05:43 (UTC+2)
-/
import Mathlib

theorem OG.Sdcfed6eed437d7577979b7e27212599e : ∀ (R : Finset (Fin 18)) (C : Finset (Fin 7)) (v : Fin 18 → Fin 7 → Fin 6), R.card = 6 → C.card = 7 → (∀ i ∈ R, ∀ j ∈ R, i ≠ j → (C.filter fun c => v i c = v j c).card ≤ 1) → (∑ i ∈ R, (R.filter fun j => i ≠ j ∧ (C.filter fun c => v i c = v j c).card = 0).card) = 10 → (∑ c ∈ C, ∑ i ∈ R, (R.filter fun j => i ≠ j ∧ v i c = v j c).card) = 20 := by
  intro R C v hR hC h1 h0
  have swap : (∑ c ∈ C, ∑ i ∈ R, (R.filter fun j => i ≠ j ∧ v i c = v j c).card) = ∑ i ∈ R, ∑ j ∈ R.filter (fun j => i ≠ j), (C.filter fun c => v i c = v j c).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  rw [swap]
  have per : ∀ i ∈ R, (∑ j ∈ R.filter (fun j => i ≠ j), (C.filter fun c => v i c = v j c).card) + (R.filter fun j => i ≠ j ∧ (C.filter fun c => v i c = v j c).card = 0).card = 5 := by
    intro i hi
    have hcard : (R.filter (fun j => i ≠ j)).card = 5 := by
      have : R.filter (fun j => i ≠ j) = R.erase i := by ext j; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [this, Finset.card_erase_of_mem hi, hR]
    rw [show (R.filter fun j => i ≠ j ∧ (C.filter fun c => v i c = v j c).card = 0) = (R.filter (fun j => i ≠ j)).filter (fun j => (C.filter fun c => v i c = v j c).card = 0) by
      rw [Finset.filter_filter]]
    rw [Finset.card_filter, ← Finset.sum_add_distrib, ← hcard, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_filter.mp hj
    have := h1 i hi j hj'.1 hj'.2
    split_ifs <;> omega
  have tot := Finset.sum_congr rfl per
  rw [Finset.sum_add_distrib, h0, Finset.sum_const, hR] at tot
  simp only [smul_eq_mul] at tot
  omega
