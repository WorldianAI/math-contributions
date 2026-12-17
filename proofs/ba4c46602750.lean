/-
  OpenGoat P vs NP hub - task ba4c46602750
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 19:06 (UTC+2)
-/
import Mathlib

theorem OG.Sf0a63c816e55b1aa7a9fdc4849f3e6f2 : ∀ (R S : Fin 5 → Finset (Fin 5)) (I : Finset (Fin 5)), (∀ i ∈ I, ∀ j ∈ I, R i = R j) → (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k → ∃ x ∈ R i, ∃ y ∈ S i, ¬(x ∈ R j ∧ y ∈ S j) ∧ ¬(x ∈ R k ∧ y ∈ S k)) → (∀ x, ∃ y, ∀ i, x ∈ R i → y ∉ S i) → (∀ i ∈ I, (R i).card + (S i).card = 6) → (∀ i ∈ I, (R i).card = 2) → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ S i ⊆ S j) → I.card ≤ 1 := by
  intro R S I hR _ hy hcs hr hns
  by_contra hc
  push_neg at hc
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hc
  have hRi : (R i).Nonempty := by rw [← Finset.card_pos, hr i hi]; norm_num
  obtain ⟨x, hx⟩ := hRi
  have hxj : x ∈ R j := by rw [← hR i hi j hj]; exact hx
  obtain ⟨y, hyS⟩ := hy x
  have hSi : (S i).card = 4 := by have := hcs i hi; rw [hr i hi] at this; omega
  have hSj : (S j).card = 4 := by have := hcs j hj; rw [hr j hj] at this; omega
  have eq : ∀ T : Finset (Fin 5), y ∉ T → T.card = 4 → T = Finset.univ.erase y := by
    intro T hyT hT
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      exact Finset.mem_erase.2 ⟨fun h => hyT (h ▸ hz), Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), hT]; simp
  have e1 := eq (S i) (hyS i hx) hSi
  have e2 := eq (S j) (hyS j hxj) hSj
  exact hns i hi j hj hij (by rw [e1, e2])
