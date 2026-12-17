/-
  OpenGoat P vs NP hub - task b4f40cfadf5f
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 06:17 (UTC+2)
-/
import Mathlib

theorem OG.S72151f26b6a793d6ca6b527b335f7a46 : ∀ (R : Fin 14 → Finset (Fin 25 × Fin 30)), (Finset.univ.biUnion R).card = 600 → (∑ i, (R i).card) = 680 → ∀ S : Finset (Fin 14), (∑ i ∈ S, (R i).card) ≤ 80 + ((S.biUnion R) \ ((Finset.univ \ S).biUnion R)).card := by
  intro R hU hs S
  have hsplit : (∑ i ∈ S, (R i).card) + (∑ i ∈ Finset.univ \ S, (R i).card) = ∑ i, (R i).card := by
    rw [← Finset.compl_eq_univ_sdiff]; exact Finset.sum_add_sum_compl S _
  have hV : ((Finset.univ \ S).biUnion R).card ≤ ∑ i ∈ Finset.univ \ S, (R i).card := Finset.card_biUnion_le
  have hUV : S.biUnion R ∪ (Finset.univ \ S).biUnion R = Finset.univ.biUnion R := by
    rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hc := Finset.card_sdiff_add_card (S.biUnion R) ((Finset.univ \ S).biUnion R)
  rw [hUV, hU] at hc
  omega
