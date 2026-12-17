/-
  OpenGoat P vs NP hub - task 345324f83544
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 12:51 (UTC+2)
-/
import Mathlib

theorem OG.Sc8beacb74452b77ce4b00349a8d949cd : ∀ (n : ℕ) (L : Fin n → Fin n → Fin n) (S T V : Finset (Fin n)), (∀ r, Function.Bijective (L r)) → (∀ c, Function.Bijective (fun r => L r c)) → S.card = T.card → T.card = V.card → S.card < n → (∀ r ∈ S, ∀ c ∈ T, L r c ∈ V) → 2 * S.card ≤ n := by
  intro n L S T V hr hc hST hTV hlt hmap
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 ∉ S := by
    by_contra h
    push_neg at h
    have : S = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  have key : ∀ c ∈ T, L r0 c ∉ V := by
    intro c hcT hv
    have himg : S.image (fun r => L r c) = V := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.1 hx
        exact hmap r hrS c hcT
      · rw [Finset.card_image_of_injective _ (hc c).1]
        omega
    rw [← himg] at hv
    obtain ⟨r, hrS, hrr⟩ := Finset.mem_image.1 hv
    have : r = r0 := (hc c).1 hrr
    exact hr0 (this ▸ hrS)
  let C' := (Finset.univ : Finset (Fin n)).filter (fun c => L r0 c ∈ V)
  have hC' : C'.card = V.card := by
    have : C'.image (L r0) = V := by
      ext x
      simp only [C', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hcv, rfl⟩
        exact hcv
      · intro hx
        obtain ⟨c, rfl⟩ := (hr r0).2 x
        exact ⟨c, hx, rfl⟩
    rw [← this, Finset.card_image_of_injective _ (hr r0).1]
  have hdisj : Disjoint C' T := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [C', Finset.mem_filter] at hc1
    exact key c hc2 hc1.2
  have hu := Finset.card_union_of_disjoint hdisj
  have hle : (C' ∪ T).card ≤ n := by simpa using Finset.card_le_univ (C' ∪ T)
  omega
