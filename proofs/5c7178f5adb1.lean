/-
  OpenGoat P vs NP hub - task 5c7178f5adb1
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 20:40 (UTC+2)
-/
import Mathlib

theorem OG.Sa0fcb0bd4ad65916265f5e9e2be40491 : ∀ {V I : Type} [DecidableEq V] (a b : I → V) (w : I → ℝ) (s : Finset I → V → Bool) (E : Finset I), let R := fun F : Finset I => F.filter (fun i => s F (a i) = false ∧ s F (b i) = false); let F := fun j : ℕ => R^[j] E; let U := fun H : Finset I => H.image a ∪ H.image b; let P := fun j : ℕ => (F j).filter (fun i => 0 < w i); let A := fun j : ℕ => U (P j); let u := fun j : ℕ => (U (F j)).card; let r := fun j : ℕ => (A j).card; let m := E.card; let n := u 0; let p := r 0; ∀ T : ℕ, (∀ j < T, ∃ v ∈ A j, s (F j) v = true) → T ≤ p ∧ ∀ j ≤ T, r j + j ≤ p ∧ u j + j ≤ n ∧ (F j).card ≤ m := by
  intro V I _ a b w s E R F U P A u r m n p T hT
  have key1 : ∀ j, F (j+1) = R (F j) := fun j => Function.iterate_succ_apply' R j E
  have key2 : ∀ j, F (j+1) ⊆ F j := by
    intro j; rw [key1]; exact Finset.filter_subset _ _
  have hR : ∀ j, ∀ i ∈ F (j+1), s (F j) (a i) = false ∧ s (F j) (b i) = false := by
    intro j i hi; rw [key1] at hi; simp only [R, Finset.mem_filter] at hi; exact hi.2
  have gen : ∀ (X Y : Finset I) (t : V → Bool) (v : V), X ⊆ Y → (∀ i ∈ X, t (a i) = false ∧ t (b i) = false) → v ∈ U Y → t v = true → (U X).card + 1 ≤ (U Y).card := by
    intro X Y t v hXY hX hv ht
    have hsub : U X ⊆ (U Y).erase v := by
      intro x hx
      rw [Finset.mem_erase]
      simp only [U, Finset.mem_union, Finset.mem_image] at hx ⊢
      rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · refine ⟨fun h => ?_, Or.inl ⟨i, hXY hi, rfl⟩⟩
        have h0 := (hX i hi).1; rw [h] at h0; rw [h0] at ht; exact Bool.false_ne_true ht
      · refine ⟨fun h => ?_, Or.inr ⟨i, hXY hi, rfl⟩⟩
        have h0 := (hX i hi).2; rw [h] at h0; rw [h0] at ht; exact Bool.false_ne_true ht
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv] at hc
    have hpos : 0 < (U Y).card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hUmono : ∀ X Y : Finset I, X ⊆ Y → U X ⊆ U Y := fun X Y h =>
    Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)
  have main : ∀ j, j ≤ T → r j + j ≤ p ∧ u j + j ≤ n ∧ (F j).card ≤ m := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨le_refl _, le_refl _, ?_⟩
      show (R^[0] E).card ≤ E.card
      simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      obtain ⟨v, hvA, hvs⟩ := hT k (by omega)
      have hPm : P (k+1) ⊆ P k := by
        intro i hi; simp only [P, Finset.mem_filter] at hi ⊢; exact ⟨key2 k hi.1, hi.2⟩
      have hvU : v ∈ U (F k) := hUmono (P k) (F k) (Finset.filter_subset _ _) hvA
      have gu : u (k+1) + 1 ≤ u k := gen (F (k+1)) (F k) (s (F k)) v (key2 k) (hR k) hvU hvs
      have gr : r (k+1) + 1 ≤ r k := gen (P (k+1)) (P k) (s (F k)) v hPm
        (fun i hi => hR k i (Finset.filter_subset _ _ hi)) hvA hvs
      have gc := Finset.card_le_card (key2 k)
      refine ⟨by omega, by omega, by omega⟩
  refine ⟨?_, main⟩
  have := (main T le_rfl).1
  omega
