/-
  OpenGoat P vs NP hub - task b505b60343d0
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 13:29 (UTC+2)
-/
import Mathlib

theorem OG.S5a406969a40e2fb4988549d2f0e00a55 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n), (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → adj u v = true → let adj2 : Fin n ⊕ Fin 2 → Fin n ⊕ Fin 2 → Bool := fun x y => match x, y with | Sum.inl i, Sum.inl j => if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else adj i j | Sum.inl i, Sum.inr r => if (i = u ∧ r = 0) ∨ (i = v ∧ r = 1) then true else false | Sum.inr r, Sum.inl i => if (i = u ∧ r = 0) ∨ (i = v ∧ r = 1) then true else false | Sum.inr r1, Sum.inr r2 => if r1 ≠ r2 then true else false; (∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, ∀ j ∈ I, adj i j = false) ↔ (∃ I2 : Finset (Fin n ⊕ Fin 2), I2.card = k + 1 ∧ ∀ x ∈ I2, ∀ y ∈ I2, adj2 x y = false) := by
  intro n k adj u v hirr hsym huv adj2
  constructor
  · rintro ⟨I, hIc, hI⟩
    by_cases huI : u ∈ I
    · have hvI : v ∉ I := fun hv => absurd (hI u huI v hv) (by rw [huv]; decide)
      refine ⟨insert (Sum.inr 1) (I.image Sum.inl), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Sum.inl_injective, hIc]
      · intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
        · rfl
        · show (if (j = u ∧ (1 : Fin 2) = 0) ∨ (j = v ∧ (1 : Fin 2) = 1) then true else false) = false
          rw [if_neg]
          rintro (⟨_, h⟩ | ⟨rfl, _⟩)
          · exact absurd h (by decide)
          · exact hvI hj
        · show (if (i = u ∧ (1 : Fin 2) = 0) ∨ (i = v ∧ (1 : Fin 2) = 1) then true else false) = false
          rw [if_neg]
          rintro (⟨_, h⟩ | ⟨rfl, _⟩)
          · exact absurd h (by decide)
          · exact hvI hi
        · show (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else adj i j) = false
          split_ifs
          · rfl
          · exact hI i hi j hj
    · refine ⟨insert (Sum.inr 0) (I.image Sum.inl), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Sum.inl_injective, hIc]
      · intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
        · rfl
        · show (if (j = u ∧ (0 : Fin 2) = 0) ∨ (j = v ∧ (0 : Fin 2) = 1) then true else false) = false
          rw [if_neg]
          rintro (⟨rfl, _⟩ | ⟨_, h⟩)
          · exact huI hj
          · exact absurd h (by decide)
        · show (if (i = u ∧ (0 : Fin 2) = 0) ∨ (i = v ∧ (0 : Fin 2) = 1) then true else false) = false
          rw [if_neg]
          rintro (⟨rfl, _⟩ | ⟨_, h⟩)
          · exact huI hi
          · exact absurd h (by decide)
        · show (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else adj i j) = false
          split_ifs
          · rfl
          · exact hI i hi j hj
  · rintro ⟨I2, hc2, hI2⟩
    set J := I2.toLeft with hJdef
    set R := I2.toRight with hRdef
    have hsum : J.card + R.card = k + 1 := by rw [Finset.card_toLeft_add_card_toRight, hc2]
    have hR : R.card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      by_contra hab
      have h' : (if a ≠ b then true else false) = false := hI2 (Sum.inr a) (Finset.mem_toRight.1 ha) (Sum.inr b) (Finset.mem_toRight.1 hb)
      rw [if_pos hab] at h'
      exact absurd h' (by decide)
    have hJ : ∀ i ∈ J, ∀ j ∈ J, ¬((i = u ∧ j = v) ∨ (i = v ∧ j = u)) → adj i j = false := by
      intro i hi j hj hn
      have h' : (if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else adj i j) = false := hI2 (Sum.inl i) (Finset.mem_toLeft.1 hi) (Sum.inl j) (Finset.mem_toLeft.1 hj)
      rwa [if_neg hn] at h'
    obtain ⟨w, hw, hwk⟩ : ∃ w, (w = u ∨ w = v) ∧ k ≤ (J.erase w).card := by
      by_cases h0 : (0 : Fin 2) ∈ R
      · refine ⟨u, Or.inl rfl, ?_⟩
        have huJ : u ∉ J := by
          intro hu
          have h' : (if (u = u ∧ (0 : Fin 2) = 0) ∨ (u = v ∧ (0 : Fin 2) = 1) then true else false) = false := hI2 (Sum.inl u) (Finset.mem_toLeft.1 hu) (Sum.inr 0) (Finset.mem_toRight.1 h0)
          rw [if_pos (Or.inl ⟨rfl, rfl⟩)] at h'
          exact absurd h' (by decide)
        rw [Finset.erase_eq_of_notMem huJ]
        omega
      · by_cases h1 : (1 : Fin 2) ∈ R
        · refine ⟨v, Or.inr rfl, ?_⟩
          have hvJ : v ∉ J := by
            intro hv
            have h' : (if (v = u ∧ (1 : Fin 2) = 0) ∨ (v = v ∧ (1 : Fin 2) = 1) then true else false) = false := hI2 (Sum.inl v) (Finset.mem_toLeft.1 hv) (Sum.inr 1) (Finset.mem_toRight.1 h1)
            rw [if_pos (Or.inr ⟨rfl, rfl⟩)] at h'
            exact absurd h' (by decide)
          rw [Finset.erase_eq_of_notMem hvJ]
          omega
        · have hR0 : R = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro r hr
            fin_cases r
            · exact h0 hr
            · exact h1 hr
          refine ⟨u, Or.inl rfl, ?_⟩
          have := Finset.pred_card_le_card_erase (s := J) (a := u)
          rw [hR0, Finset.card_empty] at hsum
          omega
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hwk
    refine ⟨S, hSc, ?_⟩
    intro i hi j hj
    have hi' := Finset.mem_erase.1 (hS hi)
    have hj' := Finset.mem_erase.1 (hS hj)
    apply hJ i hi'.2 j hj'.2
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hw with rfl | rfl <;> first | exact hi'.1 rfl | exact hj'.1 rfl
