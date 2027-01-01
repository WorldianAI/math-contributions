/-
  OpenGoat P vs NP hub - task 94064762289f
  Points: 48
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 08:45 (UTC+2)
-/
import Mathlib

theorem OG.Sfa59020b7c8dd301d5a19c4482d0d7ee : ∀ (n : ℕ) (s : Fin n → Fin n → ℕ), (∀ a b, 1 ≤ s a b → (∀ c, c ≠ b → s a c + 1 ≤ s a b) ∨ (∀ d, d ≠ a → s d b + 1 ≤ s a b)) → ∀ (M : Finset (Fin n × Fin n)) (R C : Finset (Fin n)), (∀ a b, (a,b) ∈ M → 1 ≤ s a b ∧ a ∈ R ∧ b ∈ C) → 1 ≤ M.card → M.card + 1 ≤ R.card + C.card := by
  intro n s hs M R C hM hc
  classical
  obtain ⟨p, hpM, hpmax⟩ := M.exists_max_image (fun p => s p.1 p.2) (Finset.card_pos.1 (by omega))
  let rs : Fin n × Fin n → Prop := fun q => ∀ c, c ≠ q.2 → s q.1 c + 1 ≤ s q.1 q.2
  have cs : ∀ q ∈ M, ¬ rs q → ∀ d, d ≠ q.1 → s d q.2 + 1 ≤ s q.1 q.2 := by
    intro q hq hn
    rcases hs q.1 q.2 (hM q.1 q.2 hq).1 with h | h
    · exact absurd h hn
    · exact h
  let tag : Fin n × Fin n → Fin n ⊕ Fin n := fun q => if rs q then Sum.inl q.1 else Sum.inr q.2
  let slot : Fin n ⊕ Fin n := if rs p then Sum.inr p.2 else Sum.inl p.1
  have hslot : slot ∈ R.disjSum C := by
    have := hM p.1 p.2 hpM
    simp only [slot]; split_ifs <;> simp [this.2.1, this.2.2]
  have hcard : ((R.disjSum C).erase slot).card + 1 = R.card + C.card := by
    rw [Finset.card_erase_add_one hslot, Finset.card_disjSum]
  have key : M.card ≤ ((R.disjSum C).erase slot).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro q hq
      have hq' := hM q.1 q.2 hq
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun heq => ?_, ?_⟩
      · have hpq := hpmax q hq
        simp only [tag, slot] at heq
        by_cases hp : rs p <;> by_cases hqr : rs q <;> simp only [hp, hqr, if_true, if_false, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at heq
        · by_cases h1 : q.1 = p.1
          · exact hqr (by have : q = p := Prod.ext h1 heq; rw [this]; exact hp)
          · have := cs q hq hqr p.1 (Ne.symm h1); rw [heq] at this hpq; omega
        · by_cases h2 : q.2 = p.2
          · exact hp (by have : q = p := Prod.ext heq h2; rw [← this]; exact hqr)
          · have := hqr p.2 (Ne.symm h2); rw [heq] at this hpq; omega
      · simp only [tag]; split_ifs <;> simp [hq'.2.1, hq'.2.2]
    · intro q hq q' hq' heq
      simp only [Finset.mem_coe] at hq hq'
      simp only [tag] at heq
      by_cases h1 : rs q <;> by_cases h2 : rs q' <;> simp only [h1, h2, if_true, if_false, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at heq
      · by_contra hne
        have hb : q.2 ≠ q'.2 := fun hb => hne (Prod.ext heq hb)
        have a1 := h1 q'.2 (Ne.symm hb)
        have a2 := h2 q.2 hb
        rw [heq] at a1; omega
      · by_contra hne
        have ha : q.1 ≠ q'.1 := fun ha => hne (Prod.ext ha heq)
        have a1 := cs q hq h1 q'.1 (Ne.symm ha)
        have a2 := cs q' hq' h2 q.1 ha
        rw [heq] at a1; omega
  omega
