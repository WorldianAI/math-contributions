/-
  OpenGoat P vs NP hub - task c638085d1ae2
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 15:57 (UTC+2)
-/
import Mathlib

theorem OG.S20068e95847401fd6b62821d514063a5 : ∀ (I : Type) (S : Finset I) (q s : I → ℤ) (a b c d : ℤ), Function.Injective q → (∀ i ∈ S, let t := q i; let u := s i; (u=1 ∨ u= -1) ∧ (t+1-u*a)*((t+1)^2-u*d)=(-t^2-u*b)*(-(t+1)^2-u*c)) → S.card ≤ 8 := by
  intro I S q s a b c d hq hS
  classical
  have part : ∀ u : ℤ, (S.filter fun i => s i = u).card ≤ 4 := by
    intro u
    let p : Polynomial ℤ := (Polynomial.X^2 + Polynomial.C (u*b)) * ((Polynomial.X+1)^2 + Polynomial.C (u*c)) - (Polynomial.X + 1 - Polynomial.C (u*a)) * ((Polynomial.X+1)^2 - Polynomial.C (u*d))
    have hdeg : p.natDegree ≤ 4 := by simp only [p]; compute_degree
    have hmon : p.Monic := by simp only [p]; monicity!
    have hp0 : p ≠ 0 := hmon.ne_zero
    have hsub : (S.filter fun i => s i = u).image q ⊆ p.roots.toFinset := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hiS, hsu⟩ := Finset.mem_filter.mp hi
      have h := (hS i hiS).2
      rw [hsu] at h
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      linear_combination -h
    calc (S.filter fun i => s i = u).card = ((S.filter fun i => s i = u).image q).card :=
          (Finset.card_image_of_injective _ hq).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ 4 := hdeg
  have hsplit : S.card ≤ (S.filter fun i => s i = 1).card + (S.filter fun i => s i = -1).card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro i hi
      rcases (hS i hi).1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      omega
  have := part 1; have := part (-1)
  omega
