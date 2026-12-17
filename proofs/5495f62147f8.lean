/-
  OpenGoat P vs NP hub - task 5495f62147f8
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 07:08 (UTC+2)
-/
import Mathlib

theorem OG.Sec249a16f91d00161b927b2d88c73b06 : ∀ (R : Finset (Fin 3 × Fin 3 → ℚ)) (c : Fin 3 × Fin 3 → ℚ), c ∈ Submodule.span ℚ (R : Set (Fin 3 × Fin 3 → ℚ)) → ∃ S ⊆ R, S.card ≤ 9 ∧ c ∈ Submodule.span ℚ (S : Set (Fin 3 × Fin 3 → ℚ)) := by
  intro R c hc
  obtain ⟨b, hbR, hspan, hli⟩ := exists_linearIndependent ℚ (R : Set (Fin 3 × Fin 3 → ℚ))
  have hfin : b.Finite := Set.Finite.subset R.finite_toSet hbR
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact hbR (hfin.mem_toFinset.mp hx)
  · haveI := hfin.fintype
    have h1 := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h1
    simp only [Fintype.card_prod, Fintype.card_fin] at h1
    rw [Set.Finite.card_toFinset]
    exact h1
  · rw [Set.Finite.coe_toFinset, hspan]; exact hc
