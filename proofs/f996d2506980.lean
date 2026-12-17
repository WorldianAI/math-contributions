/-
  OpenGoat P vs NP hub - task f996d2506980
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 07:14 (UTC+2)
-/
import Mathlib

theorem OG.S55ca16fcd571f3dc8593b4546e767aec : ∀ (n : ℕ) (R : Set (Fin 3 × Fin 3 → ℚ)) (cs : Fin n → Fin 3 × Fin 3 → ℚ), (∀ k, ∃ C : Fin 3 × Fin 3 → ℚ, (∀ r ∈ R, ∑ p, C p * r p = 0) ∧ ∑ p, C p * cs k p ≠ 0) → ∃ C : Fin 3 × Fin 3 → ℚ, (∀ r ∈ R, ∑ p, C p * r p = 0) ∧ ∀ k, ∑ p, C p * cs k p ≠ 0 := by
  intro n R cs hk
  classical
  have lin : ∀ (C D x : Fin 3 × Fin 3 → ℚ) (t : ℚ), ∑ p, (C p + t * D p) * x p = (∑ p, C p * x p) + t * ∑ p, D p * x p := by
    intro C D x t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  have key : ∀ s : Finset (Fin n), ∃ C : Fin 3 × Fin 3 → ℚ, (∀ r ∈ R, ∑ p, C p * r p = 0) ∧ ∀ k ∈ s, ∑ p, C p * cs k p ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun r _ => by simp, fun k hk => absurd hk (Finset.notMem_empty k)⟩
    | insert a s has ih =>
      obtain ⟨C, hCR, hCs⟩ := ih
      obtain ⟨D, hDR, hDa⟩ := hk a
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert a s).image (fun k => -(∑ p, C p * cs k p) / (∑ p, D p * cs k p)))
      refine ⟨fun p => C p + t * D p, fun r hr => by rw [lin, hCR r hr, hDR r hr]; ring, fun k hk' => ?_⟩
      rw [lin]
      intro h0
      by_cases hD : ∑ p, D p * cs k p = 0
      · have hks : k ∈ s := by
          rcases Finset.mem_insert.mp hk' with rfl | h
          · exact absurd hD hDa
          · exact h
        rw [hD, mul_zero, add_zero] at h0
        exact hCs k hks h0
      · apply ht
        rw [Finset.mem_image]
        refine ⟨k, hk', ?_⟩
        field_simp
        linarith
  obtain ⟨C, hCR, hC⟩ := key Finset.univ
  exact ⟨C, hCR, fun k => hC k (Finset.mem_univ k)⟩
