/-
  OpenGoat P vs NP hub - task 9ce35d596ff4
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 11:56 (UTC+2)
-/
import Mathlib

theorem OG.Sead08e74aab6bda5377817917295bd89 : ∀ k : ℕ, 2 ≤ k → k % 2 = 0 → let n := 3*k+4; let g := fun j : ℕ ↦ if j = 2*k then 0 else if j = 0 then 3 else if j = 1 then 2 else j+j/2+3; ∀ a : Fin n → Fin 3, (∀ i : Fin n, a i ≠ 0 ↔ (∃ j : ℕ, j ≤ 2*k ∧ i.val = g j)) → (∑ i, if a i = 0 then 0 else (1 : ℕ)) = 2*k+1 := by
  intro k hk2 hke n g a ha
  have hgb : ∀ j, j ≤ 2*k → g j < n := by
    intro j hj
    simp only [g, n]
    split_ifs <;> omega
  have hinj : Set.InjOn g (Finset.range (2*k+1) : Set ℕ) := by
    intro j1 h1 j2 h2 he
    simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
    simp only [g] at he
    split_ifs at he <;> omega
  have himg : ((Finset.univ : Finset (Fin n)).filter (fun i => ¬ a i = 0)).image Fin.val = (Finset.range (2*k+1)).image g := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hij⟩ := (ha i).1 hi
      exact ⟨j, by omega, hij.symm⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨g j, hgb j (by omega)⟩, ?_, rfl⟩
      exact (ha _).2 ⟨j, by omega, rfl⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, mul_one, zero_add]
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_image_of_injOn hinj, Finset.card_range]
