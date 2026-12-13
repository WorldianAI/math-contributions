/-
  OpenGoat P vs NP hub - task aa1af116f465
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 13:26 (UTC+2)
-/
import Mathlib

theorem OG.S7292de8fe51c6472b546829c41c85055 : ∀ (m : ℕ), let I := Fin 3 × Fin m; ∀ (o : I ≃ Fin (3*m)) (a : I → ℚ) (h : I → I → ℚ) (u : Finset I → I → ℚ), (∀ S i, u S i = if i ∈ S then a i + ∑ j ∈ Finset.univ.filter (fun j => o j < o i), u S j * h j i else 0) → ∀ i j : I, o i < o j → u {i,j} j = a j + a i * h i j := by
  intro m I o a h u hu i j hij
  have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have hi : u {i,j} i = a i := by
    rw [hu]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, if_true]
    have : ∑ k ∈ Finset.univ.filter (fun k => o k < o i), u {i,j} k * h k i = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hki : k ≠ i := by rintro rfl; exact lt_irrefl _ hk
      have hkj : k ≠ j := by rintro rfl; exact lt_asymm hk hij
      rw [hu]; simp [hki, hkj]
    rw [this, add_zero]
  rw [hu]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true, if_true]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hi]
  · intro k hk hki
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkj : k ≠ j := by rintro rfl; exact lt_irrefl _ hk
    rw [hu]; simp [hki, hkj]
  · intro hi'; simp [hij] at hi'
