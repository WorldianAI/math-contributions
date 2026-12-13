/-
  OpenGoat P vs NP hub - task 4aaad7b1a0dd
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 07:39 (UTC+2)
-/
import Mathlib

theorem OG.Sba18c41e74e1a6a90eed4014e98a9055 : ∀ (A B : Matrix (Fin 3) (Fin 3) ℤ) (u v w : Fin 3 → ℤ), (∀ i j, A i j = (if i = j then 1 else 0) + u i * v j) → (∀ i j, B i j = (if i = j then 1 else 0) + u i * w j) → (∑ i, v i * u i) = -1 → A * B = A := by
  intro A B u v w hA hB hvu
  ext i j
  rw [Matrix.mul_apply, hA i j]
  simp only [hA, hB, add_mul, mul_add, Finset.sum_add_distrib]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have h : ∑ k, u i * v k * (u k * w j) = u i * w j * ∑ k, v k * u k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [h, hvu]
  ring
