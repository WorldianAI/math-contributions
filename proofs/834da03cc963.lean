/-
  OpenGoat P vs NP hub - task 834da03cc963
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:11 (UTC+2)
-/
import Mathlib

theorem OG.S8eba59b6ffa5ef2de266a736481b0ecb : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (r y z : ι → ℝ) (h : ℝ), (∀ i, r i = 1 ∨ y i = 0) → (∀ i, r i = 1 ∨ z i = 0) → let M := Matrix.diagonal r - A; (∑ i, (y i) * (∑ j, (M) i j * (y j))) * (∑ i, (z i)^2) ≤ ((∑ i, (z i) * (∑ j, (M) i j * (z j))) + h * (∑ i, (z i)^2)) * (∑ i, (y i)^2) → (∑ i, (z i) * (∑ j, (A) i j * (z j))) * (∑ i, (y i)^2) ≤ ((∑ i, (y i) * (∑ j, (A) i j * (y j))) + h * (∑ i, (y i)^2)) * (∑ i, (z i)^2) := by
  intro ι _ _ A r y z h hy hz M hM
  have key : ∀ x : ι → ℝ, (∀ i, r i = 1 ∨ x i = 0) →
      ∑ i, x i * (∑ j, M i j * x j) = ∑ i, (x i)^2 - ∑ i, x i * (∑ j, A i j * x j) := by
    intro x hx
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [M, Matrix.sub_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases hx i with h1 | h1 <;> rw [h1] <;> ring
  rw [key y hy, key z hz] at hM
  nlinarith [hM]
