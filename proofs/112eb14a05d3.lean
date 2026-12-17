/-
  OpenGoat P vs NP hub - task 112eb14a05d3
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-14 09:10 (UTC+2)
-/
import Mathlib

theorem OG.S47ad390254272c2f0cc242591e5175ac : ∀ (n : ℕ) (A : Finset (Fin n)) (v : ℝ) (u : Fin n → ℝ),
  (∀ i ∈ A, 2 * |u i| ≤ |v|) →
  (∀ i ∈ A, |v| ≤ 2 * (if 0 ≤ v then v - u i else u i - v)) ∧
  (A.card : ℝ) * |v| ≤ 2 * |∑ i ∈ A, (v - u i)| := by
  intro n A v u h
  have key : ∀ i ∈ A, |v| ≤ 2 * (if 0 ≤ v then v - u i else u i - v) := by
    intro i hi
    have h1 := h i hi
    have h2 := le_abs_self (u i)
    have h3 := neg_abs_le (u i)
    split_ifs with hv
    · rw [abs_of_nonneg hv] at h1 ⊢; linarith
    · push_neg at hv; rw [abs_of_neg hv] at h1 ⊢; linarith
  refine ⟨key, ?_⟩
  have hc : (A.card:ℝ) * |v| = ∑ i ∈ A, |v| := by rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hv : 0 ≤ v
  · have hs : (A.card:ℝ) * |v| ≤ 2 * ∑ i ∈ A, (v - u i) := by
      rw [hc, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      have := key i hi; rw [if_pos hv] at this; exact this
    have := le_abs_self (∑ i ∈ A, (v - u i)); linarith
  · have hs : (A.card:ℝ) * |v| ≤ 2 * ∑ i ∈ A, (u i - v) := by
      rw [hc, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      have := key i hi; rw [if_neg hv] at this; exact this
    have e : ∑ i ∈ A, (u i - v) = -∑ i ∈ A, (v - u i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
    have := neg_abs_le (∑ i ∈ A, (v - u i)); linarith
