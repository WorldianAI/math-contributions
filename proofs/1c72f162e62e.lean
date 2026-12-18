/-
  OpenGoat P vs NP hub - task 1c72f162e62e
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 18:24 (UTC+2)
-/
import Mathlib

theorem OG.S488131c9a001df798c315ce324f39548 : ∀ (n : ℕ) (p f : Fin n → ℝ) (C t : ℝ), 0 ≤ t → 2 ≤ C → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∑ i, p i * f i ^ 2) = 1 → (∑ i, p i * f i ^ 4) ≤ C → (1 / C) * min 1 t ≤ ∑ i, p i * min (f i ^ 2) t := by
  intro n p f C t ht hC hp _ h2 h4
  have s0 : 0 ≤ min 1 t := le_min zero_le_one ht
  have s1 : min 1 t ≤ 1 := min_le_left _ _
  have st : min 1 t ≤ t := min_le_right _ _
  generalize min 1 t = s at s0 s1 st ⊢
  have Cpos : 0 < C := by linarith
  have pt : ∀ i, p i * ((2*s/C)*f i^2 - s/C^2*f i^4) ≤ p i * min (f i^2) t := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have e4 : f i ^ 4 = (f i ^ 2) ^ 2 := by ring
    rw [e4]
    have g0 : 0 ≤ f i ^ 2 := sq_nonneg _
    generalize f i ^ 2 = g at g0 ⊢
    have key : (2*s/C)*g - s/C^2*g^2 ≤ min g s := by
      rcases le_total g s with hg | hg
      · rw [min_eq_left hg]
        have a : 2*s/C ≤ 1 := by rw [div_le_one Cpos]; linarith
        have b : 0 ≤ s/C^2*g^2 := by positivity
        nlinarith
      · rw [min_eq_right hg]
        have e : s - ((2*s/C)*g - s/C^2*g^2) = s*(1 - g/C)^2 := by field_simp; ring
        nlinarith [mul_nonneg s0 (sq_nonneg (1 - g/C))]
    exact key.trans (min_le_min_left _ st)
  calc (1/C)*s = 2*s/C*1 - s/C^2*C := by field_simp; ring
    _ ≤ 2*s/C*1 - s/C^2*∑ i, p i * f i ^ 4 := by
        have : s/C^2*∑ i, p i * f i ^ 4 ≤ s/C^2*C := mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith
    _ = ∑ i, p i * ((2*s/C)*f i^2 - s/C^2*f i^4) := by
        rw [← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ ∑ i, p i * min (f i ^ 2) t := Finset.sum_le_sum (fun i _ => pt i)
