/-
  OpenGoat P vs NP hub - task 1470c67f33f6
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 04:34 (UTC+2)
-/
import Mathlib

theorem OG.Sbf963134c36c530949b7bc2bbe7a8ab1 : ∀ (n K A : ℕ) (d : Fin n → ℕ), (∀ i, d i ≤ K) → (∑ i, 2 ^ (K - d i)) ≤ A * 2 ^ K → n ^ n ≤ A ^ n * 2 ^ (∑ i, d i) := by
  intro n K A d hd hsum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set a : Fin n → ℝ := fun i => (2:ℝ) ^ (K - d i) with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => by positivity
  have hw1 : ∑ _i : Fin n, (1:ℝ) / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1:ℝ) / n) a
    (fun _ _ => by positivity) hw1 (fun i _ => ha0 i)
  have hsa : (∑ i, a i) ≤ A * 2 ^ K := by
    have := (Nat.cast_le (α := ℝ)).mpr hsum
    push_cast at this
    simpa [ha] using this
  have hS : ∑ i, (1:ℝ) / n * a i ≤ A * 2 ^ K / n := by
    rw [← Finset.mul_sum]
    calc (1:ℝ) / n * ∑ i, a i ≤ (1:ℝ) / n * (A * 2 ^ K) := by gcongr
      _ = A * 2 ^ K / n := by ring
  have h1 : ∏ i, a i ^ ((1:ℝ) / n) ≤ A * 2 ^ K / n := amgm.trans hS
  have h2 : ∏ i, a i ≤ (A * 2 ^ K / n) ^ n := by
    have hh := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (ha0 i) _)) h1 n
    rw [← Finset.prod_pow] at hh
    have e : ∀ i, (a i ^ ((1:ℝ) / n)) ^ n = a i := fun i => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ha0 i), one_div, inv_mul_cancel₀ (ne_of_gt hnR), Real.rpow_one]
    simpa only [e] using hh
  have hprod : ∏ i, a i = 2 ^ (∑ i, (K - d i)) := by
    simp only [ha]
    rw [Finset.prod_pow_eq_pow_sum]
  have hsumK : ∑ i, (K - d i) + ∑ i, d i = n * K := by
    rw [← Finset.sum_add_distrib]
    simp only [Nat.sub_add_cancel (hd _)]
    simp
  have h3 : (n:ℝ) ^ n * 2 ^ (∑ i, (K - d i)) ≤ (A:ℝ) ^ n * 2 ^ (n * K) := by
    rw [← hprod]
    calc _ ≤ (n:ℝ) ^ n * (A * 2 ^ K / n) ^ n := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (A:ℝ) ^ n * 2 ^ (n * K) := by
        rw [div_pow, mul_pow, ← pow_mul, mul_comm K n]
        field_simp
  have h4 : n ^ n * 2 ^ (∑ i, (K - d i)) ≤ A ^ n * 2 ^ (n * K) := by exact_mod_cast h3
  rw [← hsumK, pow_add] at h4
  have hpos : 0 < 2 ^ (∑ i, (K - d i)) := by positivity
  have h5 : n ^ n * 2 ^ (∑ i, (K - d i)) ≤ A ^ n * 2 ^ (∑ i, d i) * 2 ^ (∑ i, (K - d i)) := by
    calc _ ≤ A ^ n * (2 ^ (∑ i, (K - d i)) * 2 ^ (∑ i, d i)) := h4
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h5 hpos
