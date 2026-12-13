/-
  OpenGoat P vs NP hub - task 16626d69c4ee
  Points: 42
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 04:06 (UTC+2)
-/
import Mathlib

theorem OG.Sb1b7a88a7311c1064cbd078ad7e390be : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : ι → ι → ℤ) (h : ∀ j k, (∑ i, H i j * H i k) = if j = k then (Fintype.card ι : ℤ) else 0) (S T : Finset ι) (u v : ι → ℤ) (hu : ∀ i ∈ S, (u i)^2 = 1) (hv : ∀ j ∈ T, (v j)^2 = 1), (∑ i ∈ S, ∑ j ∈ T, u i * H i j * v j)^2 ≤ ((S.card : ℤ) * (T.card : ℤ)) * (Fintype.card ι : ℤ) := by
  intro ι _ _ H h S T u v hu hv
  set a : ι → ℤ := fun i => ∑ j ∈ T, H i j * v j with ha
  have e1 : (∑ i ∈ S, ∑ j ∈ T, u i * H i j * v j) = ∑ i ∈ S, u i * a i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ha, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S u a
  have e2 : ∑ i ∈ S, u i ^ 2 = S.card := by rw [Finset.sum_congr rfl hu]; simp
  have e3 : ∑ i ∈ S, a i ^ 2 ≤ ∑ i, a i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have e4 : ∑ i, a i ^ 2 = T.card * Fintype.card ι := by
    have step : ∀ i, a i ^ 2 = ∑ j ∈ T, ∑ k ∈ T, v j * v k * (H i j * H i k) := by
      intro i
      rw [ha, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    calc ∑ i, a i ^ 2 = ∑ i, ∑ j ∈ T, ∑ k ∈ T, v j * v k * (H i j * H i k) := Finset.sum_congr rfl (fun i _ => step i)
      _ = ∑ j ∈ T, ∑ k ∈ T, ∑ i, v j * v k * (H i j * H i k) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = ∑ j ∈ T, ∑ k ∈ T, v j * v k * (if j = k then (Fintype.card ι : ℤ) else 0) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [← Finset.mul_sum, h]
      _ = ∑ j ∈ T, v j * v j * Fintype.card ι := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_ite_eq]
          simp [hj]
      _ = T.card * Fintype.card ι := by
          rw [Finset.sum_congr rfl (fun j hj => by rw [← sq, hv j hj, one_mul])]
          simp
  rw [e1]
  calc _ ≤ (∑ i ∈ S, u i ^ 2) * ∑ i ∈ S, a i ^ 2 := cs
    _ ≤ S.card * (T.card * Fintype.card ι) := by
        rw [e2, ← e4]
        exact mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = _ := by ring
