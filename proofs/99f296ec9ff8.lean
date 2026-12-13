/-
  OpenGoat P vs NP hub - task 99f296ec9ff8
  Points: 36
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 03:08 (UTC+2)
-/
import Mathlib

theorem OG.Sf3f2ef79fc163ce4fa79c6aea1819fbd : ∀ (M : Matrix (Fin 9) (Fin 9) ℚ), (∀ i j : Fin 9, M i j ≠ 0 ↔ i = j ∨ i = 8) → M.rank = 9 := by
  intro M hM
  have hlt : M.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    by_contra hne
    rcases (hM i j).mp hne with h | h
    · exact absurd h (ne_of_lt hij')
    · have := j.isLt; have : (8 : ℕ) < j.val := by rw [h] at hij'; exact hij'
      omega
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular M hlt]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hM i i).mpr (Or.inl rfl))
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
  rw [Matrix.rank_of_isUnit M hu]
  simp
