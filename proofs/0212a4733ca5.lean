/-
  OpenGoat P vs NP hub - task 0212a4733ca5
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 06:44 (UTC+2)
-/
import Mathlib

theorem OG.S485c335ded787552311a50cf524185de : ∀ (K : Type) [Field K] (m n s : ℕ) (a : Fin s → Fin m → K) (b : Fin s → Fin n → K), (∑ t : Fin s, Matrix.vecMulVec (a t) (b t)).rank ≤ s := by
  intro K _ m n s a b
  have hadd : ∀ A B : Matrix (Fin m) (Fin n) K, (A + B).rank ≤ A.rank + B.rank := by
    intro A B
    unfold Matrix.rank
    have e : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
      ext v i
      simp [Matrix.add_mulVec]
    rw [e]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  calc (∑ t : Fin s, Matrix.vecMulVec (a t) (b t)).rank
      ≤ ∑ t : Fin s, (Matrix.vecMulVec (a t) (b t)).rank :=
        Finset.le_sum_of_subadditive Matrix.rank (by simp) hadd _ _
    _ ≤ ∑ _t : Fin s, 1 := Finset.sum_le_sum (fun t _ => Matrix.rank_vecMulVec_le _ _)
    _ = s := by simp
