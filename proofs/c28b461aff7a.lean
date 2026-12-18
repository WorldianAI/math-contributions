/-
  OpenGoat P vs NP hub - task c28b461aff7a
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 01:36 (UTC+2)
-/
import Mathlib

theorem OG.Sb872f20bc6dc52f7643e015576e5cad4 : let Qf : (m n : ℕ) → (Fin m ⊕ Fin n → ZMod 4) → (Fin m ⊕ Fin n → Fin m ⊕ Fin n → ZMod 4) → (Fin m ⊕ Fin n → ZMod 2) → ZMod 4 := fun m n a b x ↦ ∑ j, a j * ((x j).val : ZMod 4) + 2 * ∑ j, ∑ k, b j k * ((x j).val : ZMod 4) * ((x k).val : ZMod 4); let affSig : (m n p : ℕ) → Matrix (Fin p) (Fin m ⊕ Fin n) (ZMod 2) → (Fin p → ZMod 2) → (Fin m ⊕ Fin n → ZMod 4) → (Fin m ⊕ Fin n → Fin m ⊕ Fin n → ZMod 4) → ℂ → Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ := fun m n p A v a b c ↦ Matrix.of fun r s ↦ if A.mulVec (Sum.elim r s) = v then c * Complex.I ^ (Qf m n a b (Sum.elim r s)).val else 0;

(affSig 1 1 0 0 0 0 (fun j k ↦ if j = Sum.inl 0 ∧ k = Sum.inr 0 then 1 else 0) 1).rank = 2 := by
  intro Qf affSig
  set M := affSig 1 1 0 0 0 0 (fun j k ↦ if j = Sum.inl 0 ∧ k = Sum.inr 0 then 1 else 0) 1 with hMdef
  let e : (Fin 1 → ZMod 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (ZMod 2)
  have hr : (M.submatrix e.symm e.symm).rank = M.rank := Matrix.rank_submatrix M e.symm e.symm
  have hI : ∀ k : ZMod 4, k = 2 → Complex.I ^ k.val = -1 := by
    rintro k rfl; rw [show (2 : ZMod 4).val = 2 from rfl]; simp
  have hent : ∀ a b : Fin 2, (M.submatrix e.symm e.symm) a b = if a = 1 ∧ b = 1 then -1 else 1 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hMdef, affSig, Qf, Matrix.submatrix_apply, e, Fintype.sum_sum_type] <;> first | rfl | (apply hI; rfl)
  have hdet : (M.submatrix e.symm e.symm).det ≠ 0 := by
    rw [Matrix.det_fin_two, hent, hent, hent, hent]
    norm_num
  rw [← hr, Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))]
  simp
