/-
  AutoPrize (autoprize.org), problem linux-arch-s390-uv-secure-page-donate-fsm
  Accepted 2026-12-30, proof id 59525, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : S390UvState) (op : S390UvOp) (h : ValidS390Uv s) : ValidS390Uv (stepS390Uv s op) := by
  simp only [ValidS390Uv] at h
  cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidS390Uv]); (repeat' apply And.intro) <;> first | omega | grind [ValidS390Uv] | grind (splits := 20) [ValidS390Uv, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List S390UvOp) : ∀ s, ValidS390Uv s → ValidS390Uv (runS390Uv s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidS390Uv (initS390Uv n) := by
  first | (simp [ValidS390Uv, initS390Uv]; done) | grind [ValidS390Uv, initS390Uv] | (simp [ValidS390Uv, initS390Uv]; omega)
theorem reach_ok (n : Nat) (ops : List S390UvOp) : ValidS390Uv (runS390Uv (initS390Uv n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runS390Uv (initS390Uv n) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidS390Uv, initS390Uv]; done) | grind [ValidS390Uv, initS390Uv] | (simp [ValidS390Uv, initS390Uv]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepS390Uv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · grind [ValidS390Uv, stepS390Uv]
  · grind [ValidS390Uv, stepS390Uv]
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · (simp_all [initS390Uv, stepS390Uv, runS390Uv, ValidS390Uv, s390UvWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
