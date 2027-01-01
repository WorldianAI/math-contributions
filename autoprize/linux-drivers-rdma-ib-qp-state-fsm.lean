/-
  AutoPrize (autoprize.org), problem linux-drivers-rdma-ib-qp-state-fsm
  Accepted 2026-12-30, proof id 59531, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : QpCtx) (op : QpOp) (h : ValidQp s) : ValidQp (stepQp s op) := by
  simp only [ValidQp] at h
  cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQp]); (repeat' apply And.intro) <;> first | omega | grind [ValidQp, validQpTransition] | grind (splits := 20) [ValidQp, Option.isSome, validQpTransition, cases QpState] | (simp_all; done) | (simp_all [Option.isSome]; grind [validQpTransition])))
theorem run_ok (ops : List QpOp) : ∀ s, ValidQp s → ValidQp (runQp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxSendWr maxRecvWr : Nat) : ValidQp (initQp maxSendWr maxRecvWr) := by
  first | (simp [ValidQp, initQp, validQpTransition]; done) | grind [ValidQp, initQp, validQpTransition] | (simp [ValidQp, initQp, validQpTransition]; omega)
theorem reach_ok (maxSendWr maxRecvWr : Nat) (ops : List QpOp) : ValidQp (runQp (initQp maxSendWr maxRecvWr) ops) := run_ok ops _ (init_ok maxSendWr maxRecvWr)
grind_pattern reach_ok => runQp (initQp maxSendWr maxRecvWr) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQp, initQp, validQpTransition]; done) | grind [ValidQp, initQp, validQpTransition] | (simp [ValidQp, initQp, validQpTransition]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validQpTransition])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQp]) <;> (repeat' split) <;> first | rfl | grind [validQpTransition]))
  · (simp_all [validQpTransition, initQp, stepQp, runQp, ValidQp, qpWitnessTrace]; done)
  · (simp_all [validQpTransition, initQp, stepQp, runQp, ValidQp, qpWitnessTrace]; done)
  · (simp_all [validQpTransition, initQp, stepQp, runQp, ValidQp, qpWitnessTrace]; done)
  · grind [ValidQp, stepQp, validQpTransition]
  · grind [ValidQp, stepQp, validQpTransition]
  · grind [ValidQp, stepQp, validQpTransition]
  · (simp_all [validQpTransition, initQp, stepQp, runQp, ValidQp, qpWitnessTrace]; done)
  · (simp_all [validQpTransition, initQp, stepQp, runQp, ValidQp, qpWitnessTrace]; done)
  · (simp_all [validQpTransition, initQp, stepQp, runQp, ValidQp, qpWitnessTrace]; done)
  · (simp_all [validQpTransition, initQp, stepQp, runQp, ValidQp, qpWitnessTrace]; done)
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
