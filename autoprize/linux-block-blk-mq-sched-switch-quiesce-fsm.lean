/-
  AutoPrize (autoprize.org), problem linux-block-blk-mq-sched-switch-quiesce-fsm
  Accepted 2026-12-30, proof id 59503, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : MqSchedState) (op : MqSchedOp) (h : ValidMqSched s) : ValidMqSched (stepMqSched s op) := by
  simp only [ValidMqSched] at h
  cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMqSched]); (repeat' apply And.intro) <;> first | omega | grind [ValidMqSched, validSchedOpt] | grind (splits := 20) [ValidMqSched, Option.isSome, validSchedOpt] | (simp_all; done) | (simp_all [Option.isSome]; grind [validSchedOpt])))
theorem run_ok (ops : List MqSchedOp) : ∀ s, ValidMqSched s → ValidMqSched (runMqSched s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (md : Nat) : ValidMqSched (initMqSched md) := by
  first | (simp [ValidMqSched, initMqSched, validSchedOpt]; done) | grind [ValidMqSched, initMqSched, validSchedOpt] | (simp [ValidMqSched, initMqSched, validSchedOpt]; omega)
theorem reach_ok (md : Nat) (ops : List MqSchedOp) : ValidMqSched (runMqSched (initMqSched md) ops) := run_ok ops _ (init_ok md)
grind_pattern reach_ok => runMqSched (initMqSched md) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMqSched, initMqSched, validSchedOpt]; done) | grind [ValidMqSched, initMqSched, validSchedOpt] | (simp [ValidMqSched, initMqSched, validSchedOpt]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validSchedOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMqSched]) <;> (repeat' split) <;> first | rfl | grind [validSchedOpt]))
  · grind [ValidMqSched, stepMqSched, validSchedOpt]
  · grind [ValidMqSched, stepMqSched, validSchedOpt]
  · grind [ValidMqSched, stepMqSched, validSchedOpt]
  · grind [ValidMqSched, stepMqSched, validSchedOpt]
  · grind [ValidMqSched, stepMqSched, validSchedOpt]
  · grind [ValidMqSched, stepMqSched, validSchedOpt]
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
  · decide +kernel
