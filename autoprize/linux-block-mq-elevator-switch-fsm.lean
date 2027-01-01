/-
  AutoPrize (autoprize.org), problem linux-block-mq-elevator-switch-fsm
  Accepted 2026-12-30, proof id 59527, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ElevSwitchState) (op : ElevSwitchOp) (h : ValidElevSwitch s) : ValidElevSwitch (stepElevSwitch s op) := by
  simp only [ValidElevSwitch] at h
  cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidElevSwitch]); (repeat' apply And.intro) <;> first | omega | grind [ValidElevSwitch, validElevOpt] | grind (splits := 20) [ValidElevSwitch, Option.isSome, validElevOpt] | (simp_all; done) | (simp_all [Option.isSome]; grind [validElevOpt])))
theorem run_ok (ops : List ElevSwitchOp) : ∀ s, ValidElevSwitch s → ValidElevSwitch (runElevSwitch s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (me mi : Nat) : ValidElevSwitch (initElevSwitch me mi) := by
  first | (simp [ValidElevSwitch, initElevSwitch, validElevOpt]; done) | grind [ValidElevSwitch, initElevSwitch, validElevOpt] | (simp [ValidElevSwitch, initElevSwitch, validElevOpt]; omega)
theorem reach_ok (me mi : Nat) (ops : List ElevSwitchOp) : ValidElevSwitch (runElevSwitch (initElevSwitch me mi) ops) := run_ok ops _ (init_ok me mi)
grind_pattern reach_ok => runElevSwitch (initElevSwitch me mi) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidElevSwitch, initElevSwitch, validElevOpt]; done) | grind [ValidElevSwitch, initElevSwitch, validElevOpt] | (simp [ValidElevSwitch, initElevSwitch, validElevOpt]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validElevOpt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepElevSwitch]) <;> (repeat' split) <;> first | rfl | grind [validElevOpt]))
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
  · grind [ValidElevSwitch, stepElevSwitch, validElevOpt]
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
  · decide +kernel
