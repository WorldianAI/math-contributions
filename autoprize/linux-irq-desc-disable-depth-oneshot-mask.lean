/-
  AutoPrize (autoprize.org), problem linux-irq-desc-disable-depth-oneshot-mask
  Accepted 2026-12-30, proof id 59494, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : IrqState) (op : IrqOp) (h : ValidIrq s) : ValidIrq (stepIrq s op) := by
  simp only [ValidIrq] at h
  cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIrq]); (repeat' apply And.intro) <;> first | omega | grind [ValidIrq, tryUnmaskOrResend] | grind (splits := 20) [ValidIrq, Option.isSome, tryUnmaskOrResend] | (simp_all; done) | (simp_all [Option.isSome]; grind [tryUnmaskOrResend])))
theorem run_ok (ops : List IrqOp) : ∀ s, ValidIrq s → ValidIrq (runIrq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIrq (initIrq ) := by
  first | (simp [ValidIrq, initIrq, tryUnmaskOrResend]; done) | grind [ValidIrq, initIrq, tryUnmaskOrResend] | (simp [ValidIrq, initIrq, tryUnmaskOrResend]; omega)
theorem reach_ok  (ops : List IrqOp) : ValidIrq (runIrq (initIrq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIrq (initIrq ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrq, initIrq, tryUnmaskOrResend]; done) | grind [ValidIrq, initIrq, tryUnmaskOrResend] | (simp [ValidIrq, initIrq, tryUnmaskOrResend]; omega))
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · (simp_all [initIrq, tryUnmaskOrResend, stepIrq, runIrq, ValidIrq, irqWitnessTrace]; done)
  · grind [ValidIrq, stepIrq, tryUnmaskOrResend]
  · grind [ValidIrq, stepIrq, tryUnmaskOrResend]
  · grind [ValidIrq, stepIrq, tryUnmaskOrResend]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [tryUnmaskOrResend])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [tryUnmaskOrResend]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [tryUnmaskOrResend])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [tryUnmaskOrResend]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [tryUnmaskOrResend])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [tryUnmaskOrResend]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [tryUnmaskOrResend])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [tryUnmaskOrResend]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [tryUnmaskOrResend])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [tryUnmaskOrResend]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [tryUnmaskOrResend])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [tryUnmaskOrResend]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [tryUnmaskOrResend])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [tryUnmaskOrResend]))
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
