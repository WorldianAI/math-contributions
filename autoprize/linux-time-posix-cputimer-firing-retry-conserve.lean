/-
  AutoPrize (autoprize.org), problem linux-time-posix-cputimer-firing-retry-conserve
  Accepted 2026-12-30, proof id 59465, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : PosixCpuTimerState) (op : PosixCpuTimerOp) (h : ValidPosixCpuTimer s) : ValidPosixCpuTimer (stepPosixCpuTimer s op) := by
  simp only [ValidPosixCpuTimer] at h
  cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPosixCpuTimer]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidPosixCpuTimer] | grind (splits := 20) [ValidPosixCpuTimer, Option.isSome]))
theorem run_ok (ops : List PosixCpuTimerOp) : ∀ s, ValidPosixCpuTimer s → ValidPosixCpuTimer (runPosixCpuTimer s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPosixCpuTimer, initPosixCpuTimer]; done) | grind [ValidPosixCpuTimer, initPosixCpuTimer] | (simp [ValidPosixCpuTimer, initPosixCpuTimer]; omega))
  · (simp_all [initPosixCpuTimer, stepPosixCpuTimer, runPosixCpuTimer, ValidPosixCpuTimer, posixCpuTimerWitnessTrace]; done)
  · (simp_all [initPosixCpuTimer, stepPosixCpuTimer, runPosixCpuTimer, ValidPosixCpuTimer, posixCpuTimerWitnessTrace]; done)
  · (simp_all [initPosixCpuTimer, stepPosixCpuTimer, runPosixCpuTimer, ValidPosixCpuTimer, posixCpuTimerWitnessTrace]; done)
  · (simp_all [initPosixCpuTimer, stepPosixCpuTimer, runPosixCpuTimer, ValidPosixCpuTimer, posixCpuTimerWitnessTrace]; done)
  · (simp_all [initPosixCpuTimer, stepPosixCpuTimer, runPosixCpuTimer, ValidPosixCpuTimer, posixCpuTimerWitnessTrace]; done)
  · (simp_all [initPosixCpuTimer, stepPosixCpuTimer, runPosixCpuTimer, ValidPosixCpuTimer, posixCpuTimerWitnessTrace]; done)
  · (simp_all [initPosixCpuTimer, stepPosixCpuTimer, runPosixCpuTimer, ValidPosixCpuTimer, posixCpuTimerWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPosixCpuTimer]) <;> (repeat' split) <;> first | rfl | grind []))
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
