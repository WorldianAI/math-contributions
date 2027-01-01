/-
  AutoPrize (autoprize.org), problem linux-iouring-sqpoll-idle-wakeup-coherence-fsm
  Accepted 2026-12-30, proof id 59523, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SqpollState) (op : SqpollOp) (h : ValidSqpoll s) : ValidSqpoll (stepSqpoll s op) := by
  simp only [ValidSqpoll] at h
  cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSqpoll]); (repeat' apply And.intro) <;> first | omega | grind [ValidSqpoll] | grind (splits := 20) [ValidSqpoll, Option.isSome, cases SqThreadState] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List SqpollOp) : ∀ s, ValidSqpoll s → ValidSqpoll (runSqpoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (timeout : Nat) : ValidSqpoll (initSqpoll timeout) := by
  first | (simp [ValidSqpoll, initSqpoll]; done) | grind [ValidSqpoll, initSqpoll] | (simp [ValidSqpoll, initSqpoll]; omega)
theorem reach_ok (timeout : Nat) (ops : List SqpollOp) : ValidSqpoll (runSqpoll (initSqpoll timeout) ops) := run_ok ops _ (init_ok timeout)
grind_pattern reach_ok => runSqpoll (initSqpoll timeout) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSqpoll, initSqpoll]; done) | grind [ValidSqpoll, initSqpoll] | (simp [ValidSqpoll, initSqpoll]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqpoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · grind [ValidSqpoll, stepSqpoll]
  · grind [ValidSqpoll, stepSqpoll]
  · grind [ValidSqpoll, stepSqpoll]
  · grind [ValidSqpoll, stepSqpoll]
  · grind [ValidSqpoll, stepSqpoll]
  · (simp_all [initSqpoll, stepSqpoll, runSqpoll, ValidSqpoll, sqpollWitnessTrace]; done)
  · (simp_all [initSqpoll, stepSqpoll, runSqpoll, ValidSqpoll, sqpollWitnessTrace]; done)
  · (simp_all [initSqpoll, stepSqpoll, runSqpoll, ValidSqpoll, sqpollWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
