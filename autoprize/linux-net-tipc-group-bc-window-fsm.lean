/-
  AutoPrize (autoprize.org), problem linux-net-tipc-group-bc-window-fsm
  Accepted 2026-12-30, proof id 59566, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : TipcGroupState) (op : TipcGroupOp) (h : ValidTipcGroup s) : ValidTipcGroup (stepTipcGroup s op) := by
  simp only [ValidTipcGroup] at h
  cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTipcGroup]); (repeat' apply And.intro) <;> first | omega | grind [ValidTipcGroup] | grind (splits := 20) [ValidTipcGroup, Option.isSome, cases TipcMemberPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List TipcGroupOp) : ∀ s, ValidTipcGroup s → ValidTipcGroup (runTipcGroup s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (w : Nat) : ValidTipcGroup (initTipcGroup w) := by
  first | (simp [ValidTipcGroup, initTipcGroup]; done) | grind [ValidTipcGroup, initTipcGroup] | (simp [ValidTipcGroup, initTipcGroup]; omega)
theorem reach_ok (w : Nat) (ops : List TipcGroupOp) : ValidTipcGroup (runTipcGroup (initTipcGroup w) ops) := run_ok ops _ (init_ok w)
grind_pattern reach_ok => runTipcGroup (initTipcGroup w) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTipcGroup, initTipcGroup]; done) | grind [ValidTipcGroup, initTipcGroup] | (simp [ValidTipcGroup, initTipcGroup]; omega))
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · grind [ValidTipcGroup, stepTipcGroup]
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · grind [ValidTipcGroup, stepTipcGroup]
  · grind [ValidTipcGroup, stepTipcGroup]
  · grind [ValidTipcGroup, stepTipcGroup]
  · grind [ValidTipcGroup, stepTipcGroup]
  · grind [ValidTipcGroup, stepTipcGroup]
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (simp_all [initTipcGroup, stepTipcGroup, runTipcGroup, ValidTipcGroup, tipcWitnessOps]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTipcGroup]
       | cons op t ih =>
         simp only [runTipcGroup] at *
         have h1 := ih (stepTipcGroup s op)
         cases op <;> simp only [stepTipcGroup] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTipcGroup])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTipcGroup]
       | cons op t ih =>
         simp only [runTipcGroup] at *
         have h1 := ih (stepTipcGroup s op)
         cases op <;> simp only [stepTipcGroup] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTipcGroup])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runTipcGroup]
       | cons op t ih =>
         simp only [runTipcGroup] at *
         have h1 := ih (stepTipcGroup s op)
         cases op <;> simp only [stepTipcGroup] at * <;> (repeat' split at *) <;> first | omega | grind [ValidTipcGroup])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTipcGroup]) <;> (repeat' split) <;> first | rfl | grind []))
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
