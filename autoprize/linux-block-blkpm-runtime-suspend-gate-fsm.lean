/-
  AutoPrize (autoprize.org), problem linux-block-blkpm-runtime-suspend-gate-fsm
  Accepted 2026-12-30, proof id 59514, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : BlkPmState) (op : BlkPmOp) (h : ValidBlkPm s) : ValidBlkPm (stepBlkPm s op) := by
  simp only [ValidBlkPm] at h
  cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBlkPm]); (repeat' apply And.intro) <;> first | omega | grind [ValidBlkPm] | grind (splits := 20) [ValidBlkPm, Option.isSome, cases RpmStatus] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List BlkPmOp) : ∀ s, ValidBlkPm s → ValidBlkPm (runBlkPm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBlkPm (initBlkPm ) := by
  first | (simp [ValidBlkPm, initBlkPm]; done) | grind [ValidBlkPm, initBlkPm] | (simp [ValidBlkPm, initBlkPm]; omega)
theorem reach_ok  (ops : List BlkPmOp) : ValidBlkPm (runBlkPm (initBlkPm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBlkPm (initBlkPm ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBlkPm, initBlkPm]; done) | grind [ValidBlkPm, initBlkPm] | (simp [ValidBlkPm, initBlkPm]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, ValidBlkPm, blkPmWitnessTrace]; done)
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
