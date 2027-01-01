/-
  AutoPrize (autoprize.org), problem linux-block-blkpm-runtime-suspend-fsm
  Accepted 2026-12-30, proof id 59448, first solver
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
  cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBlkPm]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidBlkPm, isSuspendedOrResuming] | grind (splits := 20) [ValidBlkPm, Option.isSome, isSuspendedOrResuming]))
theorem run_ok (ops : List BlkPmOp) : ∀ s, ValidBlkPm s → ValidBlkPm (runBlkPm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBlkPm, initBlkPm, isSuspendedOrResuming]; done) | grind [ValidBlkPm, initBlkPm, isSuspendedOrResuming] | (simp [ValidBlkPm, initBlkPm, isSuspendedOrResuming]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSuspendedOrResuming])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind [isSuspendedOrResuming]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSuspendedOrResuming])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind [isSuspendedOrResuming]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSuspendedOrResuming])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind [isSuspendedOrResuming]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSuspendedOrResuming])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind [isSuspendedOrResuming]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSuspendedOrResuming])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind [isSuspendedOrResuming]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isSuspendedOrResuming])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkPm]) <;> (repeat' split) <;> first | rfl | grind [isSuspendedOrResuming]))
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, isSuspendedOrResuming, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, isSuspendedOrResuming, ValidBlkPm, blkPmWitnessTrace]; done)
  · (simp_all [initBlkPm, stepBlkPm, runBlkPm, isSuspendedOrResuming, ValidBlkPm, blkPmWitnessTrace]; done)
  · grind [ValidBlkPm, stepBlkPm, isSuspendedOrResuming]
  · grind [ValidBlkPm, stepBlkPm, isSuspendedOrResuming]
  · grind [ValidBlkPm, stepBlkPm, isSuspendedOrResuming]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
