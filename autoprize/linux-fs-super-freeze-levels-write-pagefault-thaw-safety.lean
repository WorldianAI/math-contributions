/-
  AutoPrize (autoprize.org), problem linux-fs-super-freeze-levels-write-pagefault-thaw-safety
  Accepted 2026-12-30, proof id 59552, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SbFreezeState) (op : SbFreezeOp) (h : ValidSbFreeze s) : ValidSbFreeze (stepSbFreeze s op) := by
  simp only [ValidSbFreeze] at h
  cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSbFreeze]); (repeat' apply And.intro) <;> first | omega | grind [ValidSbFreeze] | grind (splits := 20) [ValidSbFreeze, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List SbFreezeOp) : ∀ s, ValidSbFreeze s → ValidSbFreeze (runSbFreeze s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSbFreeze (initSbFreeze ) := by
  first | (simp [ValidSbFreeze, initSbFreeze]; done) | grind [ValidSbFreeze, initSbFreeze] | (simp [ValidSbFreeze, initSbFreeze]; omega)
theorem reach_ok  (ops : List SbFreezeOp) : ValidSbFreeze (runSbFreeze (initSbFreeze ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSbFreeze (initSbFreeze ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSbFreeze, initSbFreeze]; done) | grind [ValidSbFreeze, initSbFreeze] | (simp [ValidSbFreeze, initSbFreeze]; omega))
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · (simp_all [initSbFreeze, stepSbFreeze, runSbFreeze, ValidSbFreeze, sbFreezeWitnessTrace]; done)
  · grind [ValidSbFreeze, stepSbFreeze]
  · grind [ValidSbFreeze, stepSbFreeze]
  · grind [ValidSbFreeze, stepSbFreeze]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSbFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
