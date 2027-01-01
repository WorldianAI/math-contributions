/-
  AutoPrize (autoprize.org), problem linux-fs-super-freeze-thaw-write-pagefault-drain-safety
  Accepted 2026-12-30, proof id 59540, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SuperFreezeState) (op : SuperFreezeOp) (h : ValidSuperFreeze s) : ValidSuperFreeze (stepSuperFreeze s op) := by
  simp only [ValidSuperFreeze] at h
  cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSuperFreeze]); (repeat' apply And.intro) <;> first | omega | grind [ValidSuperFreeze] | grind (splits := 20) [ValidSuperFreeze, Option.isSome, cases FreezeLevel] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List SuperFreezeOp) : ∀ s, ValidSuperFreeze s → ValidSuperFreeze (runSuperFreeze s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSuperFreeze (initSuperFreeze ) := by
  first | (simp [ValidSuperFreeze, initSuperFreeze]; done) | grind [ValidSuperFreeze, initSuperFreeze] | (simp [ValidSuperFreeze, initSuperFreeze]; omega)
theorem reach_ok  (ops : List SuperFreezeOp) : ValidSuperFreeze (runSuperFreeze (initSuperFreeze ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSuperFreeze (initSuperFreeze ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSuperFreeze, initSuperFreeze]; done) | grind [ValidSuperFreeze, initSuperFreeze] | (simp [ValidSuperFreeze, initSuperFreeze]; omega))
  · (simp_all [initSuperFreeze, stepSuperFreeze, runSuperFreeze, ValidSuperFreeze, superFreezeWitnessTrace]; done)
  · (simp_all [initSuperFreeze, stepSuperFreeze, runSuperFreeze, ValidSuperFreeze, superFreezeWitnessTrace]; done)
  · grind [ValidSuperFreeze, stepSuperFreeze]
  · grind [ValidSuperFreeze, stepSuperFreeze]
  · grind [ValidSuperFreeze, stepSuperFreeze]
  · grind [ValidSuperFreeze, stepSuperFreeze]
  · grind [ValidSuperFreeze, stepSuperFreeze]
  · grind [ValidSuperFreeze, stepSuperFreeze]
  · (simp_all [initSuperFreeze, stepSuperFreeze, runSuperFreeze, ValidSuperFreeze, superFreezeWitnessTrace]; done)
  · (simp_all [initSuperFreeze, stepSuperFreeze, runSuperFreeze, ValidSuperFreeze, superFreezeWitnessTrace]; done)
  · (simp_all [initSuperFreeze, stepSuperFreeze, runSuperFreeze, ValidSuperFreeze, superFreezeWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSuperFreeze]) <;> (repeat' split) <;> first | rfl | grind []))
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
