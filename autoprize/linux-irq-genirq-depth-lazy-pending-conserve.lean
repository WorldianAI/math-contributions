/-
  AutoPrize (autoprize.org), problem linux-irq-genirq-depth-lazy-pending-conserve
  Accepted 2026-12-30, proof id 59563, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : GenirqState) (op : GenirqOp) (h : ValidGenirq s) : ValidGenirq (stepGenirq s op) := by
  simp only [ValidGenirq] at h
  cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidGenirq]); (repeat' apply And.intro) <;> first | omega | grind [ValidGenirq] | grind (splits := 20) [ValidGenirq, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List GenirqOp) : ∀ s, ValidGenirq s → ValidGenirq (runGenirq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidGenirq (initGenirq ) := by
  first | (simp [ValidGenirq, initGenirq]; done) | grind [ValidGenirq, initGenirq] | (simp [ValidGenirq, initGenirq]; omega)
theorem reach_ok  (ops : List GenirqOp) : ValidGenirq (runGenirq (initGenirq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runGenirq (initGenirq ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGenirq, initGenirq]; done) | grind [ValidGenirq, initGenirq] | (simp [ValidGenirq, initGenirq]; omega))
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · (simp_all [initGenirq, stepGenirq, runGenirq, ValidGenirq, genirqWitnessTrace]; done)
  · grind [ValidGenirq, stepGenirq]
  · grind [ValidGenirq, stepGenirq]
  · grind [ValidGenirq, stepGenirq]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGenirq]) <;> (repeat' split) <;> first | rfl | grind []))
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
