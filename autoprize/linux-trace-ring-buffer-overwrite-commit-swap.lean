/-
  AutoPrize (autoprize.org), problem linux-trace-ring-buffer-overwrite-commit-swap
  Accepted 2026-12-30, proof id 59480, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumList_append (l m : List Nat) : sumList (l ++ m) = sumList l + sumList m := by
  induction l <;> grind [sumList]
theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidRb, sumList, sumList_append] | grind (splits := 20) [ValidRb, Option.isSome, sumList, sumList_append]))
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, sumList, sumList_append]; done) | grind [ValidRb, initRb, sumList, sumList_append] | (simp [ValidRb, initRb, sumList, sumList_append]; omega))
  · grind [ValidRb, stepRb, sumList, sumList_append]
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (simp_all [sumList, initRb, stepRb, runRb, ValidRb, rbWitnessTrace, sumList_append]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
