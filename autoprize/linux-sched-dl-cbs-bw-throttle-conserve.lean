/-
  AutoPrize (autoprize.org), problem linux-sched-dl-cbs-bw-throttle-conserve
  Accepted 2026-12-30, proof id 59571, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumList_append (l m : List Nat) : sumList (l ++ m) = sumList l + sumList m := by
  induction l <;> first | grind [sumList] | grind (splits := 20) [sumList, Option.isSome]
theorem sumList_app_add  (l m : List Nat) : sumList  (l ++ m) = sumList  l + sumList  m := by
  induction l <;> first | grind [sumList] | grind (splits := 20) [sumList, Option.isSome]
theorem step_ok (s : DlState) (op : DlOp) (h : ValidDl s) : ValidDl (stepDl s op) := by
  simp only [ValidDl] at h
  cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDl]); (repeat' apply And.intro) <;> first | omega | grind [ValidDl, sumList, sumList_append, sumList_app_add] | grind (splits := 20) [ValidDl, Option.isSome, sumList, sumList_append, sumList_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [sumList, sumList_append, sumList_app_add])))
theorem run_ok (ops : List DlOp) : ∀ s, ValidDl s → ValidDl (runDl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDl (initDl ) := by
  first | (simp [ValidDl, initDl, sumList, sumList_append, sumList_app_add]; done) | grind [ValidDl, initDl, sumList, sumList_append, sumList_app_add] | (simp [ValidDl, initDl, sumList, sumList_append, sumList_app_add]; omega)
theorem reach_ok  (ops : List DlOp) : ValidDl (runDl (initDl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDl (initDl ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDl, initDl, sumList, sumList_append, sumList_app_add]; done) | grind [ValidDl, initDl, sumList, sumList_append, sumList_app_add] | (simp [ValidDl, initDl, sumList, sumList_append, sumList_app_add]; omega))
  · grind [ValidDl, stepDl, sumList, sumList_append, sumList_app_add]
  · grind [ValidDl, stepDl, sumList, sumList_append, sumList_app_add]
  · grind [ValidDl, stepDl, sumList, sumList_append, sumList_app_add]
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (simp_all [sumList, initDl, stepDl, runDl, ValidDl, dlWitnessTrace, sumList_append, sumList_app_add]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumList, sumList_append, sumList_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDl]) <;> (repeat' split) <;> first | rfl | grind [sumList, sumList_append, sumList_app_add]))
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
