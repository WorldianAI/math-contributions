/-
  AutoPrize (autoprize.org), problem linux-workqueue-pwq-maxactive-drain-flush
  Accepted 2026-12-30, proof id 59499, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDup_append (l : List Nat) (a : Nat) (h : NoDup l) (h2 : a ∉ l) : NoDup (l ++ [a]) := by
  induction l <;> first | grind [NoDup] | grind (splits := 20) [NoDup, Option.isSome]
theorem NoDup_app (l : List Nat) (m : List Nat) (h : NoDup (l ++ m)) : NoDup l := by
  induction l <;> first | grind [NoDup] | grind (splits := 20) [NoDup, Option.isSome]
theorem NoDup_cat (l m : List Nat) : NoDup (l ++ m) ↔ NoDup l ∧ NoDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDup] | grind (splits := 20) [NoDup, Option.isSome]
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro) <;> first | omega | grind [ValidWq, NoDup, NoDup_append, NoDup_app, NoDup_cat] | grind (splits := 20) [ValidWq, Option.isSome, NoDup, NoDup_append, NoDup_app, NoDup_cat] | (simp_all; done) | (simp_all [Option.isSome]; grind [NoDup, NoDup_append, NoDup_app, NoDup_cat])))
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWq (initWq ) := by
  first | (simp [ValidWq, initWq, NoDup, NoDup_append, NoDup_app, NoDup_cat]; done) | grind [ValidWq, initWq, NoDup, NoDup_append, NoDup_app, NoDup_cat] | (simp [ValidWq, initWq, NoDup, NoDup_append, NoDup_app, NoDup_cat]; omega)
theorem reach_ok  (ops : List WqOp) : ValidWq (runWq (initWq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWq (initWq ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDup, NoDup_append, NoDup_app, NoDup_cat]; done) | grind [ValidWq, initWq, NoDup, NoDup_append, NoDup_app, NoDup_cat] | (simp [ValidWq, initWq, NoDup, NoDup_append, NoDup_app, NoDup_cat]; omega))
  · (simp_all [NoDup, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDup_append, NoDup_app, NoDup_cat]; done)
  · (simp_all [NoDup, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDup_append, NoDup_app, NoDup_cat]; done)
  · (simp_all [NoDup, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDup_append, NoDup_app, NoDup_cat]; done)
  · (simp_all [NoDup, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDup_append, NoDup_app, NoDup_cat]; done)
  · (simp_all [NoDup, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDup_append, NoDup_app, NoDup_cat]; done)
  · (simp_all [NoDup, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDup_append, NoDup_app, NoDup_cat]; done)
  · (simp_all [NoDup, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, NoDup_append, NoDup_app, NoDup_cat]; done)
  · grind [ValidWq, stepWq, NoDup, NoDup_append, NoDup_app, NoDup_cat]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDup, NoDup_append, NoDup_app, NoDup_cat]))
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
