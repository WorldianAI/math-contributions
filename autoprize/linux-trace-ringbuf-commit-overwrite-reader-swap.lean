/-
  AutoPrize (autoprize.org), problem linux-trace-ringbuf-commit-overwrite-reader-swap
  Accepted 2026-12-30, proof id 59587, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumEvents_append (l m : List SubBuf) : sumEvents (l ++ m) = sumEvents l + sumEvents m := by
  induction l <;> first | grind [sumEvents] | grind (splits := 20) [sumEvents, Option.isSome]
theorem sumEvents_app_add  (l m : List SubBuf) : sumEvents  (l ++ m) = sumEvents  l + sumEvents  m := by
  induction l <;> first | grind [sumEvents] | grind (splits := 20) [sumEvents, Option.isSome]
theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add] | grind (splits := 20) [ValidRb, Option.isSome, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add])))
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRb (initRb ) := by
  first | (simp [ValidRb, initRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]; done) | grind [ValidRb, initRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add] | (simp [ValidRb, initRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]; omega)
theorem reach_ok  (ops : List RbOp) : ValidRb (runRb (initRb ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRb (initRb ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]; done) | grind [ValidRb, initRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add] | (simp [ValidRb, initRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]; omega))
  · grind [ValidRb, stepRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]
  · grind [ValidRb, stepRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]
  · grind [ValidRb, stepRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]
  · grind [ValidRb, stepRb, sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]
  · (simp_all [sumEvents, initRb, stepRb, runRb, bufferedEvents, ValidRb, rbWitnessTrace, sumEvents_append, sumEvents_app_add]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [sumEvents, bufferedEvents, sumEvents_append, sumEvents_app_add]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
