/-
  AutoPrize (autoprize.org), problem linux-crypto-pefile-authenticode-fsm
  Accepted 2026-12-30, proof id 59529, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : PefileState) (op : PefileOp) (h : ValidPefile s) : ValidPefile (stepPefile s op) := by
  simp only [ValidPefile] at h
  cases op <;> (try simp only [stepPefile]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPefile]); (repeat' apply And.intro) <;> first | omega | grind [ValidPefile, totalFailures] | grind (splits := 20) [ValidPefile, Option.isSome, totalFailures, cases PefilePhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [totalFailures])))
theorem run_ok (ops : List PefileOp) : ∀ s, ValidPefile s → ValidPefile (runPefile s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPefile (initPefile ) := by
  first | (simp [ValidPefile, initPefile, totalFailures]; done) | grind [ValidPefile, initPefile, totalFailures] | (simp [ValidPefile, initPefile, totalFailures]; omega)
theorem reach_ok  (ops : List PefileOp) : ValidPefile (runPefile (initPefile ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPefile (initPefile ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPefile, initPefile, totalFailures]; done) | grind [ValidPefile, initPefile, totalFailures] | (simp [ValidPefile, initPefile, totalFailures]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPefile, totalFailures]
       | cons op t ih =>
         simp only [runPefile] at *
         have h1 := ih (stepPefile s op)
         cases op <;> simp only [stepPefile] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPefile, totalFailures])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPefile, totalFailures]
       | cons op t ih =>
         simp only [runPefile] at *
         have h1 := ih (stepPefile s op)
         cases op <;> simp only [stepPefile] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPefile, totalFailures])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPefile, totalFailures]
       | cons op t ih =>
         simp only [runPefile] at *
         have h1 := ih (stepPefile s op)
         cases op <;> simp only [stepPefile] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPefile, totalFailures])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPefile, totalFailures]
       | cons op t ih =>
         simp only [runPefile] at *
         have h1 := ih (stepPefile s op)
         cases op <;> simp only [stepPefile] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPefile, totalFailures])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPefile, totalFailures]
       | cons op t ih =>
         simp only [runPefile] at *
         have h1 := ih (stepPefile s op)
         cases op <;> simp only [stepPefile] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPefile, totalFailures])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPefile, totalFailures]
       | cons op t ih =>
         simp only [runPefile] at *
         have h1 := ih (stepPefile s op)
         cases op <;> simp only [stepPefile] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPefile, totalFailures])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPefile, totalFailures]
       | cons op t ih =>
         simp only [runPefile] at *
         have h1 := ih (stepPefile s op)
         cases op <;> simp only [stepPefile] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPefile, totalFailures])
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (simp_all [initPefile, totalFailures, stepPefile, runPefile, ValidPefile, pefileAcceptOps, pefileBlacklistOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPefile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalFailures])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPefile]) <;> (repeat' split) <;> first | rfl | grind [totalFailures]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPefile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalFailures])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPefile]) <;> (repeat' split) <;> first | rfl | grind [totalFailures]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPefile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalFailures])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPefile]) <;> (repeat' split) <;> first | rfl | grind [totalFailures]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
