/-
  AutoPrize (autoprize.org), problem linux-crypto-api-alg-larval-refcnt-fsm
  Accepted 2026-12-30, proof id 59551, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : CryptoAlgState) (op : CryptoAlgOp) (h : ValidCryptoAlg s) : ValidCryptoAlg (stepCryptoAlg s op) := by
  simp only [ValidCryptoAlg] at h
  cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCryptoAlg]); (repeat' apply And.intro) <;> first | omega | grind [ValidCryptoAlg] | grind (splits := 20) [ValidCryptoAlg, Option.isSome, cases CryptoAlgPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List CryptoAlgOp) : ∀ s, ValidCryptoAlg s → ValidCryptoAlg (runCryptoAlg s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCryptoAlg (initCryptoAlg ) := by
  first | (simp [ValidCryptoAlg, initCryptoAlg]; done) | grind [ValidCryptoAlg, initCryptoAlg] | (simp [ValidCryptoAlg, initCryptoAlg]; omega)
theorem reach_ok  (ops : List CryptoAlgOp) : ValidCryptoAlg (runCryptoAlg (initCryptoAlg ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCryptoAlg (initCryptoAlg ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCryptoAlg, initCryptoAlg]; done) | grind [ValidCryptoAlg, initCryptoAlg] | (simp [ValidCryptoAlg, initCryptoAlg]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCryptoAlg]
       | cons op t ih =>
         simp only [runCryptoAlg] at *
         have h1 := ih (stepCryptoAlg s op)
         cases op <;> simp only [stepCryptoAlg] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCryptoAlg])
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · grind [ValidCryptoAlg, stepCryptoAlg]
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (simp_all [initCryptoAlg, stepCryptoAlg, runCryptoAlg, ValidCryptoAlg, algPassWitnessOps, algFailWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCryptoAlg]) <;> (repeat' split) <;> first | rfl | grind []))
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
