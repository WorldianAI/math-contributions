/-
  AutoPrize (autoprize.org), problem linux-crypto-sp800108-kdf-ctr-fsm
  Accepted 2026-12-30, proof id 59520, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : KdfState) (op : KdfOp) (h : ValidKdf s) : ValidKdf (stepKdf s op) := by
  simp only [ValidKdf] at h
  cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKdf]); (repeat' apply And.intro) <;> first | omega | grind [ValidKdf] | grind (splits := 20) [ValidKdf, Option.isSome, cases KdfPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List KdfOp) : ∀ s, ValidKdf s → ValidKdf (runKdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidKdf (initKdf cap) := by
  first | (simp [ValidKdf, initKdf]; done) | grind [ValidKdf, initKdf] | (simp [ValidKdf, initKdf]; omega)
theorem reach_ok (cap : Nat) (ops : List KdfOp) : ValidKdf (runKdf (initKdf cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runKdf (initKdf cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKdf, initKdf]; done) | grind [ValidKdf, initKdf] | (simp [ValidKdf, initKdf]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKdf]
       | cons op t ih =>
         simp only [runKdf] at *
         have h1 := ih (stepKdf s op)
         cases op <;> simp only [stepKdf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKdf])
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · grind [ValidKdf, stepKdf]
  · grind [ValidKdf, stepKdf]
  · grind [ValidKdf, stepKdf]
  · grind [ValidKdf, stepKdf]
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (simp_all [initKdf, stepKdf, runKdf, ValidKdf, kdfWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKdf]) <;> (repeat' split) <;> first | rfl | grind []))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
