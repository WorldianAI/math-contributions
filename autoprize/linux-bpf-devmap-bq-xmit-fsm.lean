/-
  AutoPrize (autoprize.org), problem linux-bpf-devmap-bq-xmit-fsm
  Accepted 2026-12-30, proof id 59549, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : DevMapState) (op : DevMapOp) (h : ValidDevMap s) : ValidDevMap (stepDevMap s op) := by
  simp only [ValidDevMap] at h
  cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDevMap]); (repeat' apply And.intro) <;> first | omega | grind [ValidDevMap] | grind (splits := 20) [ValidDevMap, Option.isSome, cases DevMapPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List DevMapOp) : ∀ s, ValidDevMap s → ValidDevMap (runDevMap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (bcap : Nat) : ValidDevMap (initDevMap bcap) := by
  first | (simp [ValidDevMap, initDevMap]; done) | grind [ValidDevMap, initDevMap] | (simp [ValidDevMap, initDevMap]; omega)
theorem reach_ok (bcap : Nat) (ops : List DevMapOp) : ValidDevMap (runDevMap (initDevMap bcap) ops) := run_ok ops _ (init_ok bcap)
grind_pattern reach_ok => runDevMap (initDevMap bcap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDevMap, initDevMap]; done) | grind [ValidDevMap, initDevMap] | (simp [ValidDevMap, initDevMap]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDevMap]
       | cons op t ih =>
         simp only [runDevMap] at *
         have h1 := ih (stepDevMap s op)
         cases op <;> simp only [stepDevMap] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDevMap])
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (simp_all [initDevMap, stepDevMap, runDevMap, ValidDevMap, devMapWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDevMap]) <;> (repeat' split) <;> first | rfl | grind []))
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
