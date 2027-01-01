/-
  AutoPrize (autoprize.org), problem linux-net-gro-cells-napi-poll-fsm
  Accepted 2026-12-30, proof id 59554, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : GroCellState) (op : GroCellOp) (h : ValidGroCell s) : ValidGroCell (stepGroCell s op) := by
  simp only [ValidGroCell] at h
  cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidGroCell]); (repeat' apply And.intro) <;> first | omega | grind [ValidGroCell] | grind (splits := 20) [ValidGroCell, Option.isSome, cases GroCellPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List GroCellOp) : ∀ s, ValidGroCell s → ValidGroCell (runGroCell s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qcap : Nat) : ValidGroCell (initGroCell qcap) := by
  first | (simp [ValidGroCell, initGroCell]; done) | grind [ValidGroCell, initGroCell] | (simp [ValidGroCell, initGroCell]; omega)
theorem reach_ok (qcap : Nat) (ops : List GroCellOp) : ValidGroCell (runGroCell (initGroCell qcap) ops) := run_ok ops _ (init_ok qcap)
grind_pattern reach_ok => runGroCell (initGroCell qcap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGroCell, initGroCell]; done) | grind [ValidGroCell, initGroCell] | (simp [ValidGroCell, initGroCell]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runGroCell]
       | cons op t ih =>
         simp only [runGroCell] at *
         have h1 := ih (stepGroCell s op)
         cases op <;> simp only [stepGroCell] at * <;> (repeat' split at *) <;> first | omega | grind [ValidGroCell])
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · grind [ValidGroCell, stepGroCell]
  · grind [ValidGroCell, stepGroCell]
  · grind [ValidGroCell, stepGroCell]
  · grind [ValidGroCell, stepGroCell]
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (simp_all [initGroCell, stepGroCell, runGroCell, ValidGroCell, groCellWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGroCell]) <;> (repeat' split) <;> first | rfl | grind []))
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
