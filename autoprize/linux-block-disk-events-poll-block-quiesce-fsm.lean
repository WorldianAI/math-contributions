/-
  AutoPrize (autoprize.org), problem linux-block-disk-events-poll-block-quiesce-fsm
  Accepted 2026-12-30, proof id 59491, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : DiskEvState) (op : DiskEvOp) (h : ValidDiskEv s) : ValidDiskEv (stepDiskEv s op) := by
  simp only [ValidDiskEv] at h
  cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDiskEv]); (repeat' apply And.intro) <;> first | omega | grind [ValidDiskEv] | grind (splits := 20) [ValidDiskEv, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List DiskEvOp) : ∀ s, ValidDiskEv s → ValidDiskEv (runDiskEv s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ms : Nat) : ValidDiskEv (initDiskEv ms) := by
  first | (simp [ValidDiskEv, initDiskEv]; done) | grind [ValidDiskEv, initDiskEv] | (simp [ValidDiskEv, initDiskEv]; omega)
theorem reach_ok (ms : Nat) (ops : List DiskEvOp) : ValidDiskEv (runDiskEv (initDiskEv ms) ops) := run_ok ops _ (init_ok ms)
grind_pattern reach_ok => runDiskEv (initDiskEv ms) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDiskEv, initDiskEv]; done) | grind [ValidDiskEv, initDiskEv] | (simp [ValidDiskEv, initDiskEv]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEv]) <;> (repeat' split) <;> first | rfl | grind []))
  · grind [ValidDiskEv, stepDiskEv]
  · grind [ValidDiskEv, stepDiskEv]
  · grind [ValidDiskEv, stepDiskEv]
  · (simp_all [initDiskEv, stepDiskEv, runDiskEv, ValidDiskEv, diskEvWitnessTrace]; done)
  · (simp_all [initDiskEv, stepDiskEv, runDiskEv, ValidDiskEv, diskEvWitnessTrace]; done)
  · (simp_all [initDiskEv, stepDiskEv, runDiskEv, ValidDiskEv, diskEvWitnessTrace]; done)
  · (simp_all [initDiskEv, stepDiskEv, runDiskEv, ValidDiskEv, diskEvWitnessTrace]; done)
  · (simp_all [initDiskEv, stepDiskEv, runDiskEv, ValidDiskEv, diskEvWitnessTrace]; done)
  · (simp_all [initDiskEv, stepDiskEv, runDiskEv, ValidDiskEv, diskEvWitnessTrace]; done)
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
