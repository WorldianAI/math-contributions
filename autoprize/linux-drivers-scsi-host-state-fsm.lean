/-
  AutoPrize (autoprize.org), problem linux-drivers-scsi-host-state-fsm
  Accepted 2026-12-30, proof id 59512, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ScsiHostState) (op : ScsiHostOp) (h : ValidScsiHost s) : ValidScsiHost (stepScsiHost s op) := by
  simp only [ValidScsiHost] at h
  cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidScsiHost]); (repeat' apply And.intro) <;> first | omega | grind [ValidScsiHost, validHostTransition, inRecoveryPhase] | grind (splits := 20) [ValidScsiHost, Option.isSome, validHostTransition, inRecoveryPhase, cases ScsiHostPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [validHostTransition, inRecoveryPhase])))
theorem run_ok (ops : List ScsiHostOp) : ∀ s, ValidScsiHost s → ValidScsiHost (runScsiHost s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cq : Nat) : ValidScsiHost (initScsiHost cq) := by
  first | (simp [ValidScsiHost, initScsiHost, validHostTransition, inRecoveryPhase]; done) | grind [ValidScsiHost, initScsiHost, validHostTransition, inRecoveryPhase] | (simp [ValidScsiHost, initScsiHost, validHostTransition, inRecoveryPhase]; omega)
theorem reach_ok (cq : Nat) (ops : List ScsiHostOp) : ValidScsiHost (runScsiHost (initScsiHost cq) ops) := run_ok ops _ (init_ok cq)
grind_pattern reach_ok => runScsiHost (initScsiHost cq) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidScsiHost, initScsiHost, validHostTransition, inRecoveryPhase]; done) | grind [ValidScsiHost, initScsiHost, validHostTransition, inRecoveryPhase] | (simp [ValidScsiHost, initScsiHost, validHostTransition, inRecoveryPhase]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validHostTransition, inRecoveryPhase])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | rfl | grind [validHostTransition, inRecoveryPhase]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validHostTransition, inRecoveryPhase])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | rfl | grind [validHostTransition, inRecoveryPhase]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validHostTransition, inRecoveryPhase])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | rfl | grind [validHostTransition, inRecoveryPhase]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validHostTransition, inRecoveryPhase])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | rfl | grind [validHostTransition, inRecoveryPhase]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validHostTransition, inRecoveryPhase])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | rfl | grind [validHostTransition, inRecoveryPhase]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validHostTransition, inRecoveryPhase])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | rfl | grind [validHostTransition, inRecoveryPhase]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validHostTransition, inRecoveryPhase])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepScsiHost]) <;> (repeat' split) <;> first | rfl | grind [validHostTransition, inRecoveryPhase]))
  · (simp_all [validHostTransition, inRecoveryPhase, initScsiHost, stepScsiHost, runScsiHost, ValidScsiHost, scsiHostWitnessTrace]; done)
  · (simp_all [validHostTransition, inRecoveryPhase, initScsiHost, stepScsiHost, runScsiHost, ValidScsiHost, scsiHostWitnessTrace]; done)
  · (simp_all [validHostTransition, inRecoveryPhase, initScsiHost, stepScsiHost, runScsiHost, ValidScsiHost, scsiHostWitnessTrace]; done)
  · (simp_all [validHostTransition, inRecoveryPhase, initScsiHost, stepScsiHost, runScsiHost, ValidScsiHost, scsiHostWitnessTrace]; done)
  · (simp_all [validHostTransition, inRecoveryPhase, initScsiHost, stepScsiHost, runScsiHost, ValidScsiHost, scsiHostWitnessTrace]; done)
  · (simp_all [validHostTransition, inRecoveryPhase, initScsiHost, stepScsiHost, runScsiHost, ValidScsiHost, scsiHostWitnessTrace]; done)
  · (simp_all [validHostTransition, inRecoveryPhase, initScsiHost, stepScsiHost, runScsiHost, ValidScsiHost, scsiHostWitnessTrace]; done)
  · grind [ValidScsiHost, stepScsiHost, validHostTransition, inRecoveryPhase]
  · grind [ValidScsiHost, stepScsiHost, validHostTransition, inRecoveryPhase]
  · grind [ValidScsiHost, stepScsiHost, validHostTransition, inRecoveryPhase]
  · grind [ValidScsiHost, stepScsiHost, validHostTransition, inRecoveryPhase]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
