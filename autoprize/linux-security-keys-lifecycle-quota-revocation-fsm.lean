/-
  AutoPrize (autoprize.org), problem linux-security-keys-lifecycle-quota-revocation-fsm
  Accepted 2026-12-30, proof id 59581, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : KeyState) (op : KeyOp) (h : ValidKey s) : ValidKey (stepKey s op) := by
  simp only [ValidKey] at h
  cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKey]); (repeat' apply And.intro) <;> first | omega | grind [ValidKey, keyAlive, keyTerminated] | grind (splits := 20) [ValidKey, Option.isSome, keyAlive, keyTerminated, cases KeyPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [keyAlive, keyTerminated])))
theorem run_ok (ops : List KeyOp) : ∀ s, ValidKey s → ValidKey (runKey s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mk mb hdrBytes : Nat) : ValidKey (initKey mk mb hdrBytes) := by
  first | (simp [ValidKey, initKey, keyAlive, keyTerminated]; done) | grind [ValidKey, initKey, keyAlive, keyTerminated] | (simp [ValidKey, initKey, keyAlive, keyTerminated]; omega)
theorem reach_ok (mk mb hdrBytes : Nat) (ops : List KeyOp) : ValidKey (runKey (initKey mk mb hdrBytes) ops) := run_ok ops _ (init_ok mk mb hdrBytes)
grind_pattern reach_ok => runKey (initKey mk mb hdrBytes) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKey, initKey, keyAlive, keyTerminated]; done) | grind [ValidKey, initKey, keyAlive, keyTerminated] | (simp [ValidKey, initKey, keyAlive, keyTerminated]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyAlive, keyTerminated])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKey]) <;> (repeat' split) <;> first | rfl | grind [keyAlive, keyTerminated]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKey, keyAlive, keyTerminated]
       | cons op t ih =>
         simp only [runKey] at *
         have h1 := ih (stepKey s op)
         cases op <;> simp only [stepKey] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKey, keyAlive, keyTerminated])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKey, keyAlive, keyTerminated]
       | cons op t ih =>
         simp only [runKey] at *
         have h1 := ih (stepKey s op)
         cases op <;> simp only [stepKey] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKey, keyAlive, keyTerminated])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKey, keyAlive, keyTerminated]
       | cons op t ih =>
         simp only [runKey] at *
         have h1 := ih (stepKey s op)
         cases op <;> simp only [stepKey] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKey, keyAlive, keyTerminated])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runKey, keyAlive, keyTerminated]
       | cons op t ih =>
         simp only [runKey] at *
         have h1 := ih (stepKey s op)
         cases op <;> simp only [stepKey] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKey, keyAlive, keyTerminated])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runKey, keyAlive, keyTerminated]
       | cons op t ih =>
         simp only [runKey] at *
         have h1 := ih (stepKey s op)
         cases op <;> simp only [stepKey] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKey, keyAlive, keyTerminated])
  · (simp_all [keyAlive, keyTerminated, initKey, stepKey, runKey, ValidKey, keyWitnessTrace]; done)
  · (simp_all [keyAlive, keyTerminated, initKey, stepKey, runKey, ValidKey, keyWitnessTrace]; done)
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
