/-
  AutoPrize (autoprize.org), problem linux-security-ima-policy-arch-ratchet-gate-fsm
  Accepted 2026-12-30, proof id 59579, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ImaState) (op : ImaOp) (h : ValidIma s) : ValidIma (stepIma s op) := by
  simp only [ValidIma] at h
  cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIma]); (repeat' apply And.intro) <;> first | omega | grind [ValidIma] | grind (splits := 20) [ValidIma, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List ImaOp) : ∀ s, ValidIma s → ValidIma (runIma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIma (initIma ) := by
  first | (simp [ValidIma, initIma]; done) | grind [ValidIma, initIma] | (simp [ValidIma, initIma]; omega)
theorem reach_ok  (ops : List ImaOp) : ValidIma (runIma (initIma ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIma (initIma ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIma, initIma]; done) | grind [ValidIma, initIma] | (simp [ValidIma, initIma]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runIma]
       | cons op t ih =>
         simp only [runIma] at *
         have h1 := ih (stepIma s op)
         cases op <;> simp only [stepIma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIma])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runIma]
       | cons op t ih =>
         simp only [runIma] at *
         have h1 := ih (stepIma s op)
         cases op <;> simp only [stepIma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIma])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runIma]
       | cons op t ih =>
         simp only [runIma] at *
         have h1 := ih (stepIma s op)
         cases op <;> simp only [stepIma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIma])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runIma]
       | cons op t ih =>
         simp only [runIma] at *
         have h1 := ih (stepIma s op)
         cases op <;> simp only [stepIma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIma])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done)
  · (simp_all [initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done)
  · (simp_all [initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done)
  · (simp_all [initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done)
  · (simp_all [initIma, stepIma, runIma, ValidIma, imaWitnessTrace]; done)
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
