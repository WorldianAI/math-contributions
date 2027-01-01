/-
  AutoPrize (autoprize.org), problem linux-bpf-struct-ops-link-reg-fsm
  Accepted 2026-12-30, proof id 59537, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : StructOpsState) (op : StructOpsOp) (h : ValidStructOps s) : ValidStructOps (stepStructOps s op) := by
  simp only [ValidStructOps] at h
  cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidStructOps]); (repeat' apply And.intro) <;> first | omega | grind [ValidStructOps] | grind (splits := 20) [ValidStructOps, Option.isSome, cases StructOpsPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List StructOpsOp) : ∀ s, ValidStructOps s → ValidStructOps (runStructOps s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidStructOps (initStructOps cap) := by
  first | (simp [ValidStructOps, initStructOps]; done) | grind [ValidStructOps, initStructOps] | (simp [ValidStructOps, initStructOps]; omega)
theorem reach_ok (cap : Nat) (ops : List StructOpsOp) : ValidStructOps (runStructOps (initStructOps cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runStructOps (initStructOps cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidStructOps, initStructOps]; done) | grind [ValidStructOps, initStructOps] | (simp [ValidStructOps, initStructOps]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runStructOps]
       | cons op t ih =>
         simp only [runStructOps] at *
         have h1 := ih (stepStructOps s op)
         cases op <;> simp only [stepStructOps] at * <;> (repeat' split at *) <;> first | omega | grind [ValidStructOps])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runStructOps]
       | cons op t ih =>
         simp only [runStructOps] at *
         have h1 := ih (stepStructOps s op)
         cases op <;> simp only [stepStructOps] at * <;> (repeat' split at *) <;> first | omega | grind [ValidStructOps])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runStructOps]
       | cons op t ih =>
         simp only [runStructOps] at *
         have h1 := ih (stepStructOps s op)
         cases op <;> simp only [stepStructOps] at * <;> (repeat' split at *) <;> first | omega | grind [ValidStructOps])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runStructOps]
       | cons op t ih =>
         simp only [runStructOps] at *
         have h1 := ih (stepStructOps s op)
         cases op <;> simp only [stepStructOps] at * <;> (repeat' split at *) <;> first | omega | grind [ValidStructOps])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runStructOps]
       | cons op t ih =>
         simp only [runStructOps] at *
         have h1 := ih (stepStructOps s op)
         cases op <;> simp only [stepStructOps] at * <;> (repeat' split at *) <;> first | omega | grind [ValidStructOps])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runStructOps]
       | cons op t ih =>
         simp only [runStructOps] at *
         have h1 := ih (stepStructOps s op)
         cases op <;> simp only [stepStructOps] at * <;> (repeat' split at *) <;> first | omega | grind [ValidStructOps])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runStructOps]
       | cons op t ih =>
         simp only [runStructOps] at *
         have h1 := ih (stepStructOps s op)
         cases op <;> simp only [stepStructOps] at * <;> (repeat' split at *) <;> first | omega | grind [ValidStructOps])
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · grind [ValidStructOps, stepStructOps]
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (simp_all [initStructOps, stepStructOps, runStructOps, ValidStructOps, structOpsWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepStructOps]) <;> (repeat' split) <;> first | rfl | grind []))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
