/-
  AutoPrize (autoprize.org), problem linux-crypto-ansi-cprng-reseed-fsm
  Accepted 2026-12-30, proof id 59519, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : CprngState) (op : CprngOp) (h : ValidCprng s) : ValidCprng (stepCprng s op) := by
  simp only [ValidCprng] at h
  cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCprng]); (repeat' apply And.intro) <;> first | omega | grind [ValidCprng] | grind (splits := 20) [ValidCprng, Option.isSome, cases CprngPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List CprngOp) : ∀ s, ValidCprng s → ValidCprng (runCprng s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidCprng (initCprng cap) := by
  first | (simp [ValidCprng, initCprng]; done) | grind [ValidCprng, initCprng] | (simp [ValidCprng, initCprng]; omega)
theorem reach_ok (cap : Nat) (ops : List CprngOp) : ValidCprng (runCprng (initCprng cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runCprng (initCprng cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCprng, initCprng]; done) | grind [ValidCprng, initCprng] | (simp [ValidCprng, initCprng]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCprng]
       | cons op t ih =>
         simp only [runCprng] at *
         have h1 := ih (stepCprng s op)
         cases op <;> simp only [stepCprng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCprng])
  · grind [ValidCprng, stepCprng]
  · grind [ValidCprng, stepCprng]
  · grind [ValidCprng, stepCprng]
  · grind [ValidCprng, stepCprng]
  · grind [ValidCprng, stepCprng]
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (simp_all [initCprng, stepCprng, runCprng, ValidCprng, cprngWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCprng]) <;> (repeat' split) <;> first | rfl | grind []))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
