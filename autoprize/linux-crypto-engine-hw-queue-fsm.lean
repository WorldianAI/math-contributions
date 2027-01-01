/-
  AutoPrize (autoprize.org), problem linux-crypto-engine-hw-queue-fsm
  Accepted 2026-12-30, proof id 59594, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : CryptoEngineState) (op : CryptoEngineOp) (h : ValidEngine s) : ValidEngine (stepEngine s op) := by
  simp only [ValidEngine] at h
  cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEngine]); (repeat' apply And.intro) <;> first | omega | grind [ValidEngine] | grind (splits := 20) [ValidEngine, Option.isSome, cases EnginePhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidEngine, cases EnginePhase]) | ((cases hq0 : s.phase) <;> grind [ValidEngine, Option.isSome, cases EnginePhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidEngine, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases EnginePhase]))
theorem run_ok (ops : List CryptoEngineOp) : ∀ s, ValidEngine s → ValidEngine (runEngine s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (qcap : Nat) : ValidEngine (initEngine qcap) := by
  first | (simp [ValidEngine, initEngine]; done) | grind [ValidEngine, initEngine] | (simp [ValidEngine, initEngine]; omega)
theorem reach_ok (qcap : Nat) (ops : List CryptoEngineOp) : ValidEngine (runEngine (initEngine qcap) ops) := run_ok ops _ (init_ok qcap)
grind_pattern reach_ok => runEngine (initEngine qcap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEngine, initEngine]; done) | grind [ValidEngine, initEngine] | (simp [ValidEngine, initEngine]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEngine]
       | cons op t ih =>
         simp only [runEngine] at *
         have h1 := ih (stepEngine s op)
         cases op <;> simp only [stepEngine] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEngine])
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · grind [ValidEngine, stepEngine]
  · grind [ValidEngine, stepEngine]
  · grind [ValidEngine, stepEngine]
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · (simp_all [initEngine, stepEngine, runEngine, ValidEngine, engineWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEngine]) <;> (repeat' split) <;> first | rfl | grind []))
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
