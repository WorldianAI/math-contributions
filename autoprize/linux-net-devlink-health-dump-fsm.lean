/-
  AutoPrize (autoprize.org), problem linux-net-devlink-health-dump-fsm
  Accepted 2026-12-31, proof id 59643, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : DevlinkHealthState) (op : DevlinkHealthOp) (h : ValidHealth s) : ValidHealth (stepHealth s op) := by
  simp only [ValidHealth] at h
  cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHealth]); (repeat' apply And.intro) <;> first | omega | grind [ValidHealth] | grind (splits := 20) [ValidHealth, Option.isSome, cases HealthPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidHealth, cases HealthPhase]) | ((cases hq0 : s.phase) <;> grind [ValidHealth, Option.isSome, cases HealthPhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidHealth, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases HealthPhase]))
theorem run_ok (ops : List DevlinkHealthOp) : ∀ s, ValidHealth s → ValidHealth (runHealth s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (gp : Nat) : ValidHealth (initHealth gp) := by
  first | (simp [ValidHealth, initHealth]; done) | grind [ValidHealth, initHealth] | (simp [ValidHealth, initHealth]; omega)
theorem reach_ok (gp : Nat) (ops : List DevlinkHealthOp) : ValidHealth (runHealth (initHealth gp) ops) := run_ok ops _ (init_ok gp)
grind_pattern reach_ok => runHealth (initHealth gp) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHealth, initHealth]; done) | grind [ValidHealth, initHealth] | (simp [ValidHealth, initHealth]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHealth]
       | cons op t ih =>
         simp only [runHealth] at *
         have h1 := ih (stepHealth s op)
         cases op <;> simp only [stepHealth] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHealth])
  · grind [ValidHealth, stepHealth]
  · grind [ValidHealth, stepHealth]
  · grind [ValidHealth, stepHealth]
  · grind [ValidHealth, stepHealth]
  · grind [ValidHealth, stepHealth]
  · grind [ValidHealth, stepHealth]
  · (simp_all [initHealth, stepHealth, runHealth, ValidHealth, healthWitnessOps]; done)
  · (simp_all [initHealth, stepHealth, runHealth, ValidHealth, healthWitnessOps]; done)
  · (simp_all [initHealth, stepHealth, runHealth, ValidHealth, healthWitnessOps]; done)
  · (simp_all [initHealth, stepHealth, runHealth, ValidHealth, healthWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHealth]) <;> (repeat' split) <;> first | rfl | grind []))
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
