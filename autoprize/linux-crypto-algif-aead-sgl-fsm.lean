/-
  AutoPrize (autoprize.org), problem linux-crypto-algif-aead-sgl-fsm
  Accepted 2026-12-31, proof id 59690, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : AlgAeadState) (op : AlgAeadOp) (h : ValidAlgAead s) : ValidAlgAead (stepAlgAead s op) := by
  simp only [ValidAlgAead] at h
  cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidAlgAead]); (repeat' apply And.intro) <;> first | omega | grind [ValidAlgAead] | grind (splits := 20) [ValidAlgAead, Option.isSome, cases AlgAeadPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidAlgAead, cases AlgAeadPhase]) | ((cases hq0 : s.phase) <;> grind [ValidAlgAead, Option.isSome, cases AlgAeadPhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidAlgAead, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases AlgAeadPhase]))
theorem run_ok (ops : List AlgAeadOp) : ∀ s, ValidAlgAead s → ValidAlgAead (runAlgAead s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap tag : Nat) : ValidAlgAead (initAlgAead cap tag) := by
  first | (simp [ValidAlgAead, initAlgAead]; done) | grind [ValidAlgAead, initAlgAead] | (simp [ValidAlgAead, initAlgAead]; omega)
theorem reach_ok (cap tag : Nat) (ops : List AlgAeadOp) : ValidAlgAead (runAlgAead (initAlgAead cap tag) ops) := run_ok ops _ (init_ok cap tag)
grind_pattern reach_ok => runAlgAead (initAlgAead cap tag) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAlgAead, initAlgAead]; done) | grind [ValidAlgAead, initAlgAead] | (simp [ValidAlgAead, initAlgAead]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runAlgAead]
       | cons op t ih =>
         simp only [runAlgAead] at *
         have h1 := ih (stepAlgAead s op)
         cases op <;> simp only [stepAlgAead] at * <;> (repeat' split at *) <;> first | omega | grind [ValidAlgAead])
  · (simp_all [initAlgAead, stepAlgAead, runAlgAead, ValidAlgAead, algAeadWitnessOps]; done)
  · (simp_all [initAlgAead, stepAlgAead, runAlgAead, ValidAlgAead, algAeadWitnessOps]; done)
  · (simp_all [initAlgAead, stepAlgAead, runAlgAead, ValidAlgAead, algAeadWitnessOps]; done)
  · (simp_all [initAlgAead, stepAlgAead, runAlgAead, ValidAlgAead, algAeadWitnessOps]; done)
  · (simp_all [initAlgAead, stepAlgAead, runAlgAead, ValidAlgAead, algAeadWitnessOps]; done)
  · grind [ValidAlgAead, stepAlgAead]
  · grind [ValidAlgAead, stepAlgAead]
  · grind [ValidAlgAead, stepAlgAead]
  · grind [ValidAlgAead, stepAlgAead]
  · grind [ValidAlgAead, stepAlgAead]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlgAead]) <;> (repeat' split) <;> first | rfl | grind []))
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
