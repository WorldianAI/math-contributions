/-
  AutoPrize (autoprize.org), problem linux-futex-pi-owner-died-boost-conserve
  Accepted 2026-12-31, proof id 59642, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : FutexPiState) (op : FutexPiOp) (h : ValidFutexPi s) : ValidFutexPi (stepFutexPi s op) := by
  simp only [ValidFutexPi] at h
  cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutexPi]); (repeat' apply And.intro) <;> first | omega | grind [ValidFutexPi] | grind (splits := 20) [ValidFutexPi, Option.isSome] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFutexPi]) | ((skip) <;> grind [ValidFutexPi, Option.isSome]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidFutexPi, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome]))
theorem run_ok (ops : List FutexPiOp) : ∀ s, ValidFutexPi s → ValidFutexPi (runFutexPi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutexPi (initFutexPi ) := by
  first | (simp [ValidFutexPi, initFutexPi]; done) | grind [ValidFutexPi, initFutexPi] | (simp [ValidFutexPi, initFutexPi]; omega)
theorem reach_ok  (ops : List FutexPiOp) : ValidFutexPi (runFutexPi (initFutexPi ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutexPi (initFutexPi ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutexPi, initFutexPi]; done) | grind [ValidFutexPi, initFutexPi] | (simp [ValidFutexPi, initFutexPi]; omega))
  · grind [ValidFutexPi, stepFutexPi]
  · grind [ValidFutexPi, stepFutexPi]
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (simp_all [initFutexPi, stepFutexPi, runFutexPi, ValidFutexPi, futexPiWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutexPi]) <;> (repeat' split) <;> first | rfl | grind []))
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
