/-
  AutoPrize (autoprize.org), problem linux-crypto-sm2-ec-verify-fsm
  Accepted 2026-12-31, proof id 59678, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : Sm2State) (op : Sm2Op) (h : ValidSm2 s) : ValidSm2 (stepSm2 s op) := by
  simp only [ValidSm2] at h
  cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSm2]); (repeat' apply And.intro) <;> first | omega | grind [ValidSm2] | grind (splits := 20) [ValidSm2, Option.isSome, cases Sm2Phase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidSm2, cases Sm2Phase]) | ((cases hq0 : s.phase) <;> grind [ValidSm2, Option.isSome, cases Sm2Phase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidSm2, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases Sm2Phase]))
theorem run_ok (ops : List Sm2Op) : ∀ s, ValidSm2 s → ValidSm2 (runSm2 s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidSm2 (initSm2 cap) := by
  first | (simp [ValidSm2, initSm2]; done) | grind [ValidSm2, initSm2] | (simp [ValidSm2, initSm2]; omega)
theorem reach_ok (cap : Nat) (ops : List Sm2Op) : ValidSm2 (runSm2 (initSm2 cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runSm2 (initSm2 cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSm2, initSm2]; done) | grind [ValidSm2, initSm2] | (simp [ValidSm2, initSm2]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSm2]
       | cons op t ih =>
         simp only [runSm2] at *
         have h1 := ih (stepSm2 s op)
         cases op <;> simp only [stepSm2] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSm2])
  · grind [ValidSm2, stepSm2]
  · grind [ValidSm2, stepSm2]
  · grind [ValidSm2, stepSm2]
  · grind [ValidSm2, stepSm2]
  · grind [ValidSm2, stepSm2]
  · grind [ValidSm2, stepSm2]
  · grind [ValidSm2, stepSm2]
  · grind [ValidSm2, stepSm2]
  · (simp_all [initSm2, stepSm2, runSm2, ValidSm2, sm2WitnessOps]; done)
  · (simp_all [initSm2, stepSm2, runSm2, ValidSm2, sm2WitnessOps]; done)
  · (simp_all [initSm2, stepSm2, runSm2, ValidSm2, sm2WitnessOps]; done)
  · (simp_all [initSm2, stepSm2, runSm2, ValidSm2, sm2WitnessOps]; done)
  · (simp_all [initSm2, stepSm2, runSm2, ValidSm2, sm2WitnessOps]; done)
  · (simp_all [initSm2, stepSm2, runSm2, ValidSm2, sm2WitnessOps]; done)
  · (simp_all [initSm2, stepSm2, runSm2, ValidSm2, sm2WitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSm2]) <;> (repeat' split) <;> first | rfl | grind []))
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
