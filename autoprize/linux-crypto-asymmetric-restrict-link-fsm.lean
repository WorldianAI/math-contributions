/-
  AutoPrize (autoprize.org), problem linux-crypto-asymmetric-restrict-link-fsm
  Accepted 2026-12-31, proof id 59922, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RestrictKeyringState) (op : RestrictKeyringOp) (h : ValidRestrictKeyring s) : ValidRestrictKeyring (stepRestrictKeyring s op) := by
  simp only [ValidRestrictKeyring] at h
  cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRestrictKeyring]); (repeat' apply And.intro) <;> first | omega | grind [ValidRestrictKeyring] | grind (splits := 20) [ValidRestrictKeyring, Option.isSome, cases KeyringPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidRestrictKeyring, cases KeyringPhase]) | ((cases hq0 : s.phase) <;> grind [ValidRestrictKeyring, Option.isSome, cases KeyringPhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidRestrictKeyring, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases KeyringPhase]))
theorem run_ok (ops : List RestrictKeyringOp) : ∀ s, ValidRestrictKeyring s → ValidRestrictKeyring (runRestrictKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) (reqCA chkBL : Bool) : ValidRestrictKeyring (initRestrictKeyring cap reqCA chkBL) := by
  first | (simp [ValidRestrictKeyring, initRestrictKeyring]; done) | grind [ValidRestrictKeyring, initRestrictKeyring] | (simp [ValidRestrictKeyring, initRestrictKeyring]; omega)
theorem reach_ok (cap : Nat) (reqCA chkBL : Bool) (ops : List RestrictKeyringOp) : ValidRestrictKeyring (runRestrictKeyring (initRestrictKeyring cap reqCA chkBL) ops) := run_ok ops _ (init_ok cap reqCA chkBL)
grind_pattern reach_ok => runRestrictKeyring (initRestrictKeyring cap reqCA chkBL) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRestrictKeyring, initRestrictKeyring]; done) | grind [ValidRestrictKeyring, initRestrictKeyring] | (simp [ValidRestrictKeyring, initRestrictKeyring]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestrictKeyring]
       | cons op t ih =>
         simp only [runRestrictKeyring] at *
         have h1 := ih (stepRestrictKeyring s op)
         cases op <;> simp only [stepRestrictKeyring] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestrictKeyring])
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (simp_all [initRestrictKeyring, stepRestrictKeyring, runRestrictKeyring, ValidRestrictKeyring, restrictWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestrictKeyring]) <;> (repeat' split) <;> first | rfl | grind []))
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
