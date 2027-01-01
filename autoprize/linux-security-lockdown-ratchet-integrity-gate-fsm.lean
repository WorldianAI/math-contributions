/-
  AutoPrize (autoprize.org), problem linux-security-lockdown-ratchet-integrity-gate-fsm
  Accepted 2026-12-31, proof id 59711, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fz1 (s : LockdownState) (op : LockdownOp) (h : s.level = .confidentiality) : (fun s : LockdownState => s.level = .confidentiality) (stepLockdown s op) := by
  cases op <;> simp only [stepLockdown] <;> (repeat' split) <;> first | exact h | (simp_all; done) | (rename_i xx _; cases xx <;> simp_all [levelRank, reasonGate, isAllowed, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done) | grind [levelRank, reasonGate, isAllowed, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]
theorem fzr (ops : List LockdownOp) : ∀ s : LockdownState, (s.level = .confidentiality) → (fun s : LockdownState => s.level = .confidentiality) (runLockdown s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (fz1 s a h)
--nohint fz1
--nohint fzr

theorem step_ok (s : LockdownState) (op : LockdownOp) (h : ValidLockdown s) : ValidLockdown (stepLockdown s op) := by
  simp only [ValidLockdown] at h
  cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLockdown]); (repeat' apply And.intro) <;> first | omega | grind [ValidLockdown, levelRank, reasonGate, isAllowed] | grind (splits := 20) [ValidLockdown, Option.isSome, levelRank, reasonGate, isAllowed, cases LockdownLevel, cases LockdownReason] | (simp_all; done) | ((cases hq0 : s.level) <;> simp_all [Option.isSome] <;> grind [ValidLockdown, levelRank, reasonGate, isAllowed, cases LockdownLevel, cases LockdownReason]) | ((cases hq0 : s.level) <;> grind [ValidLockdown, Option.isSome, levelRank, reasonGate, isAllowed, cases LockdownLevel, cases LockdownReason]) | (simp_all [Option.isSome]; grind [levelRank, reasonGate, isAllowed]) | grind (splits := 25) (ematch := 10) [ValidLockdown, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, levelRank, reasonGate, isAllowed, cases LockdownLevel, cases LockdownReason]))
theorem run_ok (ops : List LockdownOp) : ∀ s, ValidLockdown s → ValidLockdown (runLockdown s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidLockdown (initLockdown ) := by
  first | (simp [ValidLockdown, initLockdown, levelRank, reasonGate, isAllowed]; done) | grind [ValidLockdown, initLockdown, levelRank, reasonGate, isAllowed] | (simp [ValidLockdown, initLockdown, levelRank, reasonGate, isAllowed]; omega)
theorem reach_ok  (ops : List LockdownOp) : ValidLockdown (runLockdown (initLockdown ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLockdown (initLockdown ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLockdown, initLockdown, levelRank, reasonGate, isAllowed]; done) | grind [ValidLockdown, initLockdown, levelRank, reasonGate, isAllowed] | (simp [ValidLockdown, initLockdown, levelRank, reasonGate, isAllowed]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [levelRank, reasonGate, isAllowed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLockdown]) <;> (repeat' split) <;> first | rfl | grind [levelRank, reasonGate, isAllowed]))
  · exact fzr _ _ ‹_›
  · ((try simp only [ValidLockdown, stepLockdown] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, levelRank, reasonGate, isAllowed, cases LockdownLevel, cases LockdownReason])
  · ((try simp only [ValidLockdown, stepLockdown] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, levelRank, reasonGate, isAllowed, cases LockdownLevel, cases LockdownReason])
  · ((try simp only [ValidLockdown, stepLockdown] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, levelRank, reasonGate, isAllowed, cases LockdownLevel, cases LockdownReason])
  · (simp_all [levelRank, reasonGate, isAllowed, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done)
  · (simp_all [levelRank, reasonGate, isAllowed, initLockdown, stepLockdown, runLockdown, ValidLockdown, lockdownWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
