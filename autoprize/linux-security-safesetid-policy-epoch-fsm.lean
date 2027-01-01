/-
  AutoPrize (autoprize.org), problem linux-security-safesetid-policy-epoch-fsm
  Accepted 2026-12-31, proof id 59712, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem isConstrained_ex_srcUid (k : Nat) (l : List UidRule) : isConstrained k l = true ↔ ∃ e ∈ l, e.srcUid = k := by
  induction l <;> first | grind [isConstrained] | grind (splits := 20) [isConstrained, Option.isSome]
theorem hasRule_gx (src dst : Nat) (l : List UidRule) : hasRule src dst l = true ↔ ∃ x ∈ l, ((x.srcUid == src && x.dstUid == dst)) := by
  induction l <;> first | grind [hasRule] | grind (splits := 20) [hasRule, Option.isSome]
theorem isConstrained_gx (src : Nat) (l : List UidRule) : isConstrained src l = true ↔ ∃ x ∈ l, ((x.srcUid == src)) := by
  induction l <;> first | grind [isConstrained] | grind (splits := 20) [isConstrained, Option.isSome]
theorem hasRule_app_or (src dst : Nat) (l m : List UidRule) : hasRule src dst (l ++ m) = (hasRule src dst l || hasRule src dst m) := by
  induction l <;> first | grind [hasRule] | grind (splits := 20) [hasRule, Option.isSome]
theorem isConstrained_app_or (src : Nat) (l m : List UidRule) : isConstrained src (l ++ m) = (isConstrained src l || isConstrained src m) := by
  induction l <;> first | grind [isConstrained] | grind (splits := 20) [isConstrained, Option.isSome]
theorem step_ok (s : SafeSetIdState) (op : SafeSetIdOp) (h : ValidSafeSetId s) : ValidSafeSetId (stepSafeSetId s op) := by
  simp only [ValidSafeSetId] at h
  cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSafeSetId]); (repeat' apply And.intro) <;> first | omega | grind [ValidSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or] | grind (splits := 20) [ValidSafeSetId, Option.isSome, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]) | ((skip) <;> grind [ValidSafeSetId, Option.isSome, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]) | (simp_all [Option.isSome]; grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]) | grind (splits := 25) (ematch := 10) [ValidSafeSetId, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]))
theorem run_ok (ops : List SafeSetIdOp) : ∀ s, ValidSafeSetId s → ValidSafeSetId (runSafeSetId s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initUid : Nat) : ValidSafeSetId (initSafeSetId initUid) := by
  first | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]; done) | grind [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or] | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]; omega)
theorem reach_ok (initUid : Nat) (ops : List SafeSetIdOp) : ValidSafeSetId (runSafeSetId (initSafeSetId initUid) ops) := run_ok ops _ (init_ok initUid)
grind_pattern reach_ok => runSafeSetId (initSafeSetId initUid) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]; done) | grind [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or] | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]
       | cons op t ih =>
         simp only [runSafeSetId] at *
         have h1 := ih (stepSafeSetId s op)
         cases op <;> simp only [stepSafeSetId] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]
       | cons op t ih =>
         simp only [runSafeSetId] at *
         have h1 := ih (stepSafeSetId s op)
         cases op <;> simp only [stepSafeSetId] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]
       | cons op t ih =>
         simp only [runSafeSetId] at *
         have h1 := ih (stepSafeSetId s op)
         cases op <;> simp only [stepSafeSetId] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or])
  · grind [ValidSafeSetId, stepSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]
  · grind [ValidSafeSetId, stepSafeSetId, hasRule, isConstrained, uidPermitted, NoDupRule, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]
  · (simp_all [hasRule, isConstrained, uidPermitted, initSafeSetId, stepSafeSetId, runSafeSetId, NoDupRule, ValidSafeSetId, safeSetIdWitnessTrace, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]; done)
  · (simp_all [hasRule, isConstrained, uidPermitted, initSafeSetId, stepSafeSetId, runSafeSetId, NoDupRule, ValidSafeSetId, safeSetIdWitnessTrace, isConstrained_ex_srcUid, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
