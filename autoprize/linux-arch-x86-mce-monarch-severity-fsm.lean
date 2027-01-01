/-
  AutoPrize (autoprize.org), problem linux-arch-x86-mce-monarch-severity-fsm
  Accepted 2026-12-30, proof id 59598, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem noDupNat_append (l : List Nat) (a : Nat) (h : noDupNat l) (h2 : a ∉ l) : noDupNat (l ++ [a]) := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_app (l : List Nat) (m : List Nat) (h : noDupNat (l ++ m)) : noDupNat l := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem sr (w : MceSeverity) (h : selectRecovery w = .panicSystem) : w = .panicSev := by cases w <;> simp_all [selectRecovery]

theorem step_ok (s : MceState) (op : MceOp) (h : ValidMce s) : ValidMce (stepMce s op) := by
  simp only [ValidMce] at h
  cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMce]); (repeat' apply And.intro) <;> first | omega | grind [ValidMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr] | grind (splits := 20) [ValidMce, Option.isSome, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr, cases MceSeverity, cases RecoveryAction, cases McePhase] | (simp_all; done) | ((cases hq0 : s.phase <;> cases hq1 : s.worstSeverity <;> cases hq2 : s.finalAction <;> cases hq3 : s.monarchCpu) <;> simp_all [Option.isSome] <;> grind [ValidMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr, cases MceSeverity, cases RecoveryAction, cases McePhase]) | ((cases hq0 : s.phase <;> cases hq1 : s.worstSeverity <;> cases hq2 : s.finalAction <;> cases hq3 : s.monarchCpu) <;> grind [ValidMce, Option.isSome, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr, cases MceSeverity, cases RecoveryAction, cases McePhase]) | (simp_all [Option.isSome]; grind [sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]) | grind (splits := 25) (ematch := 10) [ValidMce, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr, cases MceSeverity, cases RecoveryAction, cases McePhase]))
theorem run_ok (ops : List MceOp) : ∀ s, ValidMce s → ValidMce (runMce s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (nCpus tol : Nat) : ValidMce (initMce nCpus tol) := by
  first | (simp [ValidMce, initMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]; done) | grind [ValidMce, initMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr] | (simp [ValidMce, initMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]; omega)
theorem reach_ok (nCpus tol : Nat) (ops : List MceOp) : ValidMce (runMce (initMce nCpus tol) ops) := run_ok ops _ (init_ok nCpus tol)
grind_pattern reach_ok => runMce (initMce nCpus tol) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMce, initMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]; done) | grind [ValidMce, initMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr] | (simp [ValidMce, initMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]; omega))
  · grind [ValidMce, stepMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]
  · grind [ValidMce, stepMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]
  · grind [ValidMce, stepMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]
  · grind [ValidMce, stepMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr]
       | cons op t ih =>
         simp only [runMce] at *
         have h1 := ih (stepMce s op)
         cases op <;> simp only [stepMce] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMce, sevRank, maxSev, classifySeverity, selectRecovery, noDupNat, noDupNat_append, noDupNat_app, noDupNat_cat, sr])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
