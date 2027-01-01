/-
  AutoPrize (autoprize.org), problem linux-iouring-register-restrictions-enable-fsm
  Accepted 2026-12-30, proof id 59631, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasNat_iff] | grind (splits := 20) [NoDupNat, hasNat_iff, Option.isSome]
theorem dedupNats_len_le  (l : List Nat) : (dedupNats  l).length ≤ l.length := by
  induction l <;> first | grind [dedupNats] | grind (splits := 20) [dedupNats, Option.isSome]
theorem dedupNats_sub  (l : List Nat) (x : Nat) (h : x ∈ dedupNats  l) : x ∈ l := by
  induction l <;> first | grind [dedupNats] | grind (splits := 20) [dedupNats, Option.isSome]
theorem NoDupNat_dedupNats_p  (l : List Nat) (h : NoDupNat l) : NoDupNat (dedupNats  l) := by
  induction l <;> first | grind [dedupNats, NoDupNat, dedupNats_sub] | grind (splits := 20) [dedupNats, NoDupNat, dedupNats_sub, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasNat_iff] | grind (splits := 20) [NoDupNat, hasNat_iff, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hh (x : Nat) (l : List Nat) (h : ¬hasNat x l = true) : x ∉ l := by
  induction l <;> grind [hasNat]
theorem dd (l : List Nat) : NoDupNat (dedupNats l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    simp only [dedupNats]; split
    · exact ih
    · rename_i q; exact ⟨fun y hy e => hh _ _ q (e ▸ hy), ih⟩
--nohint hh
--auto

theorem step_ok (s : RestrictionState) (op : RestrictionOp) (h : ValidRestriction s) : ValidRestriction (stepRestriction s op) := by
  simp only [ValidRestriction] at h
  cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRestriction]); (repeat' apply And.intro) <;> first | omega | grind [ValidRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd] | grind (splits := 20) [ValidRestriction, Option.isSome, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]) | ((skip) <;> grind [ValidRestriction, Option.isSome, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]) | (simp_all [Option.isSome]; grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]) | grind (splits := 25) (ematch := 10) [ValidRestriction, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]))
theorem run_ok (ops : List RestrictionOp) : ∀ s, ValidRestriction s → ValidRestriction (runRestriction s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (startDisabled : Bool) : ValidRestriction (initRestriction startDisabled) := by
  first | (simp [ValidRestriction, initRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; done) | grind [ValidRestriction, initRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd] | (simp [ValidRestriction, initRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; omega)
theorem reach_ok (startDisabled : Bool) (ops : List RestrictionOp) : ValidRestriction (runRestriction (initRestriction startDisabled) ops) := run_ok ops _ (init_ok startDisabled)
grind_pattern reach_ok => runRestriction (initRestriction startDisabled) ops

theorem az1s (sz : RestrictionState) (op : RestrictionOp) (h : (sz.ringEnabled = true)) : (((stepRestriction sz op).ringEnabled = true)) ∧ ((stepRestriction sz op).ringEnabled = true) := by
  cases op <;> simp only [stepRestriction] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done)
theorem az1 (opsz : List RestrictionOp) : ∀ sz : RestrictionState, ((sz.ringEnabled = true)) → (runRestriction sz opsz).ringEnabled = true := by
  induction opsz with
  | nil => intro sz h; simp only [runRestriction] at * <;> first | (simp_all; done) | omega | grind | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az1s  sz op h
    have h2 := ih (stepRestriction sz op) h1.1
    have h3 := h1.2
    simp only [runRestriction] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az1s
--nohint az1
theorem az2s (sz : RestrictionState) (op : RestrictionOp) (h : (sz.restrictionsRegistered = true)) : (((stepRestriction sz op).restrictionsRegistered = true)) ∧ ((stepRestriction sz op).restrictionsRegistered = true) := by
  cases op <;> simp only [stepRestriction] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done)
theorem az2 (opsz : List RestrictionOp) : ∀ sz : RestrictionState, ((sz.restrictionsRegistered = true)) → (runRestriction sz opsz).restrictionsRegistered = true := by
  induction opsz with
  | nil => intro sz h; simp only [runRestriction] at * <;> first | (simp_all; done) | omega | grind | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az2s  sz op h
    have h2 := ih (stepRestriction sz op) h1.1
    have h3 := h1.2
    simp only [runRestriction] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az2s
--nohint az2
theorem az3s (sz : RestrictionState) (op : RestrictionOp) (h : (sz.restrictionsRegistered = true)) : (((stepRestriction sz op).restrictionsRegistered = true)) ∧ ((stepRestriction sz op).allowedOpcodes = sz.allowedOpcodes) := by
  cases op <;> simp only [stepRestriction] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done)
theorem az3 (opsz : List RestrictionOp) : ∀ sz : RestrictionState, ((sz.restrictionsRegistered = true)) → (runRestriction sz opsz).allowedOpcodes = sz.allowedOpcodes := by
  induction opsz with
  | nil => intro sz h; simp only [runRestriction] at * <;> first | (simp_all; done) | omega | grind | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az3s  sz op h
    have h2 := ih (stepRestriction sz op) h1.1
    have h3 := h1.2
    simp only [runRestriction] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az3s
--nohint az3
theorem az10s (sz : RestrictionState) (op : RestrictionOp) (h : (sz.ringEnabled = true)) : (((stepRestriction sz op).ringEnabled = true)) ∧ ((stepRestriction sz op).restrictionsRegistered = sz.restrictionsRegistered) := by
  cases op <;> simp only [stepRestriction] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done)
theorem az10 (opsz : List RestrictionOp) : ∀ sz : RestrictionState, ((sz.ringEnabled = true)) → (runRestriction sz opsz).restrictionsRegistered = sz.restrictionsRegistered := by
  induction opsz with
  | nil => intro sz h; simp only [runRestriction] at * <;> first | (simp_all; done) | omega | grind | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az10s  sz op h
    have h2 := ih (stepRestriction sz op) h1.1
    have h3 := h1.2
    simp only [runRestriction] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az10s
--nohint az10
theorem az11s (sz : RestrictionState) (op : RestrictionOp) (h : (sz.ringEnabled = true)) : (((stepRestriction sz op).ringEnabled = true)) ∧ ((stepRestriction sz op).allowedOpcodes = sz.allowedOpcodes) := by
  cases op <;> simp only [stepRestriction] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]; done)
theorem az11 (opsz : List RestrictionOp) : ∀ sz : RestrictionState, ((sz.ringEnabled = true)) → (runRestriction sz opsz).allowedOpcodes = sz.allowedOpcodes := by
  induction opsz with
  | nil => intro sz h; simp only [runRestriction] at * <;> first | (simp_all; done) | omega | grind | grind [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az11s  sz op h
    have h2 := ih (stepRestriction sz op) h1.1
    have h3 := h1.2
    simp only [runRestriction] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az11s
--nohint az11

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRestriction, initRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; done) | grind [ValidRestriction, initRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd] | (simp [ValidRestriction, initRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]
       | cons op t ih =>
         simp only [runRestriction] at *
         have h1 := ih (stepRestriction s op)
         cases op <;> simp only [stepRestriction] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]
       | cons op t ih =>
         simp only [runRestriction] at *
         have h1 := ih (stepRestriction s op)
         cases op <;> simp only [stepRestriction] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]
       | cons op t ih =>
         simp only [runRestriction] at *
         have h1 := ih (stepRestriction s op)
         cases op <;> simp only [stepRestriction] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | rfl | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | rfl | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | rfl | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRestriction]) <;> (repeat' split) <;> first | rfl | grind [hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]))
  · (simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; done)
  · (simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]
       | cons op t ih =>
         simp only [runRestriction] at *
         have h1 := ih (stepRestriction s op)
         cases op <;> simp only [stepRestriction] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]
       | cons op t ih =>
         simp only [runRestriction] at *
         have h1 := ih (stepRestriction s op)
         cases op <;> simp only [stepRestriction] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRestriction, hasNat, dedupNats, NoDupNat, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd])
  · (simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; done)
  · (simp_all [hasNat, dedupNats, NoDupNat, initRestriction, stepRestriction, runRestriction, ValidRestriction, restrictionWitnessTrace, hasNat_iff, hasNat_f, hasNat_app, NoDupNat_append, dedupNats_len_le, dedupNats_sub, NoDupNat_dedupNats_p, NoDupNat_app, NoDupNat_cat, hasNat_app_or, dd]; done)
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
