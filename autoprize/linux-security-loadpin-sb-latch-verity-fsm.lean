/-
  AutoPrize (autoprize.org), problem linux-security-loadpin-sb-latch-verity-fsm
  Accepted 2026-12-31, proof id 59709, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasDigest_iff (k : Nat) (l : List Nat) : hasDigest k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem hasDigest_f (k : Nat) (l : List Nat) (h : hasDigest k l = false) : k ∉ l := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem hasDigest_app (k : Nat) (l m : List Nat) : hasDigest k (l ++ m) = (hasDigest k l || hasDigest k m) := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasDigest_iff] | grind (splits := 20) [NoDupNat, hasDigest_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasDigest_iff] | grind (splits := 20) [NoDupNat, hasDigest_iff, Option.isSome]
theorem hasDigest_gx (d : Nat) (l : List Nat) : hasDigest d l = true ↔ ∃ x ∈ l, (x == d) := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem hasDigest_app_or (d : Nat) (l m : List Nat) : hasDigest d (l ++ m) = (hasDigest d l || hasDigest d m) := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--auto

theorem step_ok (s : LoadPinState) (op : LoadPinOp) (h : ValidLoadPin s) : ValidLoadPin (stepLoadPin s op) := by
  simp only [ValidLoadPin] at h
  cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLoadPin]); (repeat' apply And.intro) <;> first | omega | grind [ValidLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or] | grind (splits := 20) [ValidLoadPin, Option.isSome, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or] | (simp_all; done) | ((cases hq0 : s.pinnedSb) <;> simp_all [Option.isSome] <;> grind [ValidLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]) | ((cases hq0 : s.pinnedSb) <;> grind [ValidLoadPin, Option.isSome, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]) | (simp_all [Option.isSome]; grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]) | grind (splits := 25) (ematch := 10) [ValidLoadPin, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]))
theorem run_ok (ops : List LoadPinOp) : ∀ s, ValidLoadPin s → ValidLoadPin (runLoadPin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initEnforce : Bool) : ValidLoadPin (initLoadPin initEnforce) := by
  first | (simp [ValidLoadPin, initLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; done) | grind [ValidLoadPin, initLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or] | (simp [ValidLoadPin, initLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; omega)
theorem reach_ok (initEnforce : Bool) (ops : List LoadPinOp) : ValidLoadPin (runLoadPin (initLoadPin initEnforce) ops) := run_ok ops _ (init_ok initEnforce)
grind_pattern reach_ok => runLoadPin (initLoadPin initEnforce) ops

theorem az1s (sz : LoadPinState) (op : LoadPinOp) (h : (sz.enforce = true)) : (((stepLoadPin sz op).enforce = true)) ∧ ((stepLoadPin sz op).enforce = true) := by
  cases op <;> simp only [stepLoadPin] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
theorem az1 (opsz : List LoadPinOp) : ∀ sz : LoadPinState, ((sz.enforce = true)) → (runLoadPin sz opsz).enforce = true := by
  induction opsz with
  | nil => intro sz h; simp only [runLoadPin] at * <;> first | (simp_all; done) | omega | grind | grind [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az1s  sz op h
    have h2 := ih (stepLoadPin sz op) h1.1
    have h3 := h1.2
    simp only [runLoadPin] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az1s
--nohint az1
theorem az6s (sbz : Nat) (sz : LoadPinState) (op : LoadPinOp) (h : (sz.pinnedSb = some sbz)) : (((stepLoadPin sz op).pinnedSb = some sbz)) ∧ ((stepLoadPin sz op).pinnedSb = some sbz) := by
  cases op <;> simp only [stepLoadPin] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
theorem az6 (sbz : Nat) (opsz : List LoadPinOp) : ∀ sz : LoadPinState, ((sz.pinnedSb = some sbz)) → (runLoadPin sz opsz).pinnedSb = some sbz := by
  induction opsz with
  | nil => intro sz h; simp only [runLoadPin] at * <;> first | (simp_all; done) | omega | grind | grind [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az6s sbz sz op h
    have h2 := ih (stepLoadPin sz op) h1.1
    have h3 := h1.2
    simp only [runLoadPin] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az6s
--nohint az6

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLoadPin, initLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; done) | grind [ValidLoadPin, initLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or] | (simp [ValidLoadPin, initLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, isTrustedDigest, NoDupNat, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or])
  · (simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; done)
  · (simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; done)
  · (simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; done)
  · (simp_all [hasDigest, isTrustedDigest, NoDupNat, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, hasDigest_f, hasDigest_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasDigest_gx, hasDigest_app_or]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
