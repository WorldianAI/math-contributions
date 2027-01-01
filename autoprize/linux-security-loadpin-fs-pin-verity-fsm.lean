/-
  AutoPrize (autoprize.org), problem linux-security-loadpin-fs-pin-verity-fsm
  Accepted 2026-12-31, proof id 59707, first solver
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
theorem AllDigestsPos_mem (l : List Nat) (e : Nat) (h : AllDigestsPos l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllDigestsPos] | grind (splits := 20) [AllDigestsPos, Option.isSome]
theorem AllDigestsPos_append (l m : List Nat) : AllDigestsPos (l ++ m) ↔ AllDigestsPos l ∧ AllDigestsPos m := by
  induction l <;> first | grind [AllDigestsPos] | grind (splits := 20) [AllDigestsPos, Option.isSome]
theorem NoDupDigest_append (l : List Nat) (a : Nat) (h : NoDupDigest l) (h2 : a ∉ l) : NoDupDigest (l ++ [a]) := by
  induction l <;> first | grind [NoDupDigest, hasDigest_iff] | grind (splits := 20) [NoDupDigest, hasDigest_iff, Option.isSome]
theorem NoDupDigest_app (l : List Nat) (m : List Nat) (h : NoDupDigest (l ++ m)) : NoDupDigest l := by
  induction l <;> first | grind [NoDupDigest] | grind (splits := 20) [NoDupDigest, Option.isSome]
theorem AllDigestsPos_cat (l m : List Nat) : AllDigestsPos (l ++ m) ↔ AllDigestsPos l ∧ AllDigestsPos m := by
  induction l <;> first | grind [AllDigestsPos] | grind (splits := 20) [AllDigestsPos, Option.isSome]
theorem NoDupDigest_cat (l m : List Nat) : NoDupDigest (l ++ m) ↔ NoDupDigest l ∧ NoDupDigest m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupDigest, hasDigest_iff] | grind (splits := 20) [NoDupDigest, hasDigest_iff, Option.isSome]
theorem hasDigest_gx (d : Nat) (l : List Nat) : hasDigest d l = true ↔ ∃ x ∈ l, (x == d) := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem AllDigestsPos_gp  (l : List Nat) (x : Nat) (h : AllDigestsPos l) (hm : x ∈ l) : (0 < x) := by
  induction l <;> first | grind [AllDigestsPos] | grind (splits := 20) [AllDigestsPos, Option.isSome]
theorem hasDigest_app_or (d : Nat) (l m : List Nat) : hasDigest d (l ++ m) = (hasDigest d l || hasDigest d m) := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem fz1 (s : LoadPinState) (op : LoadPinOp) (h : s.digestListSealed = true) : (stepLoadPin s op).digestListSealed = true ∧ (stepLoadPin s op).trustedDigests = s.trustedDigests := by
  cases op <;> simp only [stepLoadPin] <;> (repeat' split) <;> simp_all
theorem fzr (ops : List LoadPinOp) : ∀ s : LoadPinState, s.digestListSealed = true → (runLoadPin s ops).trustedDigests = s.trustedDigests := by
  induction ops with
  | nil => intro s h; rfl
  | cons a t ih => intro s h; exact (ih _ (fz1 s a h).1).trans (fz1 s a h).2
--nohint fz1
--nohint fzr

theorem step_ok (s : LoadPinState) (op : LoadPinOp) (h : ValidLoadPin s) : ValidLoadPin (stepLoadPin s op) := by
  simp only [ValidLoadPin] at h
  cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLoadPin]); (repeat' apply And.intro) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or] | grind (splits := 20) [ValidLoadPin, Option.isSome, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or] | (simp_all; done) | ((cases hq0 : s.pinnedRoot) <;> simp_all [Option.isSome] <;> grind [ValidLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]) | ((cases hq0 : s.pinnedRoot) <;> grind [ValidLoadPin, Option.isSome, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]) | (simp_all [Option.isSome]; grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]) | grind (splits := 25) (ematch := 10) [ValidLoadPin, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]))
theorem run_ok (ops : List LoadPinOp) : ∀ s, ValidLoadPin s → ValidLoadPin (runLoadPin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (enf : Bool) : ValidLoadPin (initLoadPin enf) := by
  first | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]; done) | grind [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or] | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]; omega)
theorem reach_ok (enf : Bool) (ops : List LoadPinOp) : ValidLoadPin (runLoadPin (initLoadPin enf) ops) := run_ok ops _ (init_ok enf)
grind_pattern reach_ok => runLoadPin (initLoadPin enf) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]; done) | grind [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or] | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]; omega))
  · (rename_i s x ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]))
  · grind [ValidLoadPin, stepLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]
  · grind [ValidLoadPin, stepLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]
  · grind [ValidLoadPin, stepLoadPin, hasDigest, AllDigestsPos, NoDupDigest, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]
  · (simp_all [hasDigest, AllDigestsPos, NoDupDigest, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]; done)
  · (simp_all [hasDigest, AllDigestsPos, NoDupDigest, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, hasDigest_f, hasDigest_app, AllDigestsPos_mem, AllDigestsPos_append, NoDupDigest_append, NoDupDigest_app, AllDigestsPos_cat, NoDupDigest_cat, hasDigest_gx, AllDigestsPos_gp, hasDigest_app_or]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
