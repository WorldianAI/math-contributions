/-
  AutoPrize (autoprize.org), problem linux-security-loadpin-root-sb-verity-fsm
  Accepted 2026-12-30, proof id 59497, first solver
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
theorem AllDigestsPos_mem (l : List Nat) (e : Nat) (h : AllDigestsPos l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllDigestsPos] | grind (splits := 20) [AllDigestsPos, Option.isSome]
theorem AllDigestsPos_append (l m : List Nat) : AllDigestsPos (l ++ m) ↔ AllDigestsPos l ∧ AllDigestsPos m := by
  induction l <;> first | grind [AllDigestsPos] | grind (splits := 20) [AllDigestsPos, Option.isSome]
theorem UniqueDigests_append (l : List Nat) (a : Nat) (h : UniqueDigests l) (h2 : a ∉ l) : UniqueDigests (l ++ [a]) := by
  induction l <;> first | grind [UniqueDigests, hasDigest_iff] | grind (splits := 20) [UniqueDigests, hasDigest_iff, Option.isSome]
theorem UniqueDigests_app (l : List Nat) (m : List Nat) (h : UniqueDigests (l ++ m)) : UniqueDigests l := by
  induction l <;> first | grind [UniqueDigests] | grind (splits := 20) [UniqueDigests, Option.isSome]
theorem AllDigestsPos_cat (l m : List Nat) : AllDigestsPos (l ++ m) ↔ AllDigestsPos l ∧ AllDigestsPos m := by
  induction l <;> first | grind [AllDigestsPos] | grind (splits := 20) [AllDigestsPos, Option.isSome]
theorem UniqueDigests_cat (l m : List Nat) : UniqueDigests (l ++ m) ↔ UniqueDigests l ∧ UniqueDigests m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [UniqueDigests, hasDigest_iff] | grind (splits := 20) [UniqueDigests, hasDigest_iff, Option.isSome]
theorem hasDigest_app_or (d : Nat) (l m : List Nat) : hasDigest d (l ++ m) = (hasDigest d l || hasDigest d m) := by
  induction l <;> first | grind [hasDigest] | grind (splits := 20) [hasDigest, Option.isSome]
theorem step_ok (s : LoadPinState) (op : LoadPinOp) (h : ValidLoadPin s) : ValidLoadPin (stepLoadPin s op) := by
  simp only [ValidLoadPin] at h
  cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLoadPin]); (repeat' apply And.intro) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or] | grind (splits := 20) [ValidLoadPin, Option.isSome, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or] | (simp_all; done) | (simp_all [Option.isSome]; grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])))
theorem run_ok (ops : List LoadPinOp) : ∀ s, ValidLoadPin s → ValidLoadPin (runLoadPin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (en : Bool) (md : Nat) : ValidLoadPin (initLoadPin en md) := by
  first | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]; done) | grind [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or] | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]; omega)
theorem reach_ok (en : Bool) (md : Nat) (ops : List LoadPinOp) : ValidLoadPin (runLoadPin (initLoadPin en md) ops) := run_ok ops _ (init_ok en md)
grind_pattern reach_ok => runLoadPin (initLoadPin en md) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]; done) | grind [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or] | (simp [ValidLoadPin, initLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | rfl | grind [hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]))
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or])
  · (simp_all [hasDigest, AllDigestsPos, UniqueDigests, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]; done)
  · (simp_all [hasDigest, AllDigestsPos, UniqueDigests, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]; done)
  · grind [ValidLoadPin, stepLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]
  · grind [ValidLoadPin, stepLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]
  · grind [ValidLoadPin, stepLoadPin, hasDigest, AllDigestsPos, UniqueDigests, hasDigest_iff, AllDigestsPos_mem, AllDigestsPos_append, UniqueDigests_append, UniqueDigests_app, AllDigestsPos_cat, UniqueDigests_cat, hasDigest_app_or]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
