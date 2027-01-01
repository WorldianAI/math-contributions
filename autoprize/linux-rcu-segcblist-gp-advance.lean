/-
  AutoPrize (autoprize.org), problem linux-rcu-segcblist-gp-advance
  Accepted 2026-12-30, proof id 59568, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem step_ok (s : SegCblistState) (op : SegCbOp) (h : ValidSegCblist s) : ValidSegCblist (stepSegCb s op) := by
  simp only [ValidSegCblist] at h
  cases op <;> (try simp only [stepSegCb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSegCblist]); (repeat' apply And.intro) <;> first | omega | grind [ValidSegCblist, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or] | grind (splits := 20) [ValidSegCblist, Option.isSome, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or] | (simp_all; done) | (simp_all [Option.isSome]; grind [NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or])))
theorem run_ok (ops : List SegCbOp) : ∀ s, ValidSegCblist s → ValidSegCblist (runSegCb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSegCblist (initSegCb ) := by
  first | (simp [ValidSegCblist, initSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]; done) | grind [ValidSegCblist, initSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or] | (simp [ValidSegCblist, initSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]; omega)
theorem reach_ok  (ops : List SegCbOp) : ValidSegCblist (runSegCb (initSegCb ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSegCb (initSegCb ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSegCblist, initSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]; done) | grind [ValidSegCblist, initSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or] | (simp [ValidSegCblist, initSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]; omega))
  · grind [ValidSegCblist, stepSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]
  · grind [ValidSegCblist, stepSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]
  · grind [ValidSegCblist, stepSegCb, NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSegCb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSegCb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSegCb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSegCb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSegCb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSegCb]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, allCbs, memNat_iff, NoDupNat_append, NoDupNat_app, NoDupNat_cat, memNat_app_or]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
