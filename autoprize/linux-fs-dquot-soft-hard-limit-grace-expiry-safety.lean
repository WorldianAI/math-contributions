/-
  AutoPrize (autoprize.org), problem linux-fs-dquot-soft-hard-limit-grace-expiry-safety
  Accepted 2026-12-30, proof id 59562, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDquot_mem (k : Nat) (l : List DquotEntry) (e : DquotEntry) (h : findDquot k l = some e) : e ∈ l ∧ e.uid = k := by
  induction l <;> first | grind [findDquot] | grind (splits := 20) [findDquot, Option.isSome]
theorem findDquot_none (k : Nat) (l : List DquotEntry) (h : findDquot k l = none) : ∀ e ∈ l, e.uid ≠ k := by
  induction l <;> first | grind [findDquot] | grind (splits := 20) [findDquot, Option.isSome]
theorem findDquot_isNone (k : Nat) (l : List DquotEntry) (h : (findDquot k l).isSome = false) : findDquot k l = none := by
  induction l <;> first | grind [findDquot, Option.isSome] | grind (splits := 20) [findDquot, Option.isSome, Option.isSome]
theorem findDquot_uniq (l : List DquotEntry) (e : DquotEntry) (hn : NoDupUids l) (h : e ∈ l) : findDquot e.uid l = some e := by
  induction l <;> first | grind [findDquot, NoDupUids] | grind (splits := 20) [findDquot, NoDupUids, Option.isSome]
theorem updDquot_mem (k : Nat) (fn : DquotEntry → DquotEntry) (l : List DquotEntry) (x : DquotEntry) (h : x ∈ updDquot k fn l) : x ∈ l ∨ ∃ e, findDquot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDquot, updDquot] | grind (splits := 20) [findDquot, updDquot, Option.isSome]
theorem updDquot_same (k : Nat) (fn : DquotEntry → DquotEntry) (l : List DquotEntry) (hf : ∀ e, (fn e).uid = e.uid) : findDquot k (updDquot k fn l) = (findDquot k l).map fn := by
  induction l <;> first | grind [findDquot, updDquot] | grind (splits := 20) [findDquot, updDquot, Option.isSome]
theorem updDquot_other (k j : Nat) (fn : DquotEntry → DquotEntry) (l : List DquotEntry) (hf : ∀ e, (fn e).uid = e.uid) (h : j ≠ k) : findDquot j (updDquot k fn l) = findDquot j l := by
  induction l <;> first | grind [findDquot, updDquot] | grind (splits := 20) [findDquot, updDquot, Option.isSome]
theorem updDquot_memk (k : Nat) (fn : DquotEntry → DquotEntry) (l : List DquotEntry) (x : DquotEntry) (hf : ∀ e, (fn e).uid = e.uid) (hn : NoDupUids l) (h : x ∈ updDquot k fn l) : (x ∈ l ∧ x.uid ≠ k) ∨ ∃ e, findDquot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDquot, updDquot, NoDupUids, updDquot_mem, findDquot_mem] | grind (splits := 20) [findDquot, updDquot, NoDupUids, updDquot_mem, findDquot_mem, Option.isSome]
theorem sumBlocks_updDquot (k : Nat) (fn : DquotEntry → DquotEntry) (l : List DquotEntry) (e : DquotEntry) (h : findDquot k l = some e) : sumBlocks (updDquot k fn l) + (e.curBlocks) = sumBlocks l + ((fn e).curBlocks) := by
  induction l <;> first | grind [findDquot, updDquot, sumBlocks] | grind (splits := 20) [findDquot, updDquot, sumBlocks, Option.isSome]
theorem sumBlocks_findDquot_le (k : Nat) (l : List DquotEntry) (e : DquotEntry) (h : findDquot k l = some e) : (e.curBlocks) ≤ sumBlocks l := by
  induction l <;> first | grind [findDquot, sumBlocks] | grind (splits := 20) [findDquot, sumBlocks, Option.isSome]
theorem updDquot_length (k : Nat) (fn : DquotEntry → DquotEntry) (l : List DquotEntry) : (updDquot k fn l).length = l.length := by
  induction l <;> first | grind [updDquot] | grind (splits := 20) [updDquot, Option.isSome]
theorem NoDupUids_updDquot (k : Nat) (fn : DquotEntry → DquotEntry) (l : List DquotEntry) (hf : ∀ e, (fn e).uid = e.uid) (h : NoDupUids l) : NoDupUids (updDquot k fn l) := by
  induction l <;> first | grind [updDquot, NoDupUids, findDquot_mem, updDquot_mem] | grind (splits := 20) [updDquot, NoDupUids, findDquot_mem, updDquot_mem, Option.isSome]
theorem sumBlocks_append (l m : List DquotEntry) : sumBlocks (l ++ m) = sumBlocks l + sumBlocks m := by
  induction l <;> first | grind [sumBlocks] | grind (splits := 20) [sumBlocks, Option.isSome]
theorem NoDupUids_append (l : List DquotEntry) (a : DquotEntry) (h : NoDupUids l) (h2 : ∀ x ∈ l, x.uid ≠ a.uid) : NoDupUids (l ++ [a]) := by
  induction l <;> first | grind [NoDupUids] | grind (splits := 20) [NoDupUids, Option.isSome]
theorem NoDupUids_cat_uid (l m : List DquotEntry) : NoDupUids (l ++ m) ↔ NoDupUids l ∧ NoDupUids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.uid ≠ y.uid := by
  induction l <;> first | grind [NoDupUids] | grind (splits := 20) [NoDupUids, Option.isSome]
theorem sumBlocks_app_add  (l m : List DquotEntry) : sumBlocks  (l ++ m) = sumBlocks  l + sumBlocks  m := by
  induction l <;> first | grind [sumBlocks] | grind (splits := 20) [sumBlocks, Option.isSome]
theorem step_ok (s : DquotState) (op : DquotOp) (h : ValidDquot s) : ValidDquot (stepDquot s op) := by
  simp only [ValidDquot] at h
  cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDquot]); (repeat' apply And.intro) <;> first | omega | grind [ValidDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add] | grind (splits := 20) [ValidDquot, Option.isSome, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add])))
theorem run_ok (ops : List DquotOp) : ∀ s, ValidDquot s → ValidDquot (runDquot s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDquot (initDquot ) := by
  first | (simp [ValidDquot, initDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]; done) | grind [ValidDquot, initDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add] | (simp [ValidDquot, initDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]; omega)
theorem reach_ok  (ops : List DquotOp) : ValidDquot (runDquot (initDquot ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDquot (initDquot ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDquot, initDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]; done) | grind [ValidDquot, initDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add] | (simp [ValidDquot, initDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]; omega))
  · grind [ValidDquot, stepDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]
  · grind [ValidDquot, stepDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]
  · grind [ValidDquot, stepDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]
  · grind [ValidDquot, stepDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]
  · grind [ValidDquot, stepDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]
  · grind [ValidDquot, stepDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]
  · grind [ValidDquot, stepDquot, findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDquot]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumBlocks, graceExpired, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumBlocks_updDquot, sumBlocks_findDquot_le, updDquot_length, NoDupUids_updDquot, sumBlocks_append, NoDupUids_append, NoDupUids_cat_uid, sumBlocks_app_add]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
