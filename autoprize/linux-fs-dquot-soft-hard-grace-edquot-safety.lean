/-
  AutoPrize (autoprize.org), problem linux-fs-dquot-soft-hard-grace-edquot-safety
  Accepted 2026-12-31, proof id 59870, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDquot_mem (k : Nat) (l : List Dquot) (e : Dquot) (h : findDquot k l = some e) : e ∈ l ∧ e.uid = k := by
  induction l <;> first | grind [findDquot] | grind (splits := 20) [findDquot, Option.isSome]
theorem findDquot_none (k : Nat) (l : List Dquot) (h : findDquot k l = none) : ∀ e ∈ l, e.uid ≠ k := by
  induction l <;> first | grind [findDquot] | grind (splits := 20) [findDquot, Option.isSome]
theorem findDquot_isNone (k : Nat) (l : List Dquot) (h : (findDquot k l).isSome = false) : findDquot k l = none := by
  induction l <;> first | grind [findDquot, Option.isSome] | grind (splits := 20) [findDquot, Option.isSome, Option.isSome]
theorem findDquot_uniq (l : List Dquot) (e : Dquot) (hn : NoDupUids l) (h : e ∈ l) : findDquot e.uid l = some e := by
  induction l <;> first | grind [findDquot, NoDupUids] | grind (splits := 20) [findDquot, NoDupUids, Option.isSome]
theorem updDquot_mem (k : Nat) (fn : Dquot → Dquot) (l : List Dquot) (x : Dquot) (h : x ∈ updDquot k fn l) : x ∈ l ∨ ∃ e, findDquot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDquot, updDquot] | grind (splits := 20) [findDquot, updDquot, Option.isSome]
theorem updDquot_same (k : Nat) (fn : Dquot → Dquot) (l : List Dquot) (hf : ∀ e, (fn e).uid = e.uid) : findDquot k (updDquot k fn l) = (findDquot k l).map fn := by
  induction l <;> first | grind [findDquot, updDquot] | grind (splits := 20) [findDquot, updDquot, Option.isSome]
theorem updDquot_other (k j : Nat) (fn : Dquot → Dquot) (l : List Dquot) (hf : ∀ e, (fn e).uid = e.uid) (h : j ≠ k) : findDquot j (updDquot k fn l) = findDquot j l := by
  induction l <;> first | grind [findDquot, updDquot] | grind (splits := 20) [findDquot, updDquot, Option.isSome]
theorem updDquot_memk (k : Nat) (fn : Dquot → Dquot) (l : List Dquot) (x : Dquot) (hf : ∀ e, (fn e).uid = e.uid) (hn : NoDupUids l) (h : x ∈ updDquot k fn l) : (x ∈ l ∧ x.uid ≠ k) ∨ ∃ e, findDquot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDquot, updDquot, NoDupUids, updDquot_mem, findDquot_mem] | grind (splits := 20) [findDquot, updDquot, NoDupUids, updDquot_mem, findDquot_mem, Option.isSome]
theorem sumSpace_updDquot (k : Nat) (fn : Dquot → Dquot) (l : List Dquot) (e : Dquot) (h : findDquot k l = some e) : sumSpace (updDquot k fn l) + (e.curSpace) = sumSpace l + ((fn e).curSpace) := by
  induction l <;> first | grind [findDquot, updDquot, sumSpace] | grind (splits := 20) [findDquot, updDquot, sumSpace, Option.isSome]
theorem sumSpace_findDquot_le (k : Nat) (l : List Dquot) (e : Dquot) (h : findDquot k l = some e) : (e.curSpace) ≤ sumSpace l := by
  induction l <;> first | grind [findDquot, sumSpace] | grind (splits := 20) [findDquot, sumSpace, Option.isSome]
theorem updDquot_length (k : Nat) (fn : Dquot → Dquot) (l : List Dquot) : (updDquot k fn l).length = l.length := by
  induction l <;> first | grind [updDquot] | grind (splits := 20) [updDquot, Option.isSome]
theorem NoDupUids_updDquot (k : Nat) (fn : Dquot → Dquot) (l : List Dquot) (hf : ∀ e, (fn e).uid = e.uid) (h : NoDupUids l) : NoDupUids (updDquot k fn l) := by
  induction l <;> first | grind [updDquot, NoDupUids, findDquot_mem, updDquot_mem] | grind (splits := 20) [updDquot, NoDupUids, findDquot_mem, updDquot_mem, Option.isSome]
theorem sumSpace_append (l m : List Dquot) : sumSpace (l ++ m) = sumSpace l + sumSpace m := by
  induction l <;> first | grind [sumSpace] | grind (splits := 20) [sumSpace, Option.isSome]
theorem NoDupUids_append (l : List Dquot) (a : Dquot) (h : NoDupUids l) (h2 : ∀ x ∈ l, x.uid ≠ a.uid) : NoDupUids (l ++ [a]) := by
  induction l <;> first | grind [NoDupUids] | grind (splits := 20) [NoDupUids, Option.isSome]
theorem NoDupUids_cat_uid (l m : List Dquot) : NoDupUids (l ++ m) ↔ NoDupUids l ∧ NoDupUids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.uid ≠ y.uid := by
  induction l <;> first | grind [NoDupUids] | grind (splits := 20) [NoDupUids, Option.isSome]
theorem findDquot_gs (uid : Nat) (l : List Dquot) (x : Dquot) (h : findDquot uid l = some x) : x ∈ l ∧ (x.uid == uid) := by
  induction l <;> first | grind [findDquot] | grind (splits := 20) [findDquot, Option.isSome]
theorem findDquot_gn (uid : Nat) (l : List Dquot) (h : findDquot uid l = none) : ∀ x ∈ l, ¬(x.uid == uid) := by
  induction l <;> first | grind [findDquot] | grind (splits := 20) [findDquot, Option.isSome]
theorem sumSpace_app_add  (l m : List Dquot) : sumSpace  (l ++ m) = sumSpace  l + sumSpace  m := by
  induction l <;> first | grind [sumSpace] | grind (splits := 20) [sumSpace, Option.isSome]
theorem NoDupUids_n_hh (l : List Dquot) : (NoDupUids l) ↔ (l.map (·.uid)).Nodup := by
  induction l with
  | nil => simp [NoDupUids]
  | cons a0 t ih => simp only [NoDupUids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupUids_ap_id (a : Dquot) (l : List Dquot) (h : NoDupUids l) (h2 : ∀ x ∈ l, x.uid ≠ a.uid) : NoDupUids (l ++ [a]) := by
  rw [NoDupUids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updDquot_uid_s_hh (uid : Nat) (fn : Dquot → Dquot) (l : List Dquot) (hf_fn : ∀ x, (fn x).uid = x.uid) : ((updDquot uid fn l).map (·.uid)).Sublist (l.map (·.uid)) := by
  induction l with
  | nil => simp [updDquot]
  | cons a0 t ih =>
    simp only [updDquot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupUids_updDquot_id (uid : Nat) (fn : Dquot → Dquot) (l : List Dquot) (hf_fn : ∀ x, (fn x).uid = x.uid) (h : NoDupUids l) : NoDupUids (updDquot uid fn l) := by
  rw [NoDupUids_n_hh] at h ⊢; exact h.sublist (updDquot_uid_s_hh uid fn l hf_fn)
theorem sumSpace_findDquot_fle  (k0 : Nat) (l0 : List Dquot) (e0 : Dquot) (h : findDquot k0 l0 = some e0) : e0.curSpace ≤ sumSpace l0 := by
  induction l0 with
  | nil => simp [findDquot] at h
  | cons a0 t0 ih =>
    simp only [findDquot] at h; split at h
    · cases h; simp only [sumSpace]; omega
    · have := ih h; simp only [sumSpace]; omega
theorem step_ok (s : QuotaState) (op : QuotaOp) (h : ValidQuota s) : ValidQuota (stepQuota s op) := by
  simp only [ValidQuota] at h
  cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQuota]); (repeat' apply And.intro) <;> first | omega | grind [ValidQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle] | ((try have q0 := sumSpace_findDquot_fle (h := by assumption) ..); first | omega | grind [ValidQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]) | grind (splits := 20) [ValidQuota, Option.isSome, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]) | ((skip) <;> grind [ValidQuota, Option.isSome, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]) | (simp_all [Option.isSome]; grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]) | grind (splits := 25) (ematch := 10) [ValidQuota, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]))
theorem run_ok (ops : List QuotaOp) : ∀ s, ValidQuota s → ValidQuota (runQuota s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidQuota (initQuota ) := by
  first | (simp [ValidQuota, initQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]; done) | grind [ValidQuota, initQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle] | (simp [ValidQuota, initQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]; omega)
theorem reach_ok  (ops : List QuotaOp) : ValidQuota (runQuota (initQuota ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runQuota (initQuota ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQuota, initQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]; done) | grind [ValidQuota, initQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle] | (simp [ValidQuota, initQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]; omega))
  · grind [ValidQuota, stepQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]
  · grind [ValidQuota, stepQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]
  · grind [ValidQuota, stepQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]
  · grind [ValidQuota, stepQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]
  · grind [ValidQuota, stepQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]
  · grind [ValidQuota, stepQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]
  · grind [ValidQuota, stepQuota, findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQuota]) <;> (repeat' split) <;> first | rfl | grind [findDquot, updDquot, sumSpace, NoDupUids, findDquot_mem, findDquot_none, findDquot_isNone, findDquot_uniq, updDquot_mem, updDquot_same, updDquot_other, updDquot_memk, sumSpace_updDquot, sumSpace_findDquot_le, updDquot_length, NoDupUids_updDquot, sumSpace_append, NoDupUids_append, NoDupUids_cat_uid, findDquot_gs, findDquot_gn, sumSpace_app_add, NoDupUids_ap_id, NoDupUids_updDquot_id, sumSpace_findDquot_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
