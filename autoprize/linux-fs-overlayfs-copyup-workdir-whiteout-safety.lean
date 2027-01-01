/-
  AutoPrize (autoprize.org), problem linux-fs-overlayfs-copyup-workdir-whiteout-safety
  Accepted 2026-12-31, proof id 59881, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findOvl_mem (k : Nat) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : e ∈ l ∧ e.entryId = k := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem findOvl_none (k : Nat) (l : List OvlEntry) (h : findOvl k l = none) : ∀ e ∈ l, e.entryId ≠ k := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem findOvl_isNone (k : Nat) (l : List OvlEntry) (h : (findOvl k l).isSome = false) : findOvl k l = none := by
  induction l <;> first | grind [findOvl, Option.isSome] | grind (splits := 20) [findOvl, Option.isSome, Option.isSome]
theorem findOvl_uniq (l : List OvlEntry) (e : OvlEntry) (hn : NoDupOvlIds l) (h : e ∈ l) : findOvl e.entryId l = some e := by
  induction l <;> first | grind [findOvl, NoDupOvlIds] | grind (splits := 20) [findOvl, NoDupOvlIds, Option.isSome]
theorem updOvl_mem (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (x : OvlEntry) (h : x ∈ updOvl k fn l) : x ∈ l ∨ ∃ e, findOvl k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findOvl, updOvl] | grind (splits := 20) [findOvl, updOvl, Option.isSome]
theorem updOvl_same (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) : findOvl k (updOvl k fn l) = (findOvl k l).map fn := by
  induction l <;> first | grind [findOvl, updOvl] | grind (splits := 20) [findOvl, updOvl, Option.isSome]
theorem updOvl_other (k j : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) (h : j ≠ k) : findOvl j (updOvl k fn l) = findOvl j l := by
  induction l <;> first | grind [findOvl, updOvl] | grind (splits := 20) [findOvl, updOvl, Option.isSome]
theorem updOvl_memk (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (x : OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) (hn : NoDupOvlIds l) (h : x ∈ updOvl k fn l) : (x ∈ l ∧ x.entryId ≠ k) ∨ ∃ e, findOvl k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findOvl, updOvl, NoDupOvlIds, updOvl_mem, findOvl_mem] | grind (splits := 20) [findOvl, updOvl, NoDupOvlIds, updOvl_mem, findOvl_mem, Option.isSome]
theorem updOvl_length (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) : (updOvl k fn l).length = l.length := by
  induction l <;> first | grind [updOvl] | grind (splits := 20) [updOvl, Option.isSome]
theorem NoDupOvlIds_updOvl (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf : ∀ e, (fn e).entryId = e.entryId) (h : NoDupOvlIds l) : NoDupOvlIds (updOvl k fn l) := by
  induction l <;> first | grind [updOvl, NoDupOvlIds, findOvl_mem, updOvl_mem] | grind (splits := 20) [updOvl, NoDupOvlIds, findOvl_mem, updOvl_mem, Option.isSome]
theorem NoDupOvlIds_append (l : List OvlEntry) (a : OvlEntry) (h : NoDupOvlIds l) (h2 : ∀ x ∈ l, x.entryId ≠ a.entryId) : NoDupOvlIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupOvlIds] | grind (splits := 20) [NoDupOvlIds, Option.isSome]
theorem NoDupOvlIds_cat_entryId (l m : List OvlEntry) : NoDupOvlIds (l ++ m) ↔ NoDupOvlIds l ∧ NoDupOvlIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.entryId ≠ y.entryId := by
  induction l <;> first | grind [NoDupOvlIds] | grind (splits := 20) [NoDupOvlIds, Option.isSome]
theorem findOvl_gs (eid : Nat) (l : List OvlEntry) (x : OvlEntry) (h : findOvl eid l = some x) : x ∈ l ∧ (x.entryId == eid) := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem findOvl_gn (eid : Nat) (l : List OvlEntry) (h : findOvl eid l = none) : ∀ x ∈ l, ¬(x.entryId == eid) := by
  induction l <;> first | grind [findOvl] | grind (splits := 20) [findOvl, Option.isSome]
theorem countOvl_app_add (st : OvlState) (l m : List OvlEntry) : countOvl st (l ++ m) = countOvl st l + countOvl st m := by
  induction l <;> first | grind [countOvl] | grind (splits := 20) [countOvl, Option.isSome]
theorem countOvl_updOvl (st : OvlState) (k : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : countOvl st (updOvl k fn l) + ((if e.state == st then 1 else 0)) = countOvl st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findOvl, updOvl, countOvl] | grind (splits := 20) [findOvl, updOvl, countOvl, Option.isSome]
theorem countOvl_findOvl_ge (st : OvlState) (k : Nat) (l : List OvlEntry) (e : OvlEntry) (h : findOvl k l = some e) : ((if e.state == st then 1 else 0)) ≤ countOvl st l := by
  induction l <;> first | grind [findOvl, countOvl] | grind (splits := 20) [findOvl, countOvl, Option.isSome]
theorem NoDupOvlIds_n_hh (l : List OvlEntry) : (NoDupOvlIds l) ↔ (l.map (·.entryId)).Nodup := by
  induction l with
  | nil => simp [NoDupOvlIds]
  | cons a0 t ih => simp only [NoDupOvlIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupOvlIds_ap_id (a : OvlEntry) (l : List OvlEntry) (h : NoDupOvlIds l) (h2 : ∀ x ∈ l, x.entryId ≠ a.entryId) : NoDupOvlIds (l ++ [a]) := by
  rw [NoDupOvlIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updOvl_entryId_s_hh (eid : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf_fn : ∀ x, (fn x).entryId = x.entryId) : ((updOvl eid fn l).map (·.entryId)).Sublist (l.map (·.entryId)) := by
  induction l with
  | nil => simp [updOvl]
  | cons a0 t ih =>
    simp only [updOvl, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOvlIds_updOvl_id (eid : Nat) (fn : OvlEntry → OvlEntry) (l : List OvlEntry) (hf_fn : ∀ x, (fn x).entryId = x.entryId) (h : NoDupOvlIds l) : NoDupOvlIds (updOvl eid fn l) := by
  rw [NoDupOvlIds_n_hh] at h ⊢; exact h.sublist (updOvl_entryId_s_hh eid fn l hf_fn)
theorem countOvl_findOvl_fle (st : OvlState) (k0 : Nat) (l0 : List OvlEntry) (e0 : OvlEntry) (h : findOvl k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countOvl st l0 := by
  induction l0 with
  | nil => simp [findOvl] at h
  | cons a0 t0 ih =>
    simp only [findOvl] at h; split at h
    · cases h; simp only [countOvl]; omega
    · have := ih h; simp only [countOvl]; omega
theorem step_ok (s : OvlMountState) (op : OvlOp) (h : ValidOvl s) : ValidOvl (stepOvl s op) := by
  simp only [ValidOvl] at h
  cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidOvl]); (repeat' apply And.intro) <;> first | omega | grind [ValidOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle] | ((try have q0 := countOvl_findOvl_fle (h := by assumption) ..); first | omega | grind [ValidOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]) | grind (splits := 20) [ValidOvl, Option.isSome, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle, cases OvlState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle, cases OvlState]) | ((skip) <;> grind [ValidOvl, Option.isSome, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle, cases OvlState]) | (simp_all [Option.isSome]; grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]) | grind (splits := 25) (ematch := 10) [ValidOvl, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle, cases OvlState]))
theorem run_ok (ops : List OvlOp) : ∀ s, ValidOvl s → ValidOvl (runOvl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidOvl (initOvl ) := by
  first | (simp [ValidOvl, initOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; done) | grind [ValidOvl, initOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle] | (simp [ValidOvl, initOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; omega)
theorem reach_ok  (ops : List OvlOp) : ValidOvl (runOvl (initOvl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runOvl (initOvl ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidOvl, initOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; done) | grind [ValidOvl, initOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle] | (simp [ValidOvl, initOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; omega))
  · grind [ValidOvl, stepOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]
  · grind [ValidOvl, stepOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]
  · grind [ValidOvl, stepOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]
  · (simp_all [findOvl, updOvl, countOvl, initOvl, stepOvl, runOvl, NoDupOvlIds, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, countOvl, initOvl, stepOvl, runOvl, NoDupOvlIds, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, countOvl, initOvl, stepOvl, runOvl, NoDupOvlIds, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; done)
  · grind [ValidOvl, stepOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]
  · grind [ValidOvl, stepOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]
  · grind [ValidOvl, stepOvl, findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]
  · (simp_all [findOvl, updOvl, countOvl, initOvl, stepOvl, runOvl, NoDupOvlIds, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; done)
  · (simp_all [findOvl, updOvl, countOvl, initOvl, stepOvl, runOvl, NoDupOvlIds, ValidOvl, ovlWitnessTrace, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepOvl]) <;> (repeat' split) <;> first | rfl | grind [findOvl, updOvl, countOvl, NoDupOvlIds, findOvl_mem, findOvl_none, findOvl_isNone, findOvl_uniq, updOvl_mem, updOvl_same, updOvl_other, updOvl_memk, updOvl_length, NoDupOvlIds_updOvl, NoDupOvlIds_append, NoDupOvlIds_cat_entryId, findOvl_gs, findOvl_gn, countOvl_app_add, countOvl_updOvl, countOvl_findOvl_ge, NoDupOvlIds_ap_id, NoDupOvlIds_updOvl_id, countOvl_findOvl_fle]))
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
