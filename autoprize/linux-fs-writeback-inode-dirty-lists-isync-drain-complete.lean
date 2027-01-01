/-
  AutoPrize (autoprize.org), problem linux-fs-writeback-inode-dirty-lists-isync-drain-complete
  Accepted 2026-12-31, proof id 59762, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findInode_mem (k : Nat) (l : List WbInode) (e : WbInode) (h : findInode k l = some e) : e ∈ l ∧ e.inoId = k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_none (k : Nat) (l : List WbInode) (h : findInode k l = none) : ∀ e ∈ l, e.inoId ≠ k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_isNone (k : Nat) (l : List WbInode) (h : (findInode k l).isSome = false) : findInode k l = none := by
  induction l <;> first | grind [findInode, Option.isSome] | grind (splits := 20) [findInode, Option.isSome, Option.isSome]
theorem findInode_uniq (l : List WbInode) (e : WbInode) (hn : NoDupInodes l) (h : e ∈ l) : findInode e.inoId l = some e := by
  induction l <;> first | grind [findInode, NoDupInodes] | grind (splits := 20) [findInode, NoDupInodes, Option.isSome]
theorem updInode_mem (k : Nat) (fn : WbInode → WbInode) (l : List WbInode) (x : WbInode) (h : x ∈ updInode k fn l) : x ∈ l ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_same (k : Nat) (fn : WbInode → WbInode) (l : List WbInode) (hf : ∀ e, (fn e).inoId = e.inoId) : findInode k (updInode k fn l) = (findInode k l).map fn := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_other (k j : Nat) (fn : WbInode → WbInode) (l : List WbInode) (hf : ∀ e, (fn e).inoId = e.inoId) (h : j ≠ k) : findInode j (updInode k fn l) = findInode j l := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_memk (k : Nat) (fn : WbInode → WbInode) (l : List WbInode) (x : WbInode) (hf : ∀ e, (fn e).inoId = e.inoId) (hn : NoDupInodes l) (h : x ∈ updInode k fn l) : (x ∈ l ∧ x.inoId ≠ k) ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode, NoDupInodes, updInode_mem, findInode_mem] | grind (splits := 20) [findInode, updInode, NoDupInodes, updInode_mem, findInode_mem, Option.isSome]
theorem updInode_length (k : Nat) (fn : WbInode → WbInode) (l : List WbInode) : (updInode k fn l).length = l.length := by
  induction l <;> first | grind [updInode] | grind (splits := 20) [updInode, Option.isSome]
theorem NoDupInodes_updInode (k : Nat) (fn : WbInode → WbInode) (l : List WbInode) (hf : ∀ e, (fn e).inoId = e.inoId) (h : NoDupInodes l) : NoDupInodes (updInode k fn l) := by
  induction l <;> first | grind [updInode, NoDupInodes, findInode_mem, updInode_mem] | grind (splits := 20) [updInode, NoDupInodes, findInode_mem, updInode_mem, Option.isSome]
theorem NoDupInodes_append (l : List WbInode) (a : WbInode) (h : NoDupInodes l) (h2 : ∀ x ∈ l, x.inoId ≠ a.inoId) : NoDupInodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupInodes] | grind (splits := 20) [NoDupInodes, Option.isSome]
theorem NoDupInodes_cat_inoId (l m : List WbInode) : NoDupInodes (l ++ m) ↔ NoDupInodes l ∧ NoDupInodes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.inoId ≠ y.inoId := by
  induction l <;> first | grind [NoDupInodes] | grind (splits := 20) [NoDupInodes, Option.isSome]
theorem hasAnyOnList_ex_listPos (k : WbList) (l : List WbInode) : hasAnyOnList k l = true ↔ ∃ e ∈ l, e.listPos = k := by
  induction l <;> first | grind [hasAnyOnList] | grind (splits := 20) [hasAnyOnList, Option.isSome]
theorem findInode_gs (iid : Nat) (l : List WbInode) (x : WbInode) (h : findInode iid l = some x) : x ∈ l ∧ (x.inoId == iid) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (iid : Nat) (l : List WbInode) (h : findInode iid l = none) : ∀ x ∈ l, ¬(x.inoId == iid) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem hasAnyOnList_gx (pos : WbList) (l : List WbInode) : hasAnyOnList pos l = true ↔ ∃ x ∈ l, ((x.listPos == pos)) := by
  induction l <;> first | grind [hasAnyOnList] | grind (splits := 20) [hasAnyOnList, Option.isSome]
theorem hasAnyOnList_app_or (pos : WbList) (l m : List WbInode) : hasAnyOnList pos (l ++ m) = (hasAnyOnList pos l || hasAnyOnList pos m) := by
  induction l <;> first | grind [hasAnyOnList] | grind (splits := 20) [hasAnyOnList, Option.isSome]
theorem NoDupInodes_n_hh (l : List WbInode) : (NoDupInodes l) ↔ (l.map (·.inoId)).Nodup := by
  induction l with
  | nil => simp [NoDupInodes]
  | cons a0 t ih => simp only [NoDupInodes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupInodes_ap_id (a : WbInode) (l : List WbInode) (h : NoDupInodes l) (h2 : ∀ x ∈ l, x.inoId ≠ a.inoId) : NoDupInodes (l ++ [a]) := by
  rw [NoDupInodes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updInode_inoId_s_hh (iid : Nat) (fn : WbInode → WbInode) (l : List WbInode) (hf_fn : ∀ x, (fn x).inoId = x.inoId) : ((updInode iid fn l).map (·.inoId)).Sublist (l.map (·.inoId)) := by
  induction l with
  | nil => simp [updInode]
  | cons a0 t ih =>
    simp only [updInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupInodes_updInode_id (iid : Nat) (fn : WbInode → WbInode) (l : List WbInode) (hf_fn : ∀ x, (fn x).inoId = x.inoId) (h : NoDupInodes l) : NoDupInodes (updInode iid fn l) := by
  rw [NoDupInodes_n_hh] at h ⊢; exact h.sublist (updInode_inoId_s_hh iid fn l hf_fn)
--w101
def HS (k : Nat) (l : List WbInode) : Prop := ∃ i, i ∈ l ∧ i.inoId = k ∧ i.iSync = true
theorem ue (k j : Nat) (f : WbInode → WbInode) (l : List WbInode) (h : HS k l) (h1 : ∀ x, (f x).inoId = x.inoId) (h2 : ∀ x, x.iSync = true → (f x).iSync = true) : HS k (updInode j f l) := by
  obtain ⟨i, hi, h3, h4⟩ := h
  induction l with
  | nil => simp at hi
  | cons a t ih => simp only [updInode]; split <;> rcases List.mem_cons.1 hi with q | q
                   · exact ⟨f a, by simp, by rw [h1, ← q, h3], h2 a (by rw [← q]; exact h4)⟩
                   · exact ⟨i, by simp [q], h3, h4⟩
                   · exact ⟨i, by simp [q], h3, h4⟩
                   · obtain ⟨y, p, r⟩ := ih q; exact ⟨y, by simp [p], r⟩
theorem us (k : Nat) (f : WbInode → WbInode) (l : List WbInode) (v : WbInode) (h : findInode k l = some v) (h1 : ∀ x, (f x).inoId = x.inoId) (h2 : ∀ x, (f x).iSync = true) : HS k (updInode k f l) := by
  induction l with
  | nil => simp [findInode] at h
  | cons a t ih => simp only [findInode] at h; simp only [updInode]; split at h
                   · rename_i c; rw [if_pos c]; exact ⟨f a, by simp, by rw [h1]; simpa using c, h2 a⟩
                   · rename_i c; rw [if_neg c]; obtain ⟨y, p, r⟩ := ih h; exact ⟨y, by simp [p], r⟩
theorem um (k : Nat) (f : WbInode → WbInode) (l : List WbInode) (h : HS k l) (h1 : ∀ x, (f x).inoId = x.inoId) (h2 : ∀ x, x.iSync = true → (f x).iSync = true) : HS k (l.map f) := by
  obtain ⟨i, hi, h3, h4⟩ := h; exact ⟨f i, List.mem_map.2 ⟨i, hi, rfl⟩, by rw [h1, h3], h2 i h4⟩
theorem nm (f : WbInode → WbInode) (h1 : ∀ x, (f x).inoId = x.inoId) (l : List WbInode) (h : NoDupInodes l) : NoDupInodes (l.map f) := by
  induction l with
  | nil => exact h
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, p, q⟩ := List.mem_map.1 hx; rw [← q, h1, h1]; exact h.1 y p
--nohint HS
--nohint ue
--nohint us
--nohint um
--nohint nm
--stepalt refine nm _ ?_ _ h.1; intro x; dsimp only; split <;> rfl
--stepalt intro _ hh; refine ue _ _ _ _ (h.2.1 _ hh) ?_ ?_ <;> intro x <;> first | rfl | exact id
--stepalt intro _ hh; cases hh; refine us _ _ _ _ (by assumption) ?_ ?_ <;> intro x <;> rfl
--stepalt intro _ hh; refine um _ _ _ (h.2.1 _ hh) ?_ ?_ <;> intro x <;> dsimp only <;> split <;> first | rfl | exact id
--stepalt exact nm _ (fun x => by dsimp only; split <;> rfl) _ h.1
--stepalt refine nm _ ?_ _ h.1; intro x; grind

theorem step_ok (s : FsWbState) (op : FsWbOp) (h : ValidFsWb s) : ValidFsWb (stepFsWb s op) := by
  simp only [ValidFsWb] at h
  cases op <;> (try simp only [stepFsWb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFsWb]); (repeat' apply And.intro) <;> first | omega | (refine nm _ ?_ _ h.1; intro x; dsimp only; split <;> rfl) | (intro _ hh; refine ue _ _ _ _ (h.2.1 _ hh) ?_ ?_ <;> intro x <;> first | rfl | exact id) | (intro _ hh; cases hh; refine us _ _ _ _ (by assumption) ?_ ?_ <;> intro x <;> rfl) | (intro _ hh; refine um _ _ _ (h.2.1 _ hh) ?_ ?_ <;> intro x <;> dsimp only <;> split <;> first | rfl | exact id) | (exact nm _ (fun x => by dsimp only; split <;> rfl) _ h.1) | (refine nm _ ?_ _ h.1; intro x; grind) | grind [ValidFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id] | grind (splits := 20) [ValidFsWb, Option.isSome, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id, cases WbList] | (simp_all; done) | ((cases hq0 : s.syncHolder) <;> simp_all [Option.isSome] <;> grind [ValidFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id, cases WbList]) | ((cases hq0 : s.syncHolder) <;> grind [ValidFsWb, Option.isSome, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id, cases WbList]) | (simp_all [Option.isSome]; grind [isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]) | grind (splits := 25) (ematch := 10) [ValidFsWb, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id, cases WbList]))
theorem run_ok (ops : List FsWbOp) : ∀ s, ValidFsWb s → ValidFsWb (runFsWb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFsWb (initFsWb ) := by
  first | (simp [ValidFsWb, initFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; done) | grind [ValidFsWb, initFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id] | (simp [ValidFsWb, initFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; omega)
theorem reach_ok  (ops : List FsWbOp) : ValidFsWb (runFsWb (initFsWb ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFsWb (initFsWb ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFsWb, initFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; done) | grind [ValidFsWb, initFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id] | (simp [ValidFsWb, initFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; omega))
  · (simp_all [isDirty, findInode, updInode, hasAnyOnList, initFsWb, stepFsWb, runFsWb, NoDupInodes, ValidFsWb, fsWbWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; done)
  · (simp_all [isDirty, findInode, updInode, hasAnyOnList, initFsWb, stepFsWb, runFsWb, NoDupInodes, ValidFsWb, fsWbWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; done)
  · (simp_all [isDirty, findInode, updInode, hasAnyOnList, initFsWb, stepFsWb, runFsWb, NoDupInodes, ValidFsWb, fsWbWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; done)
  · (simp_all [isDirty, findInode, updInode, hasAnyOnList, initFsWb, stepFsWb, runFsWb, NoDupInodes, ValidFsWb, fsWbWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]; done)
  · grind [ValidFsWb, stepFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]
  · grind [ValidFsWb, stepFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]
  · grind [ValidFsWb, stepFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]
  · grind [ValidFsWb, stepFsWb, isDirty, findInode, updInode, hasAnyOnList, NoDupInodes, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInodes_updInode, NoDupInodes_append, NoDupInodes_cat_inoId, hasAnyOnList_ex_listPos, findInode_gs, findInode_gn, hasAnyOnList_gx, hasAnyOnList_app_or, NoDupInodes_ap_id, NoDupInodes_updInode_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
