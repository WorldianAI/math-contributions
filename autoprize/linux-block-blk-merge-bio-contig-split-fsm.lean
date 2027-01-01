/-
  AutoPrize (autoprize.org), problem linux-block-blk-merge-bio-contig-split-fsm
  Accepted 2026-12-31, proof id 59986, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findReq_mem (k : Nat) (l : List BlkReq) (e : BlkReq) (h : findReq k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_none (k : Nat) (l : List BlkReq) (h : findReq k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_isNone (k : Nat) (l : List BlkReq) (h : (findReq k l).isSome = false) : findReq k l = none := by
  induction l <;> first | grind [findReq, Option.isSome] | grind (splits := 20) [findReq, Option.isSome, Option.isSome]
theorem updateReq_mem (k : Nat) (fn : BlkReq → BlkReq) (l : List BlkReq) (x : BlkReq) (h : x ∈ updateReq k fn l) : x ∈ l ∨ ∃ e, findReq k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem updateReq_same (k : Nat) (fn : BlkReq → BlkReq) (l : List BlkReq) (hf : ∀ e, (fn e).reqId = e.reqId) : findReq k (updateReq k fn l) = (findReq k l).map fn := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem updateReq_other (k j : Nat) (fn : BlkReq → BlkReq) (l : List BlkReq) (hf : ∀ e, (fn e).reqId = e.reqId) (h : j ≠ k) : findReq j (updateReq k fn l) = findReq j l := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem sumReqBytes_updateReq (k : Nat) (fn : BlkReq → BlkReq) (l : List BlkReq) (e : BlkReq) (h : findReq k l = some e) : sumReqBytes (updateReq k fn l) + (reqBytes e) = sumReqBytes l + (reqBytes (fn e)) := by
  induction l <;> first | grind [findReq, updateReq, sumReqBytes] | grind (splits := 20) [findReq, updateReq, sumReqBytes, Option.isSome]
theorem sumReqBytes_findReq_le (k : Nat) (l : List BlkReq) (e : BlkReq) (h : findReq k l = some e) : (reqBytes e) ≤ sumReqBytes l := by
  induction l <;> first | grind [findReq, sumReqBytes] | grind (splits := 20) [findReq, sumReqBytes, Option.isSome]
theorem sumReqBytes_removeReq (k : Nat) (l : List BlkReq) (e : BlkReq) (h : findReq k l = some e) : sumReqBytes (removeReq k l) + (reqBytes e) = sumReqBytes l := by
  induction l <;> first | grind [findReq, removeReq, sumReqBytes] | grind (splits := 20) [findReq, removeReq, sumReqBytes, Option.isSome]
theorem removeReq_len (k : Nat) (l : List BlkReq) (e : BlkReq) (h : findReq k l = some e) : (removeReq k l).length + 1 = l.length := by
  induction l <;> first | grind [findReq, removeReq] | grind (splits := 20) [findReq, removeReq, Option.isSome]
theorem updateReq_length (k : Nat) (fn : BlkReq → BlkReq) (l : List BlkReq) : (updateReq k fn l).length = l.length := by
  induction l <;> first | grind [updateReq] | grind (splits := 20) [updateReq, Option.isSome]
theorem removeReq_mem (k : Nat) (l : List BlkReq) (x : BlkReq) (h : x ∈ removeReq k l) : x ∈ l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem sumReqBytes_append (l m : List BlkReq) : sumReqBytes (l ++ m) = sumReqBytes l + sumReqBytes m := by
  induction l <;> first | grind [sumReqBytes] | grind (splits := 20) [sumReqBytes, Option.isSome]
theorem findReq_gs (rid : Nat) (l : List BlkReq) (x : BlkReq) (h : findReq rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_gn (rid : Nat) (l : List BlkReq) (h : findReq rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem removeReq_gm (rid : Nat) (l : List BlkReq) (x : BlkReq) (h : x ∈ removeReq rid l) : x ∈ l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_gk (rid : Nat) (l : List BlkReq) (x : BlkReq) (h : x ∈ l) (hc : ¬(x.reqId == rid)) : x ∈ removeReq rid l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_findReq_gl (rid : Nat) (l : List BlkReq) (h : (findReq rid l).isSome = true) : (removeReq rid l).length + 1 = l.length := by
  induction l <;> first | grind [removeReq, findReq, Option.isSome] | grind (splits := 20) [removeReq, findReq, Option.isSome, Option.isSome]
theorem sumReqBytes_app_add  (l m : List BlkReq) : sumReqBytes  (l ++ m) = sumReqBytes  l + sumReqBytes  m := by
  induction l <;> first | grind [sumReqBytes] | grind (splits := 20) [sumReqBytes, Option.isSome]
theorem noDupReqs_n_hh (l : List BlkReq) : (noDupReqs l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [noDupReqs]
  | cons a0 t ih => simp only [noDupReqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupReqs_ap_id (a : BlkReq) (l : List BlkReq) (h : noDupReqs l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : noDupReqs (l ++ [a]) := by
  rw [noDupReqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateReq_reqId_s_hh (rid : Nat) (f : BlkReq → BlkReq) (l : List BlkReq) (hf_f : ∀ x, (f x).reqId = x.reqId) : ((updateReq rid f l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [updateReq]
  | cons a0 t ih =>
    simp only [updateReq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupReqs_updateReq_id (rid : Nat) (f : BlkReq → BlkReq) (l : List BlkReq) (hf_f : ∀ x, (f x).reqId = x.reqId) (h : noDupReqs l) : noDupReqs (updateReq rid f l) := by
  rw [noDupReqs_n_hh] at h ⊢; exact h.sublist (updateReq_reqId_s_hh rid f l hf_f)
theorem removeReq_reqId_s_hh (rid : Nat) (l : List BlkReq) : ((removeReq rid l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [removeReq]
  | cons a0 t ih =>
    simp only [removeReq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupReqs_removeReq_id (rid : Nat) (l : List BlkReq) (h : noDupReqs l) : noDupReqs (removeReq rid l) := by
  rw [noDupReqs_n_hh] at h ⊢; exact h.sublist (removeReq_reqId_s_hh rid l)
theorem sumReqBytes_findReq_fle  (k0 : Nat) (l0 : List BlkReq) (e0 : BlkReq) (h : findReq k0 l0 = some e0) : reqBytes e0 ≤ sumReqBytes l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; split at h
    · cases h; simp only [sumReqBytes]; omega
    · have := ih h; simp only [sumReqBytes]; omega
theorem sumReqBytes_removeReq_frm  (k0 : Nat) (l0 : List BlkReq) (e0 : BlkReq) (h : findReq k0 l0 = some e0) : sumReqBytes (removeReq k0 l0) + reqBytes e0 = sumReqBytes l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; simp only [removeReq]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumReqBytes]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumReqBytes]; omega
--auto
theorem sbz (k : Nat) (f : BlkReq → BlkReq) (l : List BlkReq) (r : BlkReq) (h : findReq k l = some r) : sumReqBytes (updateReq k f l) + reqBytes r = sumReqBytes l + reqBytes (f r) := by
  induction l with
  | nil => simp [findReq] at h
  | cons a t ih => simp only [findReq] at h; simp only [updateReq]; split at h
                   · rename_i c; rw [if_pos c]; cases h; simp only [sumReqBytes]; omega
                   · rename_i c; rw [if_neg c]; have := ih h; simp only [sumReqBytes]; omega
--nohint sbz

theorem step_ok (s : BlkMergeState) (op : MergeOp) (h : ValidBlkMerge s) : ValidBlkMerge (stepBlkMerge s op) := by
  simp only [ValidBlkMerge] at h
  cases op <;> (try simp only [stepBlkMerge]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBlkMerge]); (repeat' apply And.intro) <;> first | omega | grind [ValidBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm] | ((try have q0 := sumReqBytes_findReq_fle (h := by assumption) ..); first | omega | grind [ValidBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]) | grind (splits := 20) [ValidBlkMerge, Option.isSome, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]) | ((skip) <;> grind [ValidBlkMerge, Option.isSome, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]) | (simp_all [Option.isSome]; grind [bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]) | grind (splits := 25) (ematch := 10) [ValidBlkMerge, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]))
theorem run_ok (ops : List MergeOp) : ∀ s, ValidBlkMerge s → ValidBlkMerge (runBlkMerge s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBlkMerge, initBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]; done) | grind [ValidBlkMerge, initBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm] | (simp [ValidBlkMerge, initBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]; omega))
  · grind [ValidBlkMerge, stepBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]
  · grind [ValidBlkMerge, stepBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]
  · grind [ValidBlkMerge, stepBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]
  · (simp_all [bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, initBlkMerge, stepBlkMerge, runBlkMerge, ValidBlkMerge, blkMergeWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]; done)
  · (simp_all [bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, initBlkMerge, stepBlkMerge, runBlkMerge, ValidBlkMerge, blkMergeWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]; done)
  · grind [ValidBlkMerge, stepBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]
  · rename_i s k n r a b h h1 h2 h3 h4 h5 h6
    have q := sbz k (fun x => { x with sectors := a, segments := b, bioCount := 1 }) _ _ h1
    have c : (findReq n s.queue == none && decide (0 < a) && decide (a < r.sectors) && decide (0 < b) && decide (b < r.segments)) = true := by simp [h2, h3, h4, h5, h6]
    simp only [stepBlkMerge, h1]; rw [if_pos c]
    simp only [sumReqBytes]; simp only [reqBytes] at q ⊢; omega
  · grind [ValidBlkMerge, stepBlkMerge, bioEndSector, bioBytes, reqEndSector, reqBytes, findReq, updateReq, removeReq, noDupReqs, sumReqBytes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumReqBytes_updateReq, sumReqBytes_findReq_le, sumReqBytes_removeReq, removeReq_len, updateReq_length, removeReq_mem, sumReqBytes_append, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, sumReqBytes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, noDupReqs_removeReq_id, sumReqBytes_findReq_fle, sumReqBytes_removeReq_frm]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
