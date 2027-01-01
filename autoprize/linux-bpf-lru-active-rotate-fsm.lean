/-
  AutoPrize (autoprize.org), problem linux-bpf-lru-active-rotate-fsm
  Accepted 2026-12-31, proof id 59843, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeNode_mem (k : Nat) (l : List LruNode) (x : LruNode) (h : x ∈ removeNode k l) : x ∈ l := by
  induction l <;> first | grind [removeNode] | grind (splits := 20) [removeNode, Option.isSome]
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_f (k : Nat) (l : List Nat) (h : hasId k l = false) : k ∉ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app (k : Nat) (l m : List Nat) : hasId k (l ++ m) = (hasId k l || hasId k m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem setRefNode_len_le (x : Nat) (l : List LruNode) : (setRefNode x l).length ≤ l.length := by
  induction l <;> first | grind [setRefNode] | grind (splits := 20) [setRefNode, Option.isSome]
theorem setRefNode_len_eq (x : Nat) (l : List LruNode) : (setRefNode x l).length = l.length := by
  induction l <;> first | grind [setRefNode] | grind (splits := 20) [setRefNode, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem hasNode_ex_nid (k : Nat) (l : List LruNode) : hasNode k l = true ↔ ∃ e ∈ l, e.nid = k := by
  induction l <;> first | grind [hasNode] | grind (splits := 20) [hasNode, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_gp (b : Nat) (l : List Nat) : allLt b l ↔ ∀ x ∈ l, (x < b) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasNode_app_or (x : Nat) (l m : List LruNode) : hasNode x (l ++ m) = (hasNode x l || hasNode x m) := by
  induction l <;> first | grind [hasNode] | grind (splits := 20) [hasNode, Option.isSome]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
theorem nodeIds_i_hh (l : List LruNode) : nodeIds l = l.map (·.nid) := by
  induction l <;> simp_all [nodeIds]
theorem noDupNat_nodeIds_ap_id (a : LruNode) (l : List LruNode) (h : noDupNat (nodeIds l)) (h2 : ∀ x ∈ l, x.nid ≠ a.nid) : noDupNat (nodeIds (l ++ [a])) := by
  rw [nodeIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w140
theorem hi (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a t ih => simp only [hasId]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, Ne.symm c]
theorem ndi (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, ih, hi, List.nodup_cons]
theorem lt (b : Nat) (l : List Nat) : allLt b l ↔ ∀ x ∈ l, x < b := by
  induction l with
  | nil => simp [allLt]
  | cons a t ih => simp [allLt, ih]
theorem nm (l : List LruNode) : nodeIds l = l.map (fun n => n.nid) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [nodeIds, ih]
theorem pop (l : List LruNode) : ∀ v r, popLast l = some (v, r) → l = r ++ [v] := by
  induction l with
  | nil => intro v r h; simp [popLast] at h
  | cons a t ih => intro v r h; cases t with
    | nil => simp [popLast] at h; simp [h]
    | cons b u => simp only [popLast] at h; split at h
                  · cases h
                  · rename_i e; cases h; rw [ih _ _ e]; rfl
theorem sr (k : Nat) (l : List LruNode) : (setRefNode k l).length = l.length ∧ nodeIds (setRefNode k l) = nodeIds l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [setRefNode]; split
                   · exact ⟨rfl, rfl⟩
                   · simp [nodeIds, ih]
theorem rn (k : Nat) (l : List LruNode) (h : hasNode k l = true) : (nodeIds l).Perm (k :: nodeIds (removeNode k l)) ∧ l.length = (removeNode k l).length + 1 := by
  induction l with
  | nil => simp [hasNode] at h
  | cons a t ih => simp only [hasNode] at h; simp only [removeNode]; split at h
                   · rename_i c; rw [if_pos c]; simp at c; subst c; exact ⟨List.Perm.refl _, rfl⟩
                   · rename_i c; rw [if_neg c]; have q := ih h; exact ⟨(q.1.cons a.nid).trans (List.Perm.swap _ _ _), by simp [q.2]⟩
theorem mk (s t : LruState) (h : ValidLru s) (h0 : t.totalNodes = s.totalNodes) (h1 : t.freeList.length + t.active.length + t.inactive.length = s.freeList.length + s.active.length + s.inactive.length) (h2 : (allLruIds t).Perm (allLruIds s)) : ValidLru t :=
  ⟨by rw [h0]; exact h.1, by rw [h0, h1]; exact h.2.1, (ndi _).2 (h2.nodup_iff.2 ((ndi _).1 h.2.2.1)), (lt _ _).2 fun x hx => by rw [h0]; exact (lt _ _).1 h.2.2.2 x (h2.subset hx)⟩
theorem step_ok (s : LruState) (op : LruOp) (h : ValidLru s) : ValidLru (stepLru s op) := by
  cases op with
  | allocNode => simp only [stepLru]; split
                 · rename_i i r e; refine mk s _ h rfl (by simp [e]; omega) ?_; simp only [allLruIds, e, nodeIds]; simp only [List.cons_append, List.append_assoc]; exact List.perm_middle
                 · rename_i e; split
                   · exact h
                   · rename_i v r g; have q := pop _ _ _ g
                     have P : ∀ b : Bool, (nodeIds ({ nid := v.nid, ref := b } :: s.active) ++ nodeIds r).Perm (nodeIds s.active ++ nodeIds s.inactive) := by
                       intro b; rw [q]; simp only [nm, List.map_append, List.map_cons, List.map_nil, List.cons_append]; rw [← List.append_assoc]; exact (List.perm_append_comm (l₁ := [v.nid]))
                     split <;> refine mk s _ h rfl (by simp [e, q]; omega) ?_ <;> simp only [allLruIds, e, List.nil_append] <;> exact P false
  | touchNode k => simp only [stepLru]; (repeat' split)
                   · have q := sr k s.active; exact mk s _ h rfl (by dsimp only; rw [q.1]) (by simp only [allLruIds, q.2]; exact List.Perm.refl _)
                   · have q := sr k s.inactive; exact mk s _ h rfl (by dsimp only; rw [q.1]) (by simp only [allLruIds, q.2]; exact List.Perm.refl _)
                   · exact h
  | rotateActive => simp only [stepLru]; split
                    · exact h
                    · rename_i v r g; have q := pop _ _ _ g; split
                      · refine mk s _ h rfl (by simp [q]) ?_; simp only [allLruIds]; rw [q]; simp only [nm, List.map_append, List.map_cons, List.map_nil]
                        exact ((List.perm_append_comm (l₁ := [v.nid])).append_left _).append_right _
                      · refine mk s _ h rfl (by simp [q]; omega) ?_; simp only [allLruIds]; rw [q]; simp only [nm, List.map_append, List.map_cons, List.map_nil]; simp
  | freeNode k => simp only [stepLru]; (repeat' split)
                  · rename_i c; have q := rn k _ c; refine mk s _ h rfl (by simp only [List.length_cons]; omega) ?_; simp only [allLruIds]; refine List.Perm.append_right _ ?_
                    exact (List.perm_middle.symm.trans (q.1.symm.append_left _))
                  · rename_i c; have q := rn k _ c; refine mk s _ h rfl (by simp only [List.length_cons]; omega) ?_; simp only [allLruIds]
                    exact (List.perm_middle.symm.trans (q.1.symm.append_left (s.freeList ++ nodeIds s.active)))
                  · exact h

--nohint hi
--nohint ndi
--nohint lt
--nohint nm
--nohint pop
--nohint sr
--nohint rn
--nohint mk
--nohint step_ok
theorem iz (n : Nat) : ValidLru (initLru n) := by
  have e : allLruIds (initLru n) = List.range (max 1 n) := by simp [allLruIds, initLru, nodeIds]
  refine ⟨by simp only [initLru]; omega, by simp [initLru], ?_, ?_⟩
  · rw [e, ndi]; exact List.nodup_range
  · rw [e, lt]; intro x hx; exact List.mem_range.1 hx
def Mo (s t : LruState) : Prop := s.allocFromFree ≤ t.allocFromFree ∧ s.secondChancePromotes ≤ t.secondChancePromotes ∧ s.evictReuses ≤ t.evictReuses ∧ s.demotesToInactive ≤ t.demotesToInactive ∧ s.frees ≤ t.frees
theorem ms (s : LruState) (op : LruOp) : Mo s (stepLru s op) := by
  cases op <;> simp only [stepLru] <;> (repeat' split) <;> simp [Mo]
theorem mrr (ops : List LruOp) : ∀ s, Mo s (runLru s ops) := by
  induction ops with
  | nil => intro s; simp [runLru, Mo]
  | cons o r ih => intro s; have a := ms s o; have b := ih (stepLru s o); simp only [runLru]; unfold Mo at a b ⊢; omega


theorem run_ok (ops : List LruOp) : ∀ s, ValidLru s → ValidLru (runLru s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidLru (initLru n) := by
  first | (simp [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done) | grind [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr] | (simp [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; omega)
theorem reach_ok (n : Nat) (ops : List LruOp) : ValidLru (runLru (initLru n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runLru (initLru n) ops

theorem rz (ops : List LruOp) : ∀ s, ValidLru s → ValidLru (runLru s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done) | grind [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr] | (simp [ValidLru, initLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; omega))
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · grind [ValidLru, stepLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]
  · grind [ValidLru, stepLru, hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · (simp_all [hasId, noDupNat, allLt, nodeIds, hasNode, setRefNode, removeNode, popLast, allLruIds, initLru, stepLru, runLru, ValidLru, lruWitnessOps, removeNode_mem, hasId_iff, hasId_f, hasId_app, setRefNode_len_le, setRefNode_len_eq, noDupNat_cat, hasNode_ex_nid, allLt_cat, allLt_mono, allLt_lt, allLt_gp, hasId_mt, hasId_app_or, hasNode_app_or, noDupNat_nodeIds_ap_id, iz, ms, mrr]; done)
  · rename_i s ops h
    exact (mrr ops s).1
  · rename_i s ops h
    exact (mrr ops s).2.1
  · rename_i s ops h
    exact (mrr ops s).2.2.1
  · rename_i s ops h
    exact (mrr ops s).2.2.2.1
  · rename_i s ops h
    exact (mrr ops s).2.2.2.2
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
  · decide +kernel
  · decide +kernel
