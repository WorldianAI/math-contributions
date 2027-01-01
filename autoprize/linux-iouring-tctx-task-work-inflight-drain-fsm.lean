/-
  AutoPrize (autoprize.org), problem linux-iouring-tctx-task-work-inflight-drain-fsm
  Accepted 2026-12-31, proof id 59717, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findNode_mem (k : Nat) (l : List TctxNode) (e : TctxNode) (h : findNode k l = some e) : e ∈ l ∧ e.ringId = k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_none (k : Nat) (l : List TctxNode) (h : findNode k l = none) : ∀ e ∈ l, e.ringId ≠ k := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_isNone (k : Nat) (l : List TctxNode) (h : (findNode k l).isSome = false) : findNode k l = none := by
  induction l <;> first | grind [findNode, Option.isSome] | grind (splits := 20) [findNode, Option.isSome, Option.isSome]
theorem updateNode_mem (k : Nat) (fn : TctxNode → TctxNode) (l : List TctxNode) (x : TctxNode) (h : x ∈ updateNode k fn l) : x ∈ l ∨ ∃ e, findNode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findNode, updateNode] | grind (splits := 20) [findNode, updateNode, Option.isSome]
theorem updateNode_same (k : Nat) (fn : TctxNode → TctxNode) (l : List TctxNode) (hf : ∀ e, (fn e).ringId = e.ringId) : findNode k (updateNode k fn l) = (findNode k l).map fn := by
  induction l <;> first | grind [findNode, updateNode] | grind (splits := 20) [findNode, updateNode, Option.isSome]
theorem updateNode_other (k j : Nat) (fn : TctxNode → TctxNode) (l : List TctxNode) (hf : ∀ e, (fn e).ringId = e.ringId) (h : j ≠ k) : findNode j (updateNode k fn l) = findNode j l := by
  induction l <;> first | grind [findNode, updateNode] | grind (splits := 20) [findNode, updateNode, Option.isSome]
theorem sumNodeInflight_updateNode (k : Nat) (fn : TctxNode → TctxNode) (l : List TctxNode) (e : TctxNode) (h : findNode k l = some e) : sumNodeInflight (updateNode k fn l) + (e.inflight) = sumNodeInflight l + ((fn e).inflight) := by
  induction l <;> first | grind [findNode, updateNode, sumNodeInflight] | grind (splits := 20) [findNode, updateNode, sumNodeInflight, Option.isSome]
theorem sumNodeInflight_findNode_le (k : Nat) (l : List TctxNode) (e : TctxNode) (h : findNode k l = some e) : (e.inflight) ≤ sumNodeInflight l := by
  induction l <;> first | grind [findNode, sumNodeInflight] | grind (splits := 20) [findNode, sumNodeInflight, Option.isSome]
theorem sumNodeInflight_removeNode (k : Nat) (l : List TctxNode) (e : TctxNode) (h : findNode k l = some e) : sumNodeInflight (removeNode k l) + (e.inflight) = sumNodeInflight l := by
  induction l <;> first | grind [findNode, removeNode, sumNodeInflight] | grind (splits := 20) [findNode, removeNode, sumNodeInflight, Option.isSome]
theorem removeNode_len (k : Nat) (l : List TctxNode) (e : TctxNode) (h : findNode k l = some e) : (removeNode k l).length + 1 = l.length := by
  induction l <;> first | grind [findNode, removeNode] | grind (splits := 20) [findNode, removeNode, Option.isSome]
theorem updateNode_length (k : Nat) (fn : TctxNode → TctxNode) (l : List TctxNode) : (updateNode k fn l).length = l.length := by
  induction l <;> first | grind [updateNode] | grind (splits := 20) [updateNode, Option.isSome]
theorem removeNode_mem (k : Nat) (l : List TctxNode) (x : TctxNode) (h : x ∈ removeNode k l) : x ∈ l := by
  induction l <;> first | grind [removeNode] | grind (splits := 20) [removeNode, Option.isSome]
theorem sumNodeInflight_append (l m : List TctxNode) : sumNodeInflight (l ++ m) = sumNodeInflight l + sumNodeInflight m := by
  induction l <;> first | grind [sumNodeInflight] | grind (splits := 20) [sumNodeInflight, Option.isSome]
theorem findNode_gs (rid : Nat) (l : List TctxNode) (x : TctxNode) (h : findNode rid l = some x) : x ∈ l ∧ (x.ringId == rid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem findNode_gn (rid : Nat) (l : List TctxNode) (h : findNode rid l = none) : ∀ x ∈ l, ¬(x.ringId == rid) := by
  induction l <;> first | grind [findNode] | grind (splits := 20) [findNode, Option.isSome]
theorem removeNode_gm (rid : Nat) (l : List TctxNode) (x : TctxNode) (h : x ∈ removeNode rid l) : x ∈ l := by
  induction l <;> first | grind [removeNode] | grind (splits := 20) [removeNode, Option.isSome]
theorem removeNode_gk (rid : Nat) (l : List TctxNode) (x : TctxNode) (h : x ∈ l) (hc : ¬(x.ringId == rid)) : x ∈ removeNode rid l := by
  induction l <;> first | grind [removeNode] | grind (splits := 20) [removeNode, Option.isSome]
theorem removeNode_findNode_gl (rid : Nat) (l : List TctxNode) (h : (findNode rid l).isSome = true) : (removeNode rid l).length + 1 = l.length := by
  induction l <;> first | grind [removeNode, findNode, Option.isSome] | grind (splits := 20) [removeNode, findNode, Option.isSome, Option.isSome]
theorem sumNodeInflight_app_add  (l m : List TctxNode) : sumNodeInflight  (l ++ m) = sumNodeInflight  l + sumNodeInflight  m := by
  induction l <;> first | grind [sumNodeInflight] | grind (splits := 20) [sumNodeInflight, Option.isSome]
theorem countRingTw_app_add (rid : Nat) (l m : List TaskWorkItem) : countRingTw rid (l ++ m) = countRingTw rid l + countRingTw rid m := by
  induction l <;> first | grind [countRingTw] | grind (splits := 20) [countRingTw, Option.isSome]
theorem noDupNodes_n_hh (l : List TctxNode) : (noDupNodes l) ↔ (l.map (·.ringId)).Nodup := by
  induction l with
  | nil => simp [noDupNodes]
  | cons a0 t ih => simp only [noDupNodes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupNodes_ap_id (a : TctxNode) (l : List TctxNode) (h : noDupNodes l) (h2 : ∀ x ∈ l, x.ringId ≠ a.ringId) : noDupNodes (l ++ [a]) := by
  rw [noDupNodes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateNode_ringId_s_hh (rid : Nat) (f : TctxNode → TctxNode) (l : List TctxNode) (hf_f : ∀ x, (f x).ringId = x.ringId) : ((updateNode rid f l).map (·.ringId)).Sublist (l.map (·.ringId)) := by
  induction l with
  | nil => simp [updateNode]
  | cons a0 t ih =>
    simp only [updateNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNodes_updateNode_id (rid : Nat) (f : TctxNode → TctxNode) (l : List TctxNode) (hf_f : ∀ x, (f x).ringId = x.ringId) (h : noDupNodes l) : noDupNodes (updateNode rid f l) := by
  rw [noDupNodes_n_hh] at h ⊢; exact h.sublist (updateNode_ringId_s_hh rid f l hf_f)
theorem removeNode_ringId_s_hh (rid : Nat) (l : List TctxNode) : ((removeNode rid l).map (·.ringId)).Sublist (l.map (·.ringId)) := by
  induction l with
  | nil => simp [removeNode]
  | cons a0 t ih =>
    simp only [removeNode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNodes_removeNode_id (rid : Nat) (l : List TctxNode) (h : noDupNodes l) : noDupNodes (removeNode rid l) := by
  rw [noDupNodes_n_hh] at h ⊢; exact h.sublist (removeNode_ringId_s_hh rid l)
theorem sumNodeInflight_findNode_fle  (k0 : Nat) (l0 : List TctxNode) (e0 : TctxNode) (h : findNode k0 l0 = some e0) : e0.inflight ≤ sumNodeInflight l0 := by
  induction l0 with
  | nil => simp [findNode] at h
  | cons a0 t0 ih =>
    simp only [findNode] at h; split at h
    · cases h; simp only [sumNodeInflight]; omega
    · have := ih h; simp only [sumNodeInflight]; omega
theorem sumNodeInflight_removeNode_frm  (k0 : Nat) (l0 : List TctxNode) (e0 : TctxNode) (h : findNode k0 l0 = some e0) : sumNodeInflight (removeNode k0 l0) + e0.inflight = sumNodeInflight l0 := by
  induction l0 with
  | nil => simp [findNode] at h
  | cons a0 t0 ih =>
    simp only [findNode] at h; simp only [removeNode]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumNodeInflight]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumNodeInflight]; omega
theorem fx (l : List TctxNode) (x : TctxNode) (h : noDupNodes l) (hx : x ∈ l) : findNode x.ringId l = some x := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [findNode]; rcases List.mem_cons.1 hx with e | hx
    · rw [e]; simp
    · rw [if_neg (by have := h.1 x hx; simpa using this.symm)]; exact ih h.2 hx
theorem cw (r : Nat) (q : List TaskWorkItem) (h : countRingTw r q = 0) : ∀ w ∈ q, w.ringId ≠ r := by
  induction q with
  | nil => simp
  | cons a t ih =>
    simp only [countRingTw] at h; intro w hw; rcases List.mem_cons.1 hw with e | hw
    · rw [e]; intro c; simp [c] at h
    · exact ih (by omega) w hw
theorem cz (r : Nat) (q : List TaskWorkItem) (h : ∀ w ∈ q, w.ringId ≠ r) : countRingTw r q = 0 := by
  induction q with
  | nil => rfl
  | cons a t ih =>
    have := h a (by simp); simp only [countRingTw, ih (fun w hw => h w (by simp [hw]))]; simp [this]
theorem c0 (r : Nat) (s : TctxState) (hv : ValidTctx s) (h : (findNode r s.nodes == none) = true) : countRingTw r s.twQueue = 0 := by
  refine cz _ _ (fun w hw e => ?_); obtain ⟨n, hn⟩ := hv.2.2.1 w hw
  rw [e] at hn; simp at h; rw [h] at hn; cases hn
theorem fr (j k : Nat) (l : List TctxNode) (h : j ≠ k) : findNode j (removeNode k l) = findNode j l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [removeNode, findNode]; split
    · rename_i c; simp at c; rw [if_neg (by simp; omega)]
    · simp only [findNode, ih]
theorem fm (k : Nat) (l : List TctxNode) (e : TctxNode) (h : findNode k l = some e) : e ∈ l ∧ e.ringId = k := by
  induction l with
  | nil => simp [findNode] at h
  | cons a t ih => simp only [findNode] at h; split at h <;> grind
theorem ur (s : TctxState) (r : Nat) (n : TctxNode) (w : TaskWorkItem) (hv : ValidTctx s) (h : findNode r s.nodes = some n) (hn : (n.inflight == 0) = true) (hw : w ∈ s.twQueue) : ∃ m, findNode w.ringId (removeNode r s.nodes) = some m := by
  have q := fm _ _ _ h; have i := hv.2.1 n q.1; simp at hn; rw [q.2] at i
  rw [fr _ _ _ (cw r _ (by omega) w hw)]; exact hv.2.2.1 w hw
theorem ca (r : Nat) (q : List TaskWorkItem) (w : TaskWorkItem) : countRingTw r (q ++ [w]) = countRingTw r q + (if w.ringId = r then 1 else 0) := by
  induction q with
  | nil => simp [countRingTw]
  | cons a t ih => simp only [List.cons_append, countRingTw, ih]; omega
theorem oa (k : Nat) (q : List TaskWorkItem) (w : TaskWorkItem) (h : twOrdered k q) (hw : w.seqIdx = k + q.length) : twOrdered k (q ++ [w]) := by
  induction q generalizing k with
  | nil => exact ⟨by simpa using hw, trivial⟩
  | cons a t ih => exact ⟨h.1, ih _ h.2 (by simp at hw; omega)⟩
theorem om (k j : Nat) (d q : List TaskWorkItem) (h : twOrdered k d) (hq : twOrdered j q) (hj : j = k + d.length) : twOrdered k (d ++ q.map (fun w => { w with canceled := true })) := by
  induction d generalizing k with
  | nil =>
    simp at hj; subst hj; clear h
    induction q generalizing j with
    | nil => trivial
    | cons a t ih => exact ⟨hq.1, ih _ hq.2⟩
  | cons a t ih => exact ⟨h.1, ih _ h.2 (by simp at hj; omega)⟩
theorem od (s : TctxState) (hv : ValidTctx s) : twOrdered 0 (s.delivered ++ s.twQueue.map (fun w => { w with canceled := true })) := om _ _ _ _ hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1 (by simp)
theorem nz (l : List TctxNode) (h : noDupNodes l) : noDupNodes (l.map (fun n => { n with inflight := 0 })) := by
  induction l with
  | nil => exact h
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx; rw [← h2]; exact h.1 y h1
theorem sz (l : List TctxNode) : sumNodeInflight (l.map (fun n => { n with inflight := 0 })) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumNodeInflight, ih]
theorem uf (j k : Nat) (f : TctxNode → TctxNode) (hf : ∀ x, (f x).ringId = x.ringId) (l : List TctxNode) : findNode j (updateNode k f l) = if j = k then (findNode j l).map f else findNode j l := by
  induction l with
  | nil => simp [findNode, updateNode]
  | cons a t ih =>
    simp only [findNode, updateNode]
    by_cases e : a.ringId = k <;> by_cases q : a.ringId = j <;> by_cases r : j = k <;> simp_all [findNode]
theorem up (j k : Nat) (l : List TctxNode) (h : ∃ n, findNode j l = some n) : ∃ n, findNode j (updateNode k (fun x => { x with inflight := x.inflight + 1 }) l) = some n := by
  obtain ⟨n, h⟩ := h; rw [uf j k (fun x => { x with inflight := x.inflight + 1 }) (fun _ => rfl), h]; split <;> exact ⟨_, rfl⟩
theorem ud (j k : Nat) (l : List TctxNode) (h : ∃ n, findNode j l = some n) : ∃ n, findNode j (updateNode k (fun x => { x with inflight := x.inflight - 1 }) l) = some n := by
  obtain ⟨n, h⟩ := h; rw [uf j k (fun x => { x with inflight := x.inflight - 1 }) (fun _ => rfl), h]; split <;> exact ⟨_, rfl⟩
theorem fnn (k : Nat) (l : List TctxNode) (h : ∀ x ∈ l, x.ringId ≠ k) : findNode k l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [findNode]; rw [if_neg (by simpa using h a (by simp))]; exact ih (fun x hx => h x (by simp [hx]))
theorem fgz (k : Nat) (l : List TctxNode) (h : noDupNodes l) : findNode k (removeNode k l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [removeNode]; split
    · rename_i c; simp at c; exact fnn _ _ (fun x hx => by rw [← c]; exact h.1 x hx)
    · rename_i c; simp only [findNode, c, Bool.false_eq_true, if_false]; exact ih h.2
--nohint fnn
--nohint om
--nohint cw
--nohint cz
--nohint fr
--nohint uf

theorem step_ok (s : TctxState) (op : TctxOp) (h : ValidTctx s) : ValidTctx (stepTctx s op) := by
  have hv0 := h
  simp only [ValidTctx] at h
  cases op <;> (try simp only [stepTctx]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTctx]); (repeat' apply And.intro) <;> first | omega | grind [ValidTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz] | grind (splits := 20) [ValidTctx, Option.isSome, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz, cases TctxPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz, cases TctxPhase]) | ((cases hq0 : s.phase) <;> grind [ValidTctx, Option.isSome, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz, cases TctxPhase]) | (simp_all [Option.isSome]; grind [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]) | grind (splits := 25) (ematch := 10) [ValidTctx, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz, cases TctxPhase]))
theorem run_ok (ops : List TctxOp) : ∀ s, ValidTctx s → ValidTctx (runTctx s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTctx (initTctx ) := by
  first | (simp [ValidTctx, initTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done) | grind [ValidTctx, initTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz] | (simp [ValidTctx, initTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; omega)
theorem reach_ok  (ops : List TctxOp) : ValidTctx (runTctx (initTctx ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTctx (initTctx ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTctx, initTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done) | grind [ValidTctx, initTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz] | (simp [ValidTctx, initTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; omega))
  · grind [ValidTctx, stepTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · grind [ValidTctx, stepTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]
  · grind [ValidTctx, stepTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]
  · grind [ValidTctx, stepTctx, findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · (simp_all [findNode, updateNode, removeNode, noDupNodes, sumNodeInflight, countRingTw, twOrdered, initTctx, stepTctx, runTctx, ValidTctx, tctxWitnessTrace, findNode_mem, findNode_none, findNode_isNone, updateNode_mem, updateNode_same, updateNode_other, sumNodeInflight_updateNode, sumNodeInflight_findNode_le, sumNodeInflight_removeNode, removeNode_len, updateNode_length, removeNode_mem, sumNodeInflight_append, findNode_gs, findNode_gn, removeNode_gm, removeNode_gk, removeNode_findNode_gl, sumNodeInflight_app_add, countRingTw_app_add, noDupNodes_ap_id, noDupNodes_updateNode_id, noDupNodes_removeNode_id, sumNodeInflight_findNode_fle, sumNodeInflight_removeNode_frm, fx, c0, fm, ur, ca, oa, od, nz, sz, fgz]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
