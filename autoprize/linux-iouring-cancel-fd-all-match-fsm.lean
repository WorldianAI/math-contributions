/-
  AutoPrize (autoprize.org), problem linux-iouring-cancel-fd-all-match-fsm
  Accepted 2026-12-31, proof id 60158, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findReq_mem (k : Nat) (l : List ReqEntry) (e : ReqEntry) (h : findReq k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_none (k : Nat) (l : List ReqEntry) (h : findReq k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_isNone (k : Nat) (l : List ReqEntry) (h : (findReq k l).isSome = false) : findReq k l = none := by
  induction l <;> first | grind [findReq, Option.isSome] | grind (splits := 20) [findReq, Option.isSome, Option.isSome]
theorem findReq_uniq (l : List ReqEntry) (e : ReqEntry) (hn : NoDupReqId l) (h : e ∈ l) : findReq e.reqId l = some e := by
  induction l <;> first | grind [findReq, NoDupReqId] | grind (splits := 20) [findReq, NoDupReqId, Option.isSome]
theorem countNonCancelableInflight_findReq_le (k : Nat) (l : List ReqEntry) (e : ReqEntry) (h : findReq k l = some e) : ((if e.state == .inflight && !e.cancelable then 1 else 0)) ≤ countNonCancelableInflight l := by
  induction l <;> first | grind [findReq, countNonCancelableInflight] | grind (splits := 20) [findReq, countNonCancelableInflight, Option.isSome]
theorem countNonCancelableInflight_removeReq (k : Nat) (l : List ReqEntry) (e : ReqEntry) (h : findReq k l = some e) : countNonCancelableInflight (removeReq k l) + ((if e.state == .inflight && !e.cancelable then 1 else 0)) = countNonCancelableInflight l := by
  induction l <;> first | grind [findReq, removeReq, countNonCancelableInflight] | grind (splits := 20) [findReq, removeReq, countNonCancelableInflight, Option.isSome]
theorem removeReq_len (k : Nat) (l : List ReqEntry) (e : ReqEntry) (h : findReq k l = some e) : (removeReq k l).length + 1 = l.length := by
  induction l <;> first | grind [findReq, removeReq] | grind (splits := 20) [findReq, removeReq, Option.isSome]
theorem removeReq_mem (k : Nat) (l : List ReqEntry) (x : ReqEntry) (h : x ∈ removeReq k l) : x ∈ l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem NoDupReqId_removeReq (k : Nat) (l : List ReqEntry) (h : NoDupReqId l) : NoDupReqId (removeReq k l) := by
  induction l <;> first | grind [removeReq, NoDupReqId, removeReq_mem] | grind (splits := 20) [removeReq, NoDupReqId, removeReq_mem, Option.isSome]
theorem removeReq_ne (k : Nat) (l : List ReqEntry) (x : ReqEntry) (hn : NoDupReqId l) (h : x ∈ removeReq k l) : x.reqId ≠ k := by
  induction l <;> first | grind [removeReq, NoDupReqId, removeReq_mem] | grind (splits := 20) [removeReq, NoDupReqId, removeReq_mem, Option.isSome]
theorem countNonCancelableInflight_append (l m : List ReqEntry) : countNonCancelableInflight (l ++ m) = countNonCancelableInflight l + countNonCancelableInflight m := by
  induction l <;> first | grind [countNonCancelableInflight] | grind (splits := 20) [countNonCancelableInflight, Option.isSome]
theorem NoDupReqId_append (l : List ReqEntry) (a : ReqEntry) (h : NoDupReqId l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupReqId (l ++ [a]) := by
  induction l <;> first | grind [NoDupReqId] | grind (splits := 20) [NoDupReqId, Option.isSome]
theorem setReqState_len_le (reqId : Nat) (st : ReqState) (l : List ReqEntry) : (setReqState reqId st l).length ≤ l.length := by
  induction l <;> first | grind [setReqState] | grind (splits := 20) [setReqState, Option.isSome]
theorem setReqState_len_eq (reqId : Nat) (st : ReqState) (l : List ReqEntry) : (setReqState reqId st l).length = l.length := by
  induction l <;> first | grind [setReqState] | grind (splits := 20) [setReqState, Option.isSome]
theorem setReqState_key (reqId : Nat) (st : ReqState) (l : List ReqEntry) (x : ReqEntry) (h : x ∈ setReqState reqId st l) : ∃ y ∈ l, y.reqId = x.reqId := by
  induction l <;> first | grind [setReqState] | grind (splits := 20) [setReqState, Option.isSome]
theorem NoDupReqId_setReqState_p (reqId : Nat) (st : ReqState) (l : List ReqEntry) (h : NoDupReqId l) : NoDupReqId (setReqState reqId st l) := by
  induction l <;> first | grind [setReqState, NoDupReqId, setReqState_key] | grind (splits := 20) [setReqState, NoDupReqId, setReqState_key, Option.isSome]
theorem NoDupReqId_cat_reqId (l m : List ReqEntry) : NoDupReqId (l ++ m) ↔ NoDupReqId l ∧ NoDupReqId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.reqId ≠ y.reqId := by
  induction l <;> first | grind [NoDupReqId] | grind (splits := 20) [NoDupReqId, Option.isSome]
theorem findReq_gs (reqId : Nat) (l : List ReqEntry) (x : ReqEntry) (h : findReq reqId l = some x) : x ∈ l ∧ (x.reqId == reqId) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_gn (reqId : Nat) (l : List ReqEntry) (h : findReq reqId l = none) : ∀ x ∈ l, ¬(x.reqId == reqId) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem removeReq_gm (reqId : Nat) (l : List ReqEntry) (x : ReqEntry) (h : x ∈ removeReq reqId l) : x ∈ l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_gk (reqId : Nat) (l : List ReqEntry) (x : ReqEntry) (h : x ∈ l) (hc : ¬(x.reqId == reqId)) : x ∈ removeReq reqId l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_findReq_gl (reqId : Nat) (l : List ReqEntry) (h : (findReq reqId l).isSome = true) : (removeReq reqId l).length + 1 = l.length := by
  induction l <;> first | grind [removeReq, findReq, Option.isSome] | grind (splits := 20) [removeReq, findReq, Option.isSome, Option.isSome]
theorem countRState_app_add (st : ReqState) (l m : List ReqEntry) : countRState st (l ++ m) = countRState st l + countRState st m := by
  induction l <;> first | grind [countRState] | grind (splits := 20) [countRState, Option.isSome]
theorem countNonCancelableInflight_app_add  (l m : List ReqEntry) : countNonCancelableInflight  (l ++ m) = countNonCancelableInflight  l + countNonCancelableInflight  m := by
  induction l <;> first | grind [countNonCancelableInflight] | grind (splits := 20) [countNonCancelableInflight, Option.isSome]
theorem removeReq_idn (k : Nat) (l : List ReqEntry) (h : ∀ e ∈ l, e.reqId ≠ k) : removeReq k l = l := by
  induction l <;> first | grind [removeReq] | grind (splits := 20) [removeReq, Option.isSome]
theorem removeReq_findReq_l (k : Nat) (l : List ReqEntry) (e : ReqEntry) (h : NoDupReqId l) (h2 : findReq k l = some e) : (removeReq k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupReqId, removeReq, findReq, removeReq_idn] | grind (splits := 20) [NoDupReqId, removeReq, findReq, removeReq_idn, Option.isSome]
theorem countRState_findReq_ge (st : ReqState) (k : Nat) (l : List ReqEntry) (e : ReqEntry) (h : findReq k l = some e) : ((if e.state == st then 1 else 0)) ≤ countRState st l := by
  induction l <;> first | grind [findReq, countRState] | grind (splits := 20) [findReq, countRState, Option.isSome]
theorem NoDupReqId_n_hh (l : List ReqEntry) : (NoDupReqId l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [NoDupReqId]
  | cons a0 t ih => simp only [NoDupReqId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupReqId_ap_id (a : ReqEntry) (l : List ReqEntry) (h : NoDupReqId l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupReqId (l ++ [a]) := by
  rw [NoDupReqId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setReqState_reqId_s_hh (reqId : Nat) (st : ReqState) (l : List ReqEntry) : ((setReqState reqId st l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [setReqState]
  | cons a0 t ih =>
    simp only [setReqState, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupReqId_setReqState_id (reqId : Nat) (st : ReqState) (l : List ReqEntry) (h : NoDupReqId l) : NoDupReqId (setReqState reqId st l) := by
  rw [NoDupReqId_n_hh] at h ⊢; exact h.sublist (setReqState_reqId_s_hh reqId st l)
theorem removeReq_reqId_s_hh (reqId : Nat) (l : List ReqEntry) : ((removeReq reqId l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [removeReq]
  | cons a0 t ih =>
    simp only [removeReq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupReqId_removeReq_id (reqId : Nat) (l : List ReqEntry) (h : NoDupReqId l) : NoDupReqId (removeReq reqId l) := by
  rw [NoDupReqId_n_hh] at h ⊢; exact h.sublist (removeReq_reqId_s_hh reqId l)
theorem countRState_findReq_fle (st : ReqState) (k0 : Nat) (l0 : List ReqEntry) (e0 : ReqEntry) (h : findReq k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countRState st l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; split at h
    · cases h; simp only [countRState]; omega
    · have := ih h; simp only [countRState]; omega
theorem countRState_removeReq_frm (st : ReqState) (k0 : Nat) (l0 : List ReqEntry) (e0 : ReqEntry) (h : findReq k0 l0 = some e0) : countRState st (removeReq k0 l0) + (if e0.state == st then 1 else 0) = countRState st l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; simp only [removeReq]; split at h
    · rename_i c; cases h; simp only [c, if_true, countRState]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countRState]; omega
theorem countNonCancelableInflight_findReq_fle  (k0 : Nat) (l0 : List ReqEntry) (e0 : ReqEntry) (h : findReq k0 l0 = some e0) : (if e0.state == .inflight && !e0.cancelable then 1 else 0) ≤ countNonCancelableInflight l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; split at h
    · cases h; simp only [countNonCancelableInflight]; omega
    · have := ih h; simp only [countNonCancelableInflight]; omega
theorem countNonCancelableInflight_removeReq_frm  (k0 : Nat) (l0 : List ReqEntry) (e0 : ReqEntry) (h : findReq k0 l0 = some e0) : countNonCancelableInflight (removeReq k0 l0) + (if e0.state == .inflight && !e0.cancelable then 1 else 0) = countNonCancelableInflight l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; simp only [removeReq]; split at h
    · rename_i c; cases h; simp only [c, if_true, countNonCancelableInflight]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countNonCancelableInflight]; omega
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem NoDupReqId_ReqEntry_reqId_uq_hh (l : List ReqEntry) (hn : NoDupReqId l) (x y : ReqEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupReqId_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem setReqState_yw (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (x : ReqEntry) (h : x ∈ setReqState reqId0 st0 l) : x ∈ l ∨ ∃ y ∈ l, y.reqId = reqId0 ∧ x = (fun w1 : ReqEntry => { w1 with state := st0 }) y := by
  induction l with
  | nil => simp [setReqState] at h
  | cons a0 t ih => simp only [setReqState] at h; grind
theorem setReqState_yz_hh (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (h : ∀ y ∈ l, y.reqId ≠ reqId0) : setReqState reqId0 st0 l = l := by
  induction l with
  | nil => simp [setReqState]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setReqState, *]
theorem setReqState_reqId_yk_hh (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (hf : ∀ y, ((fun w1 : ReqEntry => { w1 with state := st0 }) y).reqId = y.reqId) (hn : (l.map (·.reqId)).Nodup) (x : ReqEntry) (h : x ∈ setReqState reqId0 st0 l) : (x ∈ l ∧ x.reqId ≠ reqId0) ∨ ∃ y ∈ l, y.reqId = reqId0 ∧ x = (fun w1 : ReqEntry => { w1 with state := st0 }) y := by
  induction l with
  | nil => simp [setReqState] at h
  | cons a0 t ih => have hz := setReqState_yz_hh reqId0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setReqState] at h; grind
theorem countRState_setReqState_ym_hh (st0 : ReqState) (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (e : ReqEntry) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : countRState st0 (setReqState reqId0 st0 l) + countRState st0 [e] = countRState st0 l + countRState st0 [(fun w1 : ReqEntry => { w1 with state := st0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := setReqState_yz_hh reqId0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [setReqState, countRState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [setReqState, countRState, c] at *; omega
theorem countNonCancelableInflight_setReqState_ym_hh  (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (e : ReqEntry) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : countNonCancelableInflight  (setReqState reqId0 st0 l) + countNonCancelableInflight  [e] = countNonCancelableInflight  l + countNonCancelableInflight  [(fun w1 : ReqEntry => { w1 with state := st0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := setReqState_yz_hh reqId0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [setReqState, countNonCancelableInflight, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [setReqState, countNonCancelableInflight, c] at *; omega
theorem countNonCancelableInflight_setReqState_NoDupReqId_yp_hh  (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (e : ReqEntry) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) : countNonCancelableInflight  (setReqState reqId0 st0 l) + countNonCancelableInflight  [e] = countNonCancelableInflight  l + countNonCancelableInflight  [(fun w1 : ReqEntry => { w1 with state := st0 }) e] := by
  rw [NoDupReqId_n_hh] at hn; exact countNonCancelableInflight_setReqState_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countNonCancelableInflight_setReqState_NoDupReqId_yp_hh => countNonCancelableInflight  (setReqState reqId0 st0 l), e ∈ l
theorem setReqState_findReq_fs (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (hf : ∀ y, ((fun w1 : ReqEntry => { w1 with state := st0 }) y).reqId = y.reqId) : findReq reqId0 (setReqState reqId0 st0 l) = (findReq reqId0 l).map (fun w1 : ReqEntry => { w1 with state := st0 }) := by
  induction l with
  | nil => simp [setReqState, findReq]
  | cons a0 t ih => by_cases c : a0.reqId = reqId0 <;> simp [setReqState, findReq, c, hf, ih]
theorem setReqState_findReq_fo (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (j : Nat) (hf : ∀ y, ((fun w1 : ReqEntry => { w1 with state := st0 }) y).reqId = y.reqId) (hj : j ≠ reqId0) : findReq j (setReqState reqId0 st0 l) = findReq j l := by
  induction l with
  | nil => simp [setReqState, findReq]
  | cons a0 t ih => by_cases c : a0.reqId = reqId0 <;> by_cases c2 : a0.reqId = j <;> first | (simp [setReqState, findReq, c, c2, hf, ih]; done) | (simp [setReqState, findReq, c, c2, hf, ih] <;> simp_all; done) | grind [setReqState, findReq]
theorem setReqState_NoDupReqId_yi_hh (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (y : ReqEntry) (hn : NoDupReqId l) (h : y ∈ l) : (y ∈ setReqState reqId0 st0 l ∧ y.reqId ≠ reqId0) ∨ ((fun w1 : ReqEntry => { w1 with state := st0 }) y ∈ setReqState reqId0 st0 l ∧ y.reqId = reqId0) := by
  rw [NoDupReqId_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setReqState_yz_hh reqId0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.reqId = reqId0
      · exact Or.inr ⟨by simp [setReqState, c], c⟩
      · exact Or.inl ⟨by simp [setReqState, c], c⟩
    · by_cases c : a0.reqId = reqId0
      · have e : y.reqId ≠ reqId0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setReqState, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setReqState, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setReqState, c, q.1], q.2⟩
grind_pattern setReqState_NoDupReqId_yi_hh => setReqState reqId0 st0 l, y ∈ l
theorem setReqState_NoDupReqId_ye_hh (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (e x : ReqEntry) (hf : ∀ y, ((fun w1 : ReqEntry => { w1 with state := st0 }) y).reqId = y.reqId) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) (h : x ∈ setReqState reqId0 st0 l) : (x ∈ l ∧ x.reqId ≠ reqId0) ∨ x = (fun w1 : ReqEntry => { w1 with state := st0 }) e := by
  have q := hn; rw [NoDupReqId_n_hh] at q
  rcases setReqState_reqId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupReqId_ReqEntry_reqId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setReqState_NoDupReqId_ye_hh => x ∈ setReqState reqId0 st0 l, e ∈ l
theorem setReqState_NoDupReqId_yk (reqId0 : Nat) (st0 : ReqState) (l : List ReqEntry) (hf : ∀ y, ((fun w1 : ReqEntry => { w1 with state := st0 }) y).reqId = y.reqId) (hn : NoDupReqId l) (x : ReqEntry) (h : x ∈ setReqState reqId0 st0 l) : (x ∈ l ∧ x.reqId ≠ reqId0) ∨ ∃ y ∈ l, y.reqId = reqId0 ∧ x = (fun w1 : ReqEntry => { w1 with state := st0 }) y := by
  rw [NoDupReqId_n_hh] at hn; exact setReqState_reqId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findReq_pk_hh (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (h : findReq reqId0 l = some e) : e ∈ l ∧ (e.reqId == reqId0) := by
  induction l generalizing e with
  | nil => simp [findReq] at h
  | cons a0 t ih => first | grind [findReq] | (simp only [findReq] at h; (repeat' split at h) <;> grind)
grind_pattern findReq_pk_hh => findReq reqId0 l, some e
theorem findReq_pk (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (h : findReq reqId0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findReq] at h
  | cons a0 t ih => first | grind [findReq] | (simp only [findReq] at h; (repeat' split at h) <;> grind)
theorem countRState_ml_hh (st0 : ReqState) (l : List ReqEntry) (e : ReqEntry) (h : e ∈ l) : countRState st0 [e] ≤ countRState st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countRState]; omega
                    · have := ih g; simp only [countRState] at *; omega
grind_pattern countRState_ml_hh => countRState st0 l, e ∈ l
theorem countNonCancelableInflight_ml_hh  (l : List ReqEntry) (e : ReqEntry) (h : e ∈ l) : countNonCancelableInflight  [e] ≤ countNonCancelableInflight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countNonCancelableInflight]; omega
                    · have := ih g; simp only [countNonCancelableInflight] at *; omega
grind_pattern countNonCancelableInflight_ml_hh => countNonCancelableInflight  l, e ∈ l
theorem removeReq_rz_hh (reqId0 : Nat) (l : List ReqEntry) (h : ∀ y ∈ l, y.reqId ≠ reqId0) : removeReq reqId0 l = l := by
  induction l with
  | nil => simp [removeReq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeReq, *]
theorem removeReq_rk_hh (reqId0 : Nat) (l : List ReqEntry) (hn : (l.map (·.reqId)).Nodup) (x : ReqEntry) : x ∈ removeReq reqId0 l ↔ x ∈ l ∧ x.reqId ≠ reqId0 := by
  induction l with
  | nil => simp [removeReq]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeReq_rz_hh reqId0 t; have hm : ∀ y ∈ t, y.reqId ≠ a0.reqId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.reqId = reqId0
    · have w := hz (by rw [← c]; exact hm); simp [removeReq, c, w]; grind
    · simp [removeReq, c, i]; grind
theorem countRState_removeReq_rm_hh (st0 : ReqState) (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : countRState st0 (removeReq reqId0 l) + countRState st0 [e] = countRState st0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeReq_rz_hh reqId0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeReq, countRState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeReq, countRState, c] at *; omega
theorem countNonCancelableInflight_removeReq_rm_hh  (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : countNonCancelableInflight  (removeReq reqId0 l) + countNonCancelableInflight  [e] = countNonCancelableInflight  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeReq_rz_hh reqId0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeReq, countNonCancelableInflight, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeReq, countNonCancelableInflight, c] at *; omega
theorem List_length_removeReq_rm_hh  (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : List.length  (removeReq reqId0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeReq_rz_hh reqId0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeReq, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeReq, List.length_cons, c] at *; omega
theorem removeReq_NoDupReqId_ri (reqId0 : Nat) (l : List ReqEntry) (hn : NoDupReqId l) (x : ReqEntry) (h : x ∈ removeReq reqId0 l) : x ∈ l ∧ x.reqId ≠ reqId0 := by
  rw [NoDupReqId_n_hh] at hn; exact (removeReq_rk_hh _ l hn x).1 h
theorem countRState_removeReq_NoDupReqId_rp_hh (st0 : ReqState) (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) : countRState st0 (removeReq reqId0 l) + countRState st0 [e] = countRState st0 l := by
  rw [NoDupReqId_n_hh] at hn; exact countRState_removeReq_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countRState_removeReq_NoDupReqId_rp_hh => countRState st0 (removeReq reqId0 l), e ∈ l
theorem countNonCancelableInflight_removeReq_NoDupReqId_rp_hh  (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) : countNonCancelableInflight  (removeReq reqId0 l) + countNonCancelableInflight  [e] = countNonCancelableInflight  l := by
  rw [NoDupReqId_n_hh] at hn; exact countNonCancelableInflight_removeReq_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countNonCancelableInflight_removeReq_NoDupReqId_rp_hh => countNonCancelableInflight  (removeReq reqId0 l), e ∈ l
theorem List_length_removeReq_NoDupReqId_rp_hh  (reqId0 : Nat) (l : List ReqEntry) (e : ReqEntry) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) : List.length  (removeReq reqId0 l) + List.length  [e] = List.length  l := by
  rw [NoDupReqId_n_hh] at hn; exact List_length_removeReq_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeReq_NoDupReqId_rp_hh => List.length  (removeReq reqId0 l), e ∈ l
theorem countRState_removeReq_lx_hh (st1 : ReqState) (reqId0 : Nat) (l : List ReqEntry) : countRState st1 (removeReq reqId0 l) ≤ countRState st1 l := by
  induction l with
  | nil => simp [removeReq, countRState]
  | cons a0 t ih => simp only [removeReq, countRState]; (repeat' split) <;> simp_all [countRState] <;> omega
grind_pattern countRState_removeReq_lx_hh => countRState st1 (removeReq reqId0 l)
theorem NoDupReqId_pw_hh (l : List ReqEntry) : NoDupReqId l ↔ l.Pairwise (fun uu vv => uu.reqId ≠ vv.reqId) := by
  induction l with
  | nil => simp [NoDupReqId]
  | cons a t ih => first | (simp only [NoDupReqId, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupReqId]
    | cons c u =>
      simp only [NoDupReqId] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupReqId_sl_hh (l m : List ReqEntry) (h : m.Sublist l) (h2 : NoDupReqId l) : NoDupReqId m := by
  rw [NoDupReqId_pw_hh] at *; exact h2.sublist h
theorem NoDupReqId_tail_sq (l : List ReqEntry) (h : NoDupReqId l) : NoDupReqId l.tail := NoDupReqId_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupReqId_dropLast_sq (l : List ReqEntry) (h : NoDupReqId l) : NoDupReqId l.dropLast := NoDupReqId_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeReq_sb_hh (reqId0 : Nat) (l : List ReqEntry) : (removeReq reqId0 l).Sublist l := by
  induction l with
  | nil => simp [removeReq]
  | cons a0 t ih => simp only [removeReq]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupReqId_removeReq_sq (reqId0 : Nat) (l : List ReqEntry) (h : NoDupReqId l) : NoDupReqId (removeReq reqId0 l) := NoDupReqId_sl_hh _ _ (removeReq_sb_hh reqId0 l) h
--auto
theorem nd (l : List ReqEntry) : NoDupReqId l ↔ (l.map (fun p => p.reqId)).Nodup := by
  induction l with
  | nil => simp [NoDupReqId]
  | cons a t ih =>
    simp only [NoDupReqId, List.map_cons, List.nodup_cons, ih, List.mem_map]
    exact ⟨fun g => ⟨fun ⟨x, hx, e⟩ => g.1 x hx e.symm, g.2⟩, fun g => ⟨fun x hx e => g.1 ⟨x, hx, e.symm⟩, g.2⟩⟩
theorem sc (m : CancelMode) (b : Bool) (l : List ReqEntry) : (cancelScan m b l).1.map (fun p => p.reqId) = l.map (fun p => p.reqId) ∧ countRState .inflight (cancelScan m b l).1 + (cancelScan m b l).2 = countRState .inflight l ∧ countRState .cancelled (cancelScan m b l).1 = countRState .cancelled l + (cancelScan m b l).2 ∧ countRState .completed (cancelScan m b l).1 = countRState .completed l ∧ countNonCancelableInflight (cancelScan m b l).1 = countNonCancelableInflight l ∧ (b = false → (cancelScan m b l).2 ≤ 1) := by
  induction l with
  | nil => simp [cancelScan]
  | cons a t ih =>
    have e1 : (ReqState.inflight == ReqState.inflight) = true := rfl
    have e2 : (ReqState.cancelled == ReqState.inflight) = false := rfl
    have e3 : (ReqState.cancelled == ReqState.completed) = false := rfl
    have e4 : (ReqState.inflight == ReqState.completed) = false := rfl
    have e5 : (ReqState.cancelled == ReqState.cancelled) = true := rfl
    have e6 : (ReqState.inflight == ReqState.cancelled) = false := rfl
    have e7 : (ReqState.completed == ReqState.inflight) = false := rfl
    have e8 : (ReqState.completed == ReqState.cancelled) = false := rfl
    have e9 : (ReqState.completed == ReqState.completed) = true := rfl
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih
    simp only [cancelScan]; split
    · rename_i c; have c' : a.state = .inflight ∧ a.cancelable = true := by
        unfold reqMatches at c; split at c
        · rename_i d; simpa using d
        · cases c
      split
      · rename_i hb; subst hb; refine ⟨by simp only [List.map_cons, i1], ?_, ?_, ?_, ?_, fun g => by cases g⟩ <;> simp only [countRState, countNonCancelableInflight, c'.1, c'.2, e1, e2, e3, e4, e5, e6, e7, e8, e9, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.and_false, Bool.false_and] <;> omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_, fun _ => Nat.le_refl _⟩ <;> simp only [countRState, countNonCancelableInflight, c'.1, c'.2, e1, e2, e3, e4, e5, e6, e7, e8, e9, if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.and_false, Bool.false_and] <;> omega
    · refine ⟨by simp only [List.map_cons, i1], ?_, ?_, ?_, ?_, i6⟩ <;> simp only [countRState, countNonCancelableInflight] <;> omega
theorem sf (k : Nat) (l : List ReqEntry) (v : ReqEntry) (h : findReq k l = some v) (hi : v.state = .inflight) : countRState .inflight (setReqState k .completed l) + 1 = countRState .inflight l ∧ countRState .cancelled (setReqState k .completed l) = countRState .cancelled l ∧ countRState .completed (setReqState k .completed l) = countRState .completed l + 1 := by
  induction l with
  | nil => simp [findReq] at h
  | cons a t ih =>
    have e1 : (ReqState.inflight == ReqState.inflight) = true := rfl
    have e2 : (ReqState.cancelled == ReqState.inflight) = false := rfl
    have e3 : (ReqState.cancelled == ReqState.completed) = false := rfl
    have e4 : (ReqState.inflight == ReqState.completed) = false := rfl
    have e5 : (ReqState.cancelled == ReqState.cancelled) = true := rfl
    have e6 : (ReqState.inflight == ReqState.cancelled) = false := rfl
    have e7 : (ReqState.completed == ReqState.inflight) = false := rfl
    have e8 : (ReqState.completed == ReqState.cancelled) = false := rfl
    have e9 : (ReqState.completed == ReqState.completed) = true := rfl
    simp only [findReq] at h; simp only [setReqState]; split at h
    · rename_i c; cases h; rw [if_pos c]; refine ⟨?_, ?_, ?_⟩ <;> simp only [countRState, hi, e1, e2, e3, e4, e5, e6, e7, e8, e9, if_true, Bool.false_eq_true, if_false] <;> omega
    · rename_i c; rw [if_neg c]; have := ih h; simp only [countRState]; omega
--nohint nd
--nohint sc
--nohint sf

set_option maxHeartbeats 0 in
theorem step_ok (s : CancelState) (op : CancelOp) (h : ValidCancel s) : ValidCancel (stepCancel s op) := by
  simp only [ValidCancel] at h
  cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCancel]); (repeat' apply And.intro)))
  · grind [findReq, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, NoDupReqId_append, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, NoDupReqId_ap_id, findReq_pk, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq]
  · grind [findReq, countRState, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, countRState_app_add, findReq_pk]
  · grind [findReq, countRState, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, countRState_app_add, findReq_pk]
  · rename_i M _; have q := h.1; rw [nd] at q ⊢; rw [(sc _ _ _).1]; exact q
  · rename_i M _; have q := (sc M (modeCancelAll M) s.reqs).2.1; have z := h.2.1; omega
  · rename_i M _; have q := (sc M (modeCancelAll M) s.reqs).2.2; have z := h.2.2; omega
  · rename_i M _; have q := h.1; rw [nd] at q ⊢; rw [(sc _ _ _).1]; exact q
  · rename_i M _; have q := (sc M (modeCancelAll M) s.reqs).2.1; have z := h.2.1; omega
  · rename_i M _; have q := (sc M (modeCancelAll M) s.reqs).2.2; have z := h.2.2; omega
  · grind [findReq, setReqState, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, NoDupReqId_ap_id, NoDupReqId_setReqState_id, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq]
  · have q := sf _ _ _ (by assumption) (by have c := (by assumption : (_ == ReqState.inflight) = true); simpa using c); have z := h.2.1; omega
  · have q := sf _ _ _ (by assumption) (by have c := (by assumption : (_ == ReqState.inflight) = true); simpa using c); have z := h.2.2; omega
  · grind [findReq, removeReq, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, NoDupReqId_append, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, removeReq_idn, removeReq_findReq_l, NoDupReqId_ap_id, NoDupReqId_removeReq_id, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]
  · grind [findReq, removeReq, countRState, findReq_mem, findReq_none, findReq_isNone, removeReq_len, removeReq_mem, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, removeReq_idn, countRState_findReq_ge, countRState_findReq_fle, countRState_removeReq_frm, findReq_pk]
  · grind [findReq, removeReq, countRState, findReq_mem, findReq_none, findReq_isNone, removeReq_len, removeReq_mem, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, removeReq_idn, countRState_findReq_ge, countRState_findReq_fle, countRState_removeReq_frm, findReq_pk]
theorem run_ok (ops : List CancelOp) : ∀ s, ValidCancel s → ValidCancel (runCancel s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCancel (initCancel ) := by
  first | (simp [ValidCancel, initCancel, modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]; done) | grind [ValidCancel, initCancel, modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq] | (simp [ValidCancel, initCancel, modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]; omega)
theorem reach_ok  (ops : List CancelOp) : ValidCancel (runCancel (initCancel ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCancel (initCancel ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCancel, initCancel, modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]; done) | grind [ValidCancel, initCancel, modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq] | (simp [ValidCancel, initCancel, modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | rfl | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | rfl | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | rfl | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | rfl | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | rfl | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> first | rfl | grind [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]))
  · rename_i s m e; have q := (sc m (modeCancelAll m) s.reqs).2.2.2.2.2 e; simp only [stepCancel]; omega
  · exact (sc _ _ _).2.2.2.2.1
  · exact (sc _ _ _).2.2.2.1
  · rfl
  · (simp_all [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, initCancel, stepCancel, runCancel, ValidCancel, cancelWitnessTrace, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]; done)
  · (simp_all [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, initCancel, stepCancel, runCancel, ValidCancel, cancelWitnessTrace, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]; done)
  · (simp_all [modeCancelAll, reqMatches, cancelScan, findReq, setReqState, removeReq, countRState, countNonCancelableInflight, NoDupReqId, initCancel, stepCancel, runCancel, ValidCancel, cancelWitnessTrace, findReq_mem, findReq_none, findReq_isNone, findReq_uniq, countNonCancelableInflight_findReq_le, countNonCancelableInflight_removeReq, removeReq_len, removeReq_mem, NoDupReqId_removeReq, removeReq_ne, countNonCancelableInflight_append, NoDupReqId_append, setReqState_len_le, setReqState_len_eq, setReqState_key, NoDupReqId_setReqState_p, NoDupReqId_cat_reqId, findReq_gs, findReq_gn, removeReq_gm, removeReq_gk, removeReq_findReq_gl, countRState_app_add, countNonCancelableInflight_app_add, removeReq_idn, removeReq_findReq_l, countRState_findReq_ge, NoDupReqId_ap_id, NoDupReqId_setReqState_id, NoDupReqId_removeReq_id, countRState_findReq_fle, countRState_removeReq_frm, countNonCancelableInflight_findReq_fle, countNonCancelableInflight_removeReq_frm, setReqState_yw, setReqState_findReq_fs, setReqState_findReq_fo, setReqState_NoDupReqId_yk, findReq_pk, removeReq_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeReq_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
