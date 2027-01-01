/-
  AutoPrize (autoprize.org), problem linux-iouring-futex-wait-wake-cancel-fsm
  Accepted 2026-12-31, proof id 60093, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findWaiter_mem (k : Nat) (l : List FutexWaiter) (e : FutexWaiter) (h : findWaiter k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [findWaiter] | grind (splits := 20) [findWaiter, Option.isSome]
theorem findWaiter_none (k : Nat) (l : List FutexWaiter) (h : findWaiter k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [findWaiter] | grind (splits := 20) [findWaiter, Option.isSome]
theorem findWaiter_isNone (k : Nat) (l : List FutexWaiter) (h : (findWaiter k l).isSome = false) : findWaiter k l = none := by
  induction l <;> first | grind [findWaiter, Option.isSome] | grind (splits := 20) [findWaiter, Option.isSome, Option.isSome]
theorem findWaiter_uniq (l : List FutexWaiter) (e : FutexWaiter) (hn : NoDupReqId l) (h : e ∈ l) : findWaiter e.reqId l = some e := by
  induction l <;> first | grind [findWaiter, NoDupReqId] | grind (splits := 20) [findWaiter, NoDupReqId, Option.isSome]
theorem removeWaiter_len (k : Nat) (l : List FutexWaiter) (e : FutexWaiter) (h : findWaiter k l = some e) : (removeWaiter k l).length + 1 = l.length := by
  induction l <;> first | grind [findWaiter, removeWaiter] | grind (splits := 20) [findWaiter, removeWaiter, Option.isSome]
theorem removeWaiter_mem (k : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ removeWaiter k l) : x ∈ l := by
  induction l <;> first | grind [removeWaiter] | grind (splits := 20) [removeWaiter, Option.isSome]
theorem NoDupReqId_removeWaiter (k : Nat) (l : List FutexWaiter) (h : NoDupReqId l) : NoDupReqId (removeWaiter k l) := by
  induction l <;> first | grind [removeWaiter, NoDupReqId, removeWaiter_mem] | grind (splits := 20) [removeWaiter, NoDupReqId, removeWaiter_mem, Option.isSome]
theorem removeWaiter_ne (k : Nat) (l : List FutexWaiter) (x : FutexWaiter) (hn : NoDupReqId l) (h : x ∈ removeWaiter k l) : x.reqId ≠ k := by
  induction l <;> first | grind [removeWaiter, NoDupReqId, removeWaiter_mem] | grind (splits := 20) [removeWaiter, NoDupReqId, removeWaiter_mem, Option.isSome]
theorem NoDupReqId_append (l : List FutexWaiter) (a : FutexWaiter) (h : NoDupReqId l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupReqId (l ++ [a]) := by
  induction l <;> first | grind [NoDupReqId] | grind (splits := 20) [NoDupReqId, Option.isSome]
theorem setWaiterState_len_le (reqId : Nat) (st : WaiterState) (l : List FutexWaiter) : (setWaiterState reqId st l).length ≤ l.length := by
  induction l <;> first | grind [setWaiterState] | grind (splits := 20) [setWaiterState, Option.isSome]
theorem setWaiterState_len_eq (reqId : Nat) (st : WaiterState) (l : List FutexWaiter) : (setWaiterState reqId st l).length = l.length := by
  induction l <;> first | grind [setWaiterState] | grind (splits := 20) [setWaiterState, Option.isSome]
theorem setWaiterState_key (reqId : Nat) (st : WaiterState) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ setWaiterState reqId st l) : ∃ y ∈ l, y.reqId = x.reqId := by
  induction l <;> first | grind [setWaiterState] | grind (splits := 20) [setWaiterState, Option.isSome]
theorem NoDupReqId_setWaiterState_p (reqId : Nat) (st : WaiterState) (l : List FutexWaiter) (h : NoDupReqId l) : NoDupReqId (setWaiterState reqId st l) := by
  induction l <;> first | grind [setWaiterState, NoDupReqId, setWaiterState_key] | grind (splits := 20) [setWaiterState, NoDupReqId, setWaiterState_key, Option.isSome]
theorem NoDupReqId_cat_reqId (l m : List FutexWaiter) : NoDupReqId (l ++ m) ↔ NoDupReqId l ∧ NoDupReqId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.reqId ≠ y.reqId := by
  induction l <;> first | grind [NoDupReqId] | grind (splits := 20) [NoDupReqId, Option.isSome]
theorem findWaiter_gs (reqId : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : findWaiter reqId l = some x) : x ∈ l ∧ (x.reqId == reqId) := by
  induction l <;> first | grind [findWaiter] | grind (splits := 20) [findWaiter, Option.isSome]
theorem findWaiter_gn (reqId : Nat) (l : List FutexWaiter) (h : findWaiter reqId l = none) : ∀ x ∈ l, ¬(x.reqId == reqId) := by
  induction l <;> first | grind [findWaiter] | grind (splits := 20) [findWaiter, Option.isSome]
theorem removeWaiter_gm (reqId : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ removeWaiter reqId l) : x ∈ l := by
  induction l <;> first | grind [removeWaiter] | grind (splits := 20) [removeWaiter, Option.isSome]
theorem removeWaiter_gk (reqId : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ l) (hc : ¬(x.reqId == reqId)) : x ∈ removeWaiter reqId l := by
  induction l <;> first | grind [removeWaiter] | grind (splits := 20) [removeWaiter, Option.isSome]
theorem removeWaiter_findWaiter_gl (reqId : Nat) (l : List FutexWaiter) (h : (findWaiter reqId l).isSome = true) : (removeWaiter reqId l).length + 1 = l.length := by
  induction l <;> first | grind [removeWaiter, findWaiter, Option.isSome] | grind (splits := 20) [removeWaiter, findWaiter, Option.isSome, Option.isSome]
theorem countWState_app_add (st : WaiterState) (l m : List FutexWaiter) : countWState st (l ++ m) = countWState st l + countWState st m := by
  induction l <;> first | grind [countWState] | grind (splits := 20) [countWState, Option.isSome]
theorem removeWaiter_idn (k : Nat) (l : List FutexWaiter) (h : ∀ e ∈ l, e.reqId ≠ k) : removeWaiter k l = l := by
  induction l <;> first | grind [removeWaiter] | grind (splits := 20) [removeWaiter, Option.isSome]
theorem removeWaiter_findWaiter_l (k : Nat) (l : List FutexWaiter) (e : FutexWaiter) (h : NoDupReqId l) (h2 : findWaiter k l = some e) : (removeWaiter k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupReqId, removeWaiter, findWaiter, removeWaiter_idn] | grind (splits := 20) [NoDupReqId, removeWaiter, findWaiter, removeWaiter_idn, Option.isSome]
theorem countWState_findWaiter_ge (st : WaiterState) (k : Nat) (l : List FutexWaiter) (e : FutexWaiter) (h : findWaiter k l = some e) : ((if e.state == st then 1 else 0)) ≤ countWState st l := by
  induction l <;> first | grind [findWaiter, countWState] | grind (splits := 20) [findWaiter, countWState, Option.isSome]
theorem NoDupReqId_n_hh (l : List FutexWaiter) : (NoDupReqId l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [NoDupReqId]
  | cons a0 t ih => simp only [NoDupReqId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupReqId_ap_id (a : FutexWaiter) (l : List FutexWaiter) (h : NoDupReqId l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupReqId (l ++ [a]) := by
  rw [NoDupReqId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setWaiterState_reqId_s_hh (reqId : Nat) (st : WaiterState) (l : List FutexWaiter) : ((setWaiterState reqId st l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [setWaiterState]
  | cons a0 t ih =>
    simp only [setWaiterState, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupReqId_setWaiterState_id (reqId : Nat) (st : WaiterState) (l : List FutexWaiter) (h : NoDupReqId l) : NoDupReqId (setWaiterState reqId st l) := by
  rw [NoDupReqId_n_hh] at h ⊢; exact h.sublist (setWaiterState_reqId_s_hh reqId st l)
theorem removeWaiter_reqId_s_hh (reqId : Nat) (l : List FutexWaiter) : ((removeWaiter reqId l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [removeWaiter]
  | cons a0 t ih =>
    simp only [removeWaiter, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupReqId_removeWaiter_id (reqId : Nat) (l : List FutexWaiter) (h : NoDupReqId l) : NoDupReqId (removeWaiter reqId l) := by
  rw [NoDupReqId_n_hh] at h ⊢; exact h.sublist (removeWaiter_reqId_s_hh reqId l)
theorem countWState_findWaiter_fle (st : WaiterState) (k0 : Nat) (l0 : List FutexWaiter) (e0 : FutexWaiter) (h : findWaiter k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countWState st l0 := by
  induction l0 with
  | nil => simp [findWaiter] at h
  | cons a0 t0 ih =>
    simp only [findWaiter] at h; split at h
    · cases h; simp only [countWState]; omega
    · have := ih h; simp only [countWState]; omega
theorem countWState_removeWaiter_frm (st : WaiterState) (k0 : Nat) (l0 : List FutexWaiter) (e0 : FutexWaiter) (h : findWaiter k0 l0 = some e0) : countWState st (removeWaiter k0 l0) + (if e0.state == st then 1 else 0) = countWState st l0 := by
  induction l0 with
  | nil => simp [findWaiter] at h
  | cons a0 t0 ih =>
    simp only [findWaiter] at h; simp only [removeWaiter]; split at h
    · rename_i c; cases h; simp only [c, if_true, countWState]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countWState]; omega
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
theorem NoDupReqId_FutexWaiter_reqId_uq_hh (l : List FutexWaiter) (hn : NoDupReqId l) (x y : FutexWaiter) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupReqId_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem setWaiterState_yw (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ setWaiterState reqId0 st0 l) : x ∈ l ∨ ∃ y ∈ l, y.reqId = reqId0 ∧ x = (fun w1 : FutexWaiter => { w1 with state := st0 }) y := by
  induction l with
  | nil => simp [setWaiterState] at h
  | cons a0 t ih => simp only [setWaiterState] at h; grind
theorem setWaiterState_yz_hh (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (h : ∀ y ∈ l, y.reqId ≠ reqId0) : setWaiterState reqId0 st0 l = l := by
  induction l with
  | nil => simp [setWaiterState]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setWaiterState, *]
theorem setWaiterState_reqId_yk_hh (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (hf : ∀ y, ((fun w1 : FutexWaiter => { w1 with state := st0 }) y).reqId = y.reqId) (hn : (l.map (·.reqId)).Nodup) (x : FutexWaiter) (h : x ∈ setWaiterState reqId0 st0 l) : (x ∈ l ∧ x.reqId ≠ reqId0) ∨ ∃ y ∈ l, y.reqId = reqId0 ∧ x = (fun w1 : FutexWaiter => { w1 with state := st0 }) y := by
  induction l with
  | nil => simp [setWaiterState] at h
  | cons a0 t ih => have hz := setWaiterState_yz_hh reqId0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setWaiterState] at h; grind
theorem countWState_setWaiterState_ym_hh (st0 : WaiterState) (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (e : FutexWaiter) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : countWState st0 (setWaiterState reqId0 st0 l) + countWState st0 [e] = countWState st0 l + countWState st0 [(fun w1 : FutexWaiter => { w1 with state := st0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := setWaiterState_yz_hh reqId0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [setWaiterState, countWState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [setWaiterState, countWState, c] at *; omega
theorem setWaiterState_findWaiter_fs (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (hf : ∀ y, ((fun w1 : FutexWaiter => { w1 with state := st0 }) y).reqId = y.reqId) : findWaiter reqId0 (setWaiterState reqId0 st0 l) = (findWaiter reqId0 l).map (fun w1 : FutexWaiter => { w1 with state := st0 }) := by
  induction l with
  | nil => simp [setWaiterState, findWaiter]
  | cons a0 t ih => by_cases c : a0.reqId = reqId0 <;> simp [setWaiterState, findWaiter, c, hf, ih]
theorem setWaiterState_findWaiter_fo (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (j : Nat) (hf : ∀ y, ((fun w1 : FutexWaiter => { w1 with state := st0 }) y).reqId = y.reqId) (hj : j ≠ reqId0) : findWaiter j (setWaiterState reqId0 st0 l) = findWaiter j l := by
  induction l with
  | nil => simp [setWaiterState, findWaiter]
  | cons a0 t ih => by_cases c : a0.reqId = reqId0 <;> by_cases c2 : a0.reqId = j <;> first | (simp [setWaiterState, findWaiter, c, c2, hf, ih]; done) | (simp [setWaiterState, findWaiter, c, c2, hf, ih] <;> simp_all; done) | grind [setWaiterState, findWaiter]
theorem setWaiterState_NoDupReqId_yi_hh (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (y : FutexWaiter) (hn : NoDupReqId l) (h : y ∈ l) : (y ∈ setWaiterState reqId0 st0 l ∧ y.reqId ≠ reqId0) ∨ ((fun w1 : FutexWaiter => { w1 with state := st0 }) y ∈ setWaiterState reqId0 st0 l ∧ y.reqId = reqId0) := by
  rw [NoDupReqId_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setWaiterState_yz_hh reqId0 st0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.reqId = reqId0
      · exact Or.inr ⟨by simp [setWaiterState, c], c⟩
      · exact Or.inl ⟨by simp [setWaiterState, c], c⟩
    · by_cases c : a0.reqId = reqId0
      · have e : y.reqId ≠ reqId0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setWaiterState, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setWaiterState, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setWaiterState, c, q.1], q.2⟩
grind_pattern setWaiterState_NoDupReqId_yi_hh => setWaiterState reqId0 st0 l, y ∈ l
theorem setWaiterState_NoDupReqId_ye_hh (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (e x : FutexWaiter) (hf : ∀ y, ((fun w1 : FutexWaiter => { w1 with state := st0 }) y).reqId = y.reqId) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) (h : x ∈ setWaiterState reqId0 st0 l) : (x ∈ l ∧ x.reqId ≠ reqId0) ∨ x = (fun w1 : FutexWaiter => { w1 with state := st0 }) e := by
  have q := hn; rw [NoDupReqId_n_hh] at q
  rcases setWaiterState_reqId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupReqId_FutexWaiter_reqId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setWaiterState_NoDupReqId_ye_hh => x ∈ setWaiterState reqId0 st0 l, e ∈ l
theorem setWaiterState_NoDupReqId_yk (reqId0 : Nat) (st0 : WaiterState) (l : List FutexWaiter) (hf : ∀ y, ((fun w1 : FutexWaiter => { w1 with state := st0 }) y).reqId = y.reqId) (hn : NoDupReqId l) (x : FutexWaiter) (h : x ∈ setWaiterState reqId0 st0 l) : (x ∈ l ∧ x.reqId ≠ reqId0) ∨ ∃ y ∈ l, y.reqId = reqId0 ∧ x = (fun w1 : FutexWaiter => { w1 with state := st0 }) y := by
  rw [NoDupReqId_n_hh] at hn; exact setWaiterState_reqId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findWaiter_pk_hh (reqId0 : Nat) (l : List FutexWaiter) (e : FutexWaiter) (h : findWaiter reqId0 l = some e) : e ∈ l ∧ (e.reqId == reqId0) := by
  induction l generalizing e with
  | nil => simp [findWaiter] at h
  | cons a0 t ih => first | grind [findWaiter] | (simp only [findWaiter] at h; (repeat' split at h) <;> grind)
grind_pattern findWaiter_pk_hh => findWaiter reqId0 l, some e
theorem findWaiter_pk (reqId0 : Nat) (l : List FutexWaiter) (e : FutexWaiter) (h : findWaiter reqId0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findWaiter] at h
  | cons a0 t ih => first | grind [findWaiter] | (simp only [findWaiter] at h; (repeat' split at h) <;> grind)
theorem countWState_ml_hh (st0 : WaiterState) (l : List FutexWaiter) (e : FutexWaiter) (h : e ∈ l) : countWState st0 [e] ≤ countWState st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countWState]; omega
                    · have := ih g; simp only [countWState] at *; omega
grind_pattern countWState_ml_hh => countWState st0 l, e ∈ l
theorem removeWaiter_rz_hh (reqId0 : Nat) (l : List FutexWaiter) (h : ∀ y ∈ l, y.reqId ≠ reqId0) : removeWaiter reqId0 l = l := by
  induction l with
  | nil => simp [removeWaiter]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeWaiter, *]
theorem removeWaiter_rk_hh (reqId0 : Nat) (l : List FutexWaiter) (hn : (l.map (·.reqId)).Nodup) (x : FutexWaiter) : x ∈ removeWaiter reqId0 l ↔ x ∈ l ∧ x.reqId ≠ reqId0 := by
  induction l with
  | nil => simp [removeWaiter]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeWaiter_rz_hh reqId0 t; have hm : ∀ y ∈ t, y.reqId ≠ a0.reqId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.reqId = reqId0
    · have w := hz (by rw [← c]; exact hm); simp [removeWaiter, c, w]; grind
    · simp [removeWaiter, c, i]; grind
theorem countWState_removeWaiter_rm_hh (st0 : WaiterState) (reqId0 : Nat) (l : List FutexWaiter) (e : FutexWaiter) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : countWState st0 (removeWaiter reqId0 l) + countWState st0 [e] = countWState st0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeWaiter_rz_hh reqId0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeWaiter, countWState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeWaiter, countWState, c] at *; omega
theorem List_length_removeWaiter_rm_hh  (reqId0 : Nat) (l : List FutexWaiter) (e : FutexWaiter) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = reqId0) : List.length  (removeWaiter reqId0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeWaiter_rz_hh reqId0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeWaiter, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = reqId0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeWaiter, List.length_cons, c] at *; omega
theorem removeWaiter_NoDupReqId_ri (reqId0 : Nat) (l : List FutexWaiter) (hn : NoDupReqId l) (x : FutexWaiter) (h : x ∈ removeWaiter reqId0 l) : x ∈ l ∧ x.reqId ≠ reqId0 := by
  rw [NoDupReqId_n_hh] at hn; exact (removeWaiter_rk_hh _ l hn x).1 h
theorem countWState_removeWaiter_NoDupReqId_rp_hh (st0 : WaiterState) (reqId0 : Nat) (l : List FutexWaiter) (e : FutexWaiter) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) : countWState st0 (removeWaiter reqId0 l) + countWState st0 [e] = countWState st0 l := by
  rw [NoDupReqId_n_hh] at hn; exact countWState_removeWaiter_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countWState_removeWaiter_NoDupReqId_rp_hh => countWState st0 (removeWaiter reqId0 l), e ∈ l
theorem List_length_removeWaiter_NoDupReqId_rp_hh  (reqId0 : Nat) (l : List FutexWaiter) (e : FutexWaiter) (hn : NoDupReqId l) (hm : e ∈ l) (hk : e.reqId = reqId0) : List.length  (removeWaiter reqId0 l) + List.length  [e] = List.length  l := by
  rw [NoDupReqId_n_hh] at hn; exact List_length_removeWaiter_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeWaiter_NoDupReqId_rp_hh => List.length  (removeWaiter reqId0 l), e ∈ l
theorem countWState_removeWaiter_lx_hh (st1 : WaiterState) (reqId0 : Nat) (l : List FutexWaiter) : countWState st1 (removeWaiter reqId0 l) ≤ countWState st1 l := by
  induction l with
  | nil => simp [removeWaiter, countWState]
  | cons a0 t ih => simp only [removeWaiter, countWState]; (repeat' split) <;> simp_all [countWState] <;> omega
grind_pattern countWState_removeWaiter_lx_hh => countWState st1 (removeWaiter reqId0 l)
theorem NoDupReqId_pw_hh (l : List FutexWaiter) : NoDupReqId l ↔ l.Pairwise (fun uu vv => uu.reqId ≠ vv.reqId) := by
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
theorem NoDupReqId_sl_hh (l m : List FutexWaiter) (h : m.Sublist l) (h2 : NoDupReqId l) : NoDupReqId m := by
  rw [NoDupReqId_pw_hh] at *; exact h2.sublist h
theorem NoDupReqId_tail_sq (l : List FutexWaiter) (h : NoDupReqId l) : NoDupReqId l.tail := NoDupReqId_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupReqId_dropLast_sq (l : List FutexWaiter) (h : NoDupReqId l) : NoDupReqId l.dropLast := NoDupReqId_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeWaiter_sb_hh (reqId0 : Nat) (l : List FutexWaiter) : (removeWaiter reqId0 l).Sublist l := by
  induction l with
  | nil => simp [removeWaiter]
  | cons a0 t ih => simp only [removeWaiter]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupReqId_removeWaiter_sq (reqId0 : Nat) (l : List FutexWaiter) (h : NoDupReqId l) : NoDupReqId (removeWaiter reqId0 l) := NoDupReqId_sl_hh _ _ (removeWaiter_sb_hh reqId0 l) h
--auto
theorem nr (l : List FutexWaiter) : NoDupReqId l ↔ (l.map (fun w => w.reqId)).Nodup := by
  induction l with
  | nil => simp [NoDupReqId]
  | cons a t ih => simp only [NoDupReqId, List.map_cons, List.nodup_cons, ih]; refine and_congr ?_ Iff.rfl; simp only [List.mem_map, not_exists, not_and]; exact ⟨fun q x hx e => q x hx e.symm, fun q x hx e => q x hx e.symm⟩
theorem ww (u m : Nat) (l : List FutexWaiter) : ∀ b, (wakeWaiters u m b l).1.map (fun w => w.reqId) = l.map (fun w => w.reqId) ∧ (∀ x ∈ (wakeWaiters u m b l).1, ∃ y ∈ l, x.bitset = y.bitset) ∧ countWState .armed (wakeWaiters u m b l).1 + (wakeWaiters u m b l).2 = countWState .armed l ∧ countWState .woken (wakeWaiters u m b l).1 = countWState .woken l + (wakeWaiters u m b l).2 ∧ countWState .cancelled (wakeWaiters u m b l).1 = countWState .cancelled l ∧ (wakeWaiters u m b l).2 ≤ b := by
  induction l with
  | nil => intro b; cases b <;> simp [wakeWaiters, countWState]
  | cons a t ih =>
    intro b; cases b with
    | zero => refine ⟨rfl, fun x hx => ⟨x, hx, rfl⟩, rfl, rfl, rfl, Nat.le_refl _⟩
    | succ b =>
      simp only [wakeWaiters]; split
      · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; have c1 := c.1.1; have i := ih b
        refine ⟨by simp [i.1], fun x hx => ?_, ?_, ?_, ?_, by simp only; omega⟩
        · rcases List.mem_cons.1 hx with g | g
          · exact ⟨a, by simp, by rw [g]⟩
          · obtain ⟨y, h1, h2⟩ := i.2.1 x g; exact ⟨y, by simp [h1], h2⟩
        · have := i.2.2.1; simp [countWState, c1]; omega
        · have := i.2.2.2.1; simp [countWState, c1]; omega
        · have := i.2.2.2.2.1; simp [countWState, c1]; omega
      · have i := ih (b+1); refine ⟨by simp [i.1], fun x hx => ?_, ?_, ?_, ?_, i.2.2.2.2.2⟩
        · rcases List.mem_cons.1 hx with g | g
          · exact ⟨a, by simp, by rw [g]⟩
          · obtain ⟨y, h1, h2⟩ := i.2.1 x g; exact ⟨y, by simp [h1], h2⟩
        · have := i.2.2.1; simp only [countWState]; omega
        · have := i.2.2.2.1; simp only [countWState]; omega
        · have := i.2.2.2.2.1; simp only [countWState]; omega
theorem sw (k : Nat) (l : List FutexWaiter) (w : FutexWaiter) (h : findWaiter k l = some w) (hw : (w.state == .armed) = true) : (∀ x ∈ setWaiterState k .cancelled l, ∃ y ∈ l, x.bitset = y.bitset) ∧ countWState .armed (setWaiterState k .cancelled l) + 1 = countWState .armed l ∧ countWState .woken (setWaiterState k .cancelled l) = countWState .woken l ∧ countWState .cancelled (setWaiterState k .cancelled l) = countWState .cancelled l + 1 := by
  simp only [beq_iff_eq] at hw
  induction l with
  | nil => simp [findWaiter] at h
  | cons a t ih =>
    simp only [findWaiter] at h; simp only [setWaiterState]; split at h
    · rename_i c; rw [if_pos c]; cases h; refine ⟨fun x hx => ?_, by simp [countWState, hw]; omega, by simp [countWState, hw], by simp [countWState, hw]; omega⟩
      rcases List.mem_cons.1 hx with g | g
      · exact ⟨_, List.mem_cons_self, by rw [g]⟩
      · exact ⟨x, by simp [g], rfl⟩
    · rename_i c; rw [if_neg c]; have i := ih h; refine ⟨fun x hx => ?_, by have := i.2.1; simp only [countWState]; omega, by have := i.2.2.1; simp only [countWState]; omega, by have := i.2.2.2; simp only [countWState]; omega⟩
      rcases List.mem_cons.1 hx with g | g
      · exact ⟨a, by simp, by rw [g]⟩
      · obtain ⟨y, h1, h2⟩ := i.1 x g; exact ⟨y, by simp [h1], h2⟩
--nohint nr
--nohint ww
--nohint sw

set_option maxHeartbeats 0 in
theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro)))
  · grind [findWaiter, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, NoDupReqId_append, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, NoDupReqId_ap_id, findWaiter_pk, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq]
  · grind [findWaiter, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_gs, findWaiter_gn, findWaiter_pk]
  · grind [findWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_gs, findWaiter_gn, countWState_app_add, findWaiter_pk]
  · grind [findWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_gs, findWaiter_gn, countWState_app_add, findWaiter_pk]
  · grind [findWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_gs, findWaiter_gn, countWState_app_add, findWaiter_pk]
  · rw [nr, (ww _ _ _ _).1]; exact (nr _).1 h.1
  · intro x hx; obtain ⟨y, h1, h2⟩ := (ww _ _ _ _).2.1 x hx; rw [h2]; exact h.2.1 y h1
  · rename_i u m b _; have q := (ww u m s.waiters b).2.2; have := h.2.2.1; omega
  · rename_i u m b _; have q := (ww u m s.waiters b).2.2; have := h.2.2.2.1; omega
  · rename_i u m b _; have q := (ww u m s.waiters b).2.2; have := h.2.2.2.2; omega
  · grind [findWaiter, setWaiterState, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq]
  · intro x hx; obtain ⟨y, h1, h2⟩ := (sw _ _ _ (by assumption) (by assumption)).1 x hx; rw [h2]; exact h.2.1 y h1
  · have q := (sw _ _ _ (by assumption) (by assumption)).2; have := h.2.2.1; omega
  · have q := (sw _ _ _ (by assumption) (by assumption)).2; have := h.2.2.2.1; omega
  · have q := (sw _ _ _ (by assumption) (by assumption)).2; have := h.2.2.2.2; omega
  · grind [findWaiter, removeWaiter, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, removeWaiter_idn, removeWaiter_findWaiter_l, NoDupReqId_ap_id, NoDupReqId_removeWaiter_id, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]
  · grind [findWaiter, removeWaiter, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, removeWaiter_idn, findWaiter_pk]
  · grind [findWaiter, removeWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, countWState_findWaiter_ge, countWState_findWaiter_fle, countWState_removeWaiter_frm, findWaiter_pk]
  · grind [findWaiter, removeWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, countWState_findWaiter_ge, countWState_findWaiter_fle, countWState_removeWaiter_frm, findWaiter_pk]
  · grind [findWaiter, removeWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, countWState_findWaiter_ge, countWState_findWaiter_fle, countWState_removeWaiter_frm, findWaiter_pk]
  · grind [findWaiter, removeWaiter, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, removeWaiter_idn, removeWaiter_findWaiter_l, NoDupReqId_ap_id, NoDupReqId_removeWaiter_id, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]
  · grind [findWaiter, removeWaiter, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, removeWaiter_idn, findWaiter_pk]
  · grind [findWaiter, removeWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, countWState_findWaiter_ge, countWState_findWaiter_fle, countWState_removeWaiter_frm, findWaiter_pk]
  · grind [findWaiter, removeWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, countWState_findWaiter_ge, countWState_findWaiter_fle, countWState_removeWaiter_frm, findWaiter_pk]
  · grind [findWaiter, removeWaiter, countWState, findWaiter_mem, findWaiter_none, findWaiter_isNone, removeWaiter_len, removeWaiter_mem, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, countWState_findWaiter_ge, countWState_findWaiter_fle, countWState_removeWaiter_frm, findWaiter_pk]
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done) | grind [ValidFutex, initFutex, findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq] | (simp [ValidFutex, initFutex, findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done) | grind [ValidFutex, initFutex, findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq] | (simp [ValidFutex, initFutex, findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]))
  · rfl
  · rfl
  · rfl
  · simp only [stepFutex]; split
    · exact Nat.add_le_add_left (ww _ _ _ _).2.2.2.2.2 _
    · exact Nat.le_add_right _ _
  · (simp_all [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done)
  · (simp_all [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done)
  · (simp_all [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done)
  · (simp_all [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done)
  · (simp_all [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done)
  · (simp_all [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done)
  · (simp_all [findWaiter, setWaiterState, removeWaiter, countWState, wakeWaiters, NoDupReqId, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findWaiter_mem, findWaiter_none, findWaiter_isNone, findWaiter_uniq, removeWaiter_len, removeWaiter_mem, NoDupReqId_removeWaiter, removeWaiter_ne, NoDupReqId_append, setWaiterState_len_le, setWaiterState_len_eq, setWaiterState_key, NoDupReqId_setWaiterState_p, NoDupReqId_cat_reqId, findWaiter_gs, findWaiter_gn, removeWaiter_gm, removeWaiter_gk, removeWaiter_findWaiter_gl, countWState_app_add, removeWaiter_idn, removeWaiter_findWaiter_l, countWState_findWaiter_ge, NoDupReqId_ap_id, NoDupReqId_setWaiterState_id, NoDupReqId_removeWaiter_id, countWState_findWaiter_fle, countWState_removeWaiter_frm, setWaiterState_yw, setWaiterState_findWaiter_fs, setWaiterState_findWaiter_fo, setWaiterState_NoDupReqId_yk, findWaiter_pk, removeWaiter_NoDupReqId_ri, NoDupReqId_tail_sq, NoDupReqId_dropLast_sq, NoDupReqId_removeWaiter_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
