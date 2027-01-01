/-
  AutoPrize (autoprize.org), problem linux-iouring-async-cancel-match-cqe-fsm
  Accepted 2026-12-31, proof id 60157, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findReq_mem (k : Nat) (l : List IoReq) (e : IoReq) (h : findReq k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_none (k : Nat) (l : List IoReq) (h : findReq k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_isNone (k : Nat) (l : List IoReq) (h : (findReq k l).isSome = false) : findReq k l = none := by
  induction l <;> first | grind [findReq, Option.isSome] | grind (splits := 20) [findReq, Option.isSome, Option.isSome]
theorem updateReq_mem (k : Nat) (fn : IoReq → IoReq) (l : List IoReq) (x : IoReq) (h : x ∈ updateReq k fn l) : x ∈ l ∨ ∃ e, findReq k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem updateReq_same (k : Nat) (fn : IoReq → IoReq) (l : List IoReq) (hf : ∀ e, (fn e).reqId = e.reqId) : findReq k (updateReq k fn l) = (findReq k l).map fn := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem updateReq_other (k j : Nat) (fn : IoReq → IoReq) (l : List IoReq) (hf : ∀ e, (fn e).reqId = e.reqId) (h : j ≠ k) : findReq j (updateReq k fn l) = findReq j l := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem sumCqes_updateReq (k : Nat) (fn : IoReq → IoReq) (l : List IoReq) (e : IoReq) (h : findReq k l = some e) : sumCqes (updateReq k fn l) + (e.cqePosted) = sumCqes l + ((fn e).cqePosted) := by
  induction l <;> first | grind [findReq, updateReq, sumCqes] | grind (splits := 20) [findReq, updateReq, sumCqes, Option.isSome]
theorem sumCqes_findReq_le (k : Nat) (l : List IoReq) (e : IoReq) (h : findReq k l = some e) : (e.cqePosted) ≤ sumCqes l := by
  induction l <;> first | grind [findReq, sumCqes] | grind (splits := 20) [findReq, sumCqes, Option.isSome]
theorem updateReq_length (k : Nat) (fn : IoReq → IoReq) (l : List IoReq) : (updateReq k fn l).length = l.length := by
  induction l <;> first | grind [updateReq] | grind (splits := 20) [updateReq, Option.isSome]
theorem sumCqes_append (l m : List IoReq) : sumCqes (l ++ m) = sumCqes l + sumCqes m := by
  induction l <;> first | grind [sumCqes] | grind (splits := 20) [sumCqes, Option.isSome]
theorem findReq_gs (rid : Nat) (l : List IoReq) (x : IoReq) (h : findReq rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_gn (rid : Nat) (l : List IoReq) (h : findReq rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem countStatus_app_add (st : ReqStatus) (l m : List IoReq) : countStatus st (l ++ m) = countStatus st l + countStatus st m := by
  induction l <;> first | grind [countStatus] | grind (splits := 20) [countStatus, Option.isSome]
theorem sumCqes_app_add  (l m : List IoReq) : sumCqes  (l ++ m) = sumCqes  l + sumCqes  m := by
  induction l <;> first | grind [sumCqes] | grind (splits := 20) [sumCqes, Option.isSome]
theorem countStatus_updateReq (st : ReqStatus) (k : Nat) (fn : IoReq → IoReq) (l : List IoReq) (e : IoReq) (h : findReq k l = some e) : countStatus st (updateReq k fn l) + ((if e.status == st then 1 else 0)) = countStatus st l + ((if (fn e).status == st then 1 else 0)) := by
  induction l <;> first | grind [findReq, updateReq, countStatus] | grind (splits := 20) [findReq, updateReq, countStatus, Option.isSome]
theorem countStatus_findReq_ge (st : ReqStatus) (k : Nat) (l : List IoReq) (e : IoReq) (h : findReq k l = some e) : ((if e.status == st then 1 else 0)) ≤ countStatus st l := by
  induction l <;> first | grind [findReq, countStatus] | grind (splits := 20) [findReq, countStatus, Option.isSome]
theorem noDupReqs_n_hh (l : List IoReq) : (noDupReqs l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [noDupReqs]
  | cons a0 t ih => simp only [noDupReqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupReqs_ap_id (a : IoReq) (l : List IoReq) (h : noDupReqs l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : noDupReqs (l ++ [a]) := by
  rw [noDupReqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateReq_reqId_s_hh (rid : Nat) (f : IoReq → IoReq) (l : List IoReq) (hf_f : ∀ x, (f x).reqId = x.reqId) : ((updateReq rid f l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [updateReq]
  | cons a0 t ih =>
    simp only [updateReq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupReqs_updateReq_id (rid : Nat) (f : IoReq → IoReq) (l : List IoReq) (hf_f : ∀ x, (f x).reqId = x.reqId) (h : noDupReqs l) : noDupReqs (updateReq rid f l) := by
  rw [noDupReqs_n_hh] at h ⊢; exact h.sublist (updateReq_reqId_s_hh rid f l hf_f)
theorem countStatus_findReq_fle (st : ReqStatus) (k0 : Nat) (l0 : List IoReq) (e0 : IoReq) (h : findReq k0 l0 = some e0) : (if e0.status == st then 1 else 0) ≤ countStatus st l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; split at h
    · cases h; simp only [countStatus]; omega
    · have := ih h; simp only [countStatus]; omega
theorem sumCqes_findReq_fle  (k0 : Nat) (l0 : List IoReq) (e0 : IoReq) (h : findReq k0 l0 = some e0) : e0.cqePosted ≤ sumCqes l0 := by
  induction l0 with
  | nil => simp [findReq] at h
  | cons a0 t0 ih =>
    simp only [findReq] at h; split at h
    · cases h; simp only [sumCqes]; omega
    · have := ih h; simp only [sumCqes]; omega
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
theorem noDupReqs_IoReq_reqId_uq_hh (l : List IoReq) (hn : noDupReqs l) (x y : IoReq) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [noDupReqs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateReq_yw (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (x : IoReq) (h : x ∈ updateReq rid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateReq] at h
  | cons a0 t ih => simp only [updateReq] at h; grind
theorem updateReq_yz_hh (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (h : ∀ y ∈ l, y.reqId ≠ rid0) : updateReq rid0 f0 l = l := by
  induction l with
  | nil => simp [updateReq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateReq, *]
theorem updateReq_reqId_yk_hh (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : (l.map (·.reqId)).Nodup) (x : IoReq) (h : x ∈ updateReq rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateReq] at h
  | cons a0 t ih => have hz := updateReq_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateReq] at h; grind
theorem countStatus_updateReq_ym_hh (st0 : ReqStatus) (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (e : IoReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : countStatus st0 (updateReq rid0 f0 l) + countStatus st0 [e] = countStatus st0 l + countStatus st0 [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateReq_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateReq, countStatus, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateReq, countStatus, c] at *; omega
theorem countStatus_updateReq_noDupReqs_yp_hh (st0 : ReqStatus) (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (e : IoReq) (hn : noDupReqs l) (hm : e ∈ l) (hk : e.reqId = rid0) : countStatus st0 (updateReq rid0 f0 l) + countStatus st0 [e] = countStatus st0 l + countStatus st0 [f0 e] := by
  rw [noDupReqs_n_hh] at hn; exact countStatus_updateReq_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countStatus_updateReq_noDupReqs_yp_hh => countStatus st0 (updateReq rid0 f0 l), e ∈ l
theorem sumCqes_updateReq_ym_hh  (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (e : IoReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : sumCqes  (updateReq rid0 f0 l) + sumCqes  [e] = sumCqes  l + sumCqes  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateReq_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateReq, sumCqes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateReq, sumCqes, c] at *; omega
theorem sumCqes_updateReq_noDupReqs_yp_hh  (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (e : IoReq) (hn : noDupReqs l) (hm : e ∈ l) (hk : e.reqId = rid0) : sumCqes  (updateReq rid0 f0 l) + sumCqes  [e] = sumCqes  l + sumCqes  [f0 e] := by
  rw [noDupReqs_n_hh] at hn; exact sumCqes_updateReq_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumCqes_updateReq_noDupReqs_yp_hh => sumCqes  (updateReq rid0 f0 l), e ∈ l
theorem updateReq_findReq_fs (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (hf : ∀ y, (f0 y).reqId = y.reqId) : findReq rid0 (updateReq rid0 f0 l) = (findReq rid0 l).map f0 := by
  induction l with
  | nil => simp [updateReq, findReq]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> simp [updateReq, findReq, c, hf, ih]
theorem updateReq_findReq_fo (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (j : Nat) (hf : ∀ y, (f0 y).reqId = y.reqId) (hj : j ≠ rid0) : findReq j (updateReq rid0 f0 l) = findReq j l := by
  induction l with
  | nil => simp [updateReq, findReq]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> by_cases c2 : a0.reqId = j <;> first | (simp [updateReq, findReq, c, c2, hf, ih]; done) | (simp [updateReq, findReq, c, c2, hf, ih] <;> simp_all; done) | grind [updateReq, findReq]
theorem updateReq_noDupReqs_yi_hh (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (y : IoReq) (hn : noDupReqs l) (h : y ∈ l) : (y ∈ updateReq rid0 f0 l ∧ y.reqId ≠ rid0) ∨ (f0 y ∈ updateReq rid0 f0 l ∧ y.reqId = rid0) := by
  rw [noDupReqs_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateReq_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.reqId = rid0
      · exact Or.inr ⟨by simp [updateReq, c], c⟩
      · exact Or.inl ⟨by simp [updateReq, c], c⟩
    · by_cases c : a0.reqId = rid0
      · have e : y.reqId ≠ rid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateReq, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateReq, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateReq, c, q.1], q.2⟩
grind_pattern updateReq_noDupReqs_yi_hh => updateReq rid0 f0 l, y ∈ l
theorem updateReq_noDupReqs_ye_hh (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (e x : IoReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : noDupReqs l) (hm : e ∈ l) (hk : e.reqId = rid0) (h : x ∈ updateReq rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ x = f0 e := by
  have q := hn; rw [noDupReqs_n_hh] at q
  rcases updateReq_reqId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupReqs_IoReq_reqId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateReq_noDupReqs_ye_hh => x ∈ updateReq rid0 f0 l, e ∈ l
theorem updateReq_noDupReqs_yk (rid0 : Nat) (f0 : IoReq → IoReq) (l : List IoReq) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : noDupReqs l) (x : IoReq) (h : x ∈ updateReq rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  rw [noDupReqs_n_hh] at hn; exact updateReq_reqId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findReq_pk_hh (rid0 : Nat) (l : List IoReq) (e : IoReq) (h : findReq rid0 l = some e) : e ∈ l ∧ (e.reqId == rid0) := by
  induction l generalizing e with
  | nil => simp [findReq] at h
  | cons a0 t ih => first | grind [findReq] | (simp only [findReq] at h; (repeat' split at h) <;> grind)
grind_pattern findReq_pk_hh => findReq rid0 l, some e
theorem findReq_pk (rid0 : Nat) (l : List IoReq) (e : IoReq) (h : findReq rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findReq] at h
  | cons a0 t ih => first | grind [findReq] | (simp only [findReq] at h; (repeat' split at h) <;> grind)
theorem countStatus_ml_hh (st0 : ReqStatus) (l : List IoReq) (e : IoReq) (h : e ∈ l) : countStatus st0 [e] ≤ countStatus st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countStatus]; omega
                    · have := ih g; simp only [countStatus] at *; omega
grind_pattern countStatus_ml_hh => countStatus st0 l, e ∈ l
theorem sumCqes_ml_hh  (l : List IoReq) (e : IoReq) (h : e ∈ l) : sumCqes  [e] ≤ sumCqes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumCqes]; omega
                    · have := ih g; simp only [sumCqes] at *; omega
grind_pattern sumCqes_ml_hh => sumCqes  l, e ∈ l
--auto
theorem nr (l : List IoReq) : noDupReqs l ↔ (l.map (fun r => r.reqId)).Nodup := by
  induction l with
  | nil => simp [noDupReqs]
  | cons a t ih =>
    simp only [noDupReqs, List.map_cons, List.nodup_cons, ih, List.mem_map]
    constructor
    · exact fun g => ⟨fun ⟨x, hx, e⟩ => g.1 x hx e, g.2⟩
    · exact fun g => ⟨fun x hx e => g.1 ⟨x, hx, e⟩, g.2⟩
theorem uq (l : List IoReq) (d : noDupReqs l) (x y : IoReq) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih => rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with g' | g'
                   · rw [g, g']
                   · rw [g] at e; exact absurd e.symm (d.1 y g')
                   · rw [g'] at e; exact absurd e (d.1 x g)
                   · exact ih d.2 g g'
theorem cs (m : CancelMatch) (b : Bool) (l : List IoReq) : (collectCancelIds m b l).Sublist (l.map (fun r => r.reqId)) ∧ ∀ i ∈ collectCancelIds m b l, ∃ x ∈ l, x.reqId = i ∧ x.status = .inflight ∧ matchesCancel m x = true := by
  induction l with
  | nil => simp [collectCancelIds]
  | cons a t ih =>
    have w : ∀ i ∈ collectCancelIds m b t, ∃ x ∈ a :: t, x.reqId = i ∧ x.status = .inflight ∧ matchesCancel m x = true := fun i hi => by obtain ⟨x, x1, x2⟩ := ih.2 i hi; exact ⟨x, List.mem_cons_of_mem _ x1, x2⟩
    simp only [collectCancelIds]; split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; split
      · rename_i z; subst z; exact ⟨ih.1.cons_cons _, List.forall_mem_cons.2 ⟨⟨a, by simp, rfl, c⟩, w⟩⟩
      · exact ⟨(List.nil_sublist _).cons_cons _, fun i hi => ⟨a, by simp, (List.mem_singleton.1 hi).symm, c⟩⟩
    · exact ⟨ih.1.cons _, w⟩
theorem c1 (m : CancelMatch) (l : List IoReq) : (collectCancelIds m false l).length ≤ 1 := by
  induction l with
  | nil => simp [collectCancelIds]
  | cons a t ih => simp only [collectCancelIds]; split
                   · simp
                   · exact ih
theorem ca (m : CancelMatch) (l : List IoReq) (x : IoReq) (h : x ∈ l) (s : x.status = .inflight) (c : matchesCancel m x = true) : x.reqId ∈ collectCancelIds m true l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [collectCancelIds]; rcases List.mem_cons.1 h with g | g
                   · rw [if_pos (by rw [← g]; simp [s, c])]; simp [g]
                   · split
                     · exact List.mem_cons_of_mem _ (ih g)
                     · exact ih g
theorem mi (ids : List Nat) (l : List IoReq) : (applyCancels ids l).map (fun r => r.reqId) = l.map (fun r => r.reqId) := by
  unfold applyCancels; rw [List.map_map]; apply List.map_congr_left; intro r _; simp only [Function.comp]; split <;> rfl
theorem cc (ids : List Nat) (l : List IoReq) (h : ∀ r ∈ l, r.reqId ∈ ids → r.status = .inflight ∧ r.cqePosted = 0) (n : Nat) (hn : n = ((l.map (fun r => r.reqId)).filter (fun i => ids.contains i)).length) :
    countStatus .inflight (applyCancels ids l) + n = countStatus .inflight l ∧ countStatus .completed (applyCancels ids l) = countStatus .completed l ∧ countStatus .cancelled (applyCancels ids l) = countStatus .cancelled l + n ∧ sumCqes (applyCancels ids l) = sumCqes l + n := by
  induction l generalizing n with
  | nil => subst hn; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a t ih =>
    have i := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) _ rfl; have j := h a (by simp); unfold applyCancels at i ⊢
    simp only [List.map_cons, sumCqes, countStatus]; rw [List.map_cons] at hn; by_cases c : ids.contains a.reqId = true
    · have k := j (by simpa using c); rw [List.filter_cons_of_pos (by exact c), List.length_cons] at hn; rw [if_pos c, k.1, k.2]
      have e1 : (ReqStatus.inflight == ReqStatus.inflight) = true := rfl
      have e2 : (ReqStatus.cancelled == ReqStatus.inflight) = false := rfl
      have e3 : (ReqStatus.cancelled == ReqStatus.completed) = false := rfl
      have e4 : (ReqStatus.inflight == ReqStatus.completed) = false := rfl
      have e5 : (ReqStatus.cancelled == ReqStatus.cancelled) = true := rfl
      have e6 : (ReqStatus.inflight == ReqStatus.cancelled) = false := rfl
      simp only [e1, e2, e3, e4, e5, e6, if_true, Bool.false_eq_true, if_false]; omega
    · rw [List.filter_cons_of_neg (by exact c)] at hn; rw [if_neg c]; omega
theorem cv (s : CancelState) (h : ValidCancel s) (m : CancelMatch) (b : Bool) : (∀ r ∈ s.reqs, r.reqId ∈ collectCancelIds m b s.reqs → r.status = .inflight ∧ matchesCancel m r = true) := by
  intro r hr hi; obtain ⟨x, x1, x2, x3⟩ := (cs m b s.reqs).2 _ hi; rw [← uq _ h.1 _ _ x1 hr x2]; exact x3
theorem cz (s : CancelState) (h : ValidCancel s) (m : CancelMatch) (b : Bool) :
    countStatus .inflight (applyCancels (collectCancelIds m b s.reqs) s.reqs) + (collectCancelIds m b s.reqs).length = countStatus .inflight s.reqs ∧ countStatus .completed (applyCancels (collectCancelIds m b s.reqs) s.reqs) = countStatus .completed s.reqs ∧ countStatus .cancelled (applyCancels (collectCancelIds m b s.reqs) s.reqs) = countStatus .cancelled s.reqs + (collectCancelIds m b s.reqs).length ∧ sumCqes (applyCancels (collectCancelIds m b s.reqs) s.reqs) = sumCqes s.reqs + (collectCancelIds m b s.reqs).length := by
  have k := cs m b s.reqs; have d := (nr _).1 h.1
  refine cc _ _ (fun r hr hi => ?_) _ (List.Perm.length_eq ?_)
  · have q := (cv s h m b r hr hi).1; exact ⟨q, ((h.2.1 r hr).1 q).1⟩
  · rw [List.perm_ext_iff_of_nodup (d.sublist k.1) (d.filter _)]; intro x; simp only [List.mem_filter, List.contains_iff_mem]; exact ⟨fun q => ⟨k.1.subset q, q⟩, fun q => q.2⟩
theorem fr (k : Nat) (l : List IoReq) (r : IoReq) (h : findReq k l = some r) : r ∈ l ∧ r.reqId = k := by
  induction l with
  | nil => simp [findReq] at h
  | cons a t ih => simp only [findReq] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem fa (k : Nat) (l q : List IoReq) (r : IoReq) (h : findReq k l = some r) : findReq k (l ++ q) = some r := by
  induction l with
  | nil => simp [findReq] at h
  | cons a t ih => simp only [findReq] at h; simp only [List.cons_append, findReq]; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem fm (k : Nat) (ids : List Nat) (n : k ∉ ids) (l : List IoReq) : findReq k (applyCancels ids l) = findReq k l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold applyCancels at ih ⊢; simp only [List.map_cons]; by_cases c : ids.contains a.reqId = true
    · have z : ¬ a.reqId = k := fun e => n (by rw [← e]; simpa using c)
      rw [if_pos c]; simp only [findReq]; rw [if_neg (by simpa using z), if_neg (by simpa using z)]; exact ih
    · rw [if_neg c]; simp only [findReq, ih]
theorem fu (k j : Nat) (f : IoReq → IoReq) (hf : ∀ x, (f x).reqId = x.reqId) (n : ¬ j = k) (l : List IoReq) : findReq k (updateReq j f l) = findReq k l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [updateReq]; split
    · rename_i c; have c' : ¬ a.reqId = k := by simp at c; rw [c]; exact n
      simp only [findReq, hf]; rw [if_neg (by simpa using c'), if_neg (by simpa using c')]
    · simp only [findReq, ih]
theorem p1 (s : CancelState) (h : ValidCancel s) (k : Nat) (r : IoReq) (e : findReq k s.reqs = some r) (n : r.status ≠ .inflight) (op : CancelOp) : findReq k (stepCancel s op).reqs = some r := by
  cases op with
  | submitReq i u f => simp only [stepCancel]; split
                       · exact fa _ _ _ _ e
                       · exact e
  | completeReq i => simp only [stepCancel]; split
                     · rename_i r' e'; split
                       · rename_i c; have z : ¬ i = k := by intro g; rw [g, e] at e'; cases e'; exact n (by simpa using c)
                         dsimp only; rw [fu k i _ (by intro _; rfl) z]; exact e
                       · exact e
                     · exact e
  | asyncCancel m b => simp only [stepCancel]; split
                       · exact e
                       · dsimp only; rw [fm]; exact e
                         intro g; have f := fr _ _ _ e; exact n (cv s h m b r f.1 (by rw [f.2]; exact g)).1
--nohint nr
--nohint uq
--nohint cs
--nohint c1
--nohint ca
--nohint mi
--nohint cc
--nohint cv
--nohint cz
--nohint fr
--nohint fa
--nohint fm
--nohint fu
--nohint p1

set_option maxHeartbeats 0 in
theorem step_ok (s : CancelState) (op : CancelOp) (h : ValidCancel s) : ValidCancel (stepCancel s op) := by
  have hv0 := h
  simp only [ValidCancel] at h
  cases op <;> (try simp only [stepCancel]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCancel]); (repeat' apply And.intro)))
  · grind [findReq, noDupReqs, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, noDupReqs_ap_id, findReq_pk]
  · grind [findReq, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [findReq, countStatus, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, countStatus_app_add, countStatus_findReq_ge, countStatus_findReq_fle, findReq_pk]
  · grind [findReq, countStatus, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, countStatus_app_add, countStatus_findReq_ge, countStatus_findReq_fle, findReq_pk]
  · grind [findReq, countStatus, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, countStatus_app_add, countStatus_findReq_ge, countStatus_findReq_fle, findReq_pk]
  · grind [findReq, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · omega
  · omega
  · grind [findReq, sumCqes, findReq_mem, findReq_none, findReq_isNone, sumCqes_findReq_le, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, sumCqes_findReq_fle, findReq_pk]
  · grind [findReq, updateReq, noDupReqs, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, noDupReqs_ap_id, noDupReqs_updateReq_id, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]
  · grind [findReq, updateReq, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · grind [findReq, updateReq, countStatus, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, countStatus_app_add, countStatus_updateReq, countStatus_findReq_ge, countStatus_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · grind [findReq, updateReq, countStatus, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, countStatus_app_add, countStatus_updateReq, countStatus_findReq_ge, countStatus_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · grind [findReq, updateReq, countStatus, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, countStatus_app_add, countStatus_updateReq, countStatus_findReq_ge, countStatus_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · grind [findReq, updateReq, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · grind [findReq, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, findReq_gs, findReq_gn, countStatus_updateReq, countStatus_findReq_ge, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · omega
  · grind [findReq, updateReq, sumCqes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · have q := h.1; rw [nr] at q ⊢; rw [mi]; exact q
  · grind [collectCancelIds, applyCancels]
  · rename_i m b _; have q := (cz s h m b).1; have w := h.2.2.1; omega
  · rename_i m b _; rw [(cz s h m b).2.1]; exact h.2.2.2.1
  · rename_i m b _; rw [(cz s h m b).2.2.1, ← h.2.2.2.2.1]
  · grind [collectCancelIds, applyCancels]
  · rename_i m b _; have q := (cz s h m b).1; have w := h.2.2.1; have w2 := h.2.2.2.2.2.2.1; omega
  · omega
  · rename_i m b _; rw [(cz s h m b).2.2.2, ← h.2.2.2.2.2.2.2.2]
theorem run_ok (ops : List CancelOp) : ∀ s, ValidCancel s → ValidCancel (runCancel s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCancel (initCancel ) := by
  first | (simp [ValidCancel, initCancel, matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done) | grind [ValidCancel, initCancel, matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk] | (simp [ValidCancel, initCancel, matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; omega)
theorem reach_ok  (ops : List CancelOp) : ValidCancel (runCancel (initCancel ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCancel (initCancel ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCancel, initCancel, matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done) | grind [ValidCancel, initCancel, matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk] | (simp [ValidCancel, initCancel, matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; omega))
  · rename_i s ops k r v e z; have n : r.status ≠ .inflight := by rcases z with z | z <;> rw [z] <;> decide
    have f := fr _ _ _ e; have w := v.2.1 r f.1
    refine ⟨r, ?_, rfl, by rcases z with z | z; exact (w.2.1 z).1; exact (w.2.2 z).1, rfl⟩
    clear f w z; induction ops generalizing s with
    | nil => exact e
    | cons a t ih => exact ih _ (step_ok _ _ v) (p1 s v k r e n a)
  · (simp_all [matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, initCancel, stepCancel, runCancel, ValidCancel, cancelWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done)
  · (simp_all [matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, initCancel, stepCancel, runCancel, ValidCancel, cancelWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done)
  · (simp_all [matchesCancel, findReq, updateReq, noDupReqs, countStatus, sumCqes, collectCancelIds, applyCancels, initCancel, stepCancel, runCancel, ValidCancel, cancelWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, countStatus_app_add, sumCqes_app_add, countStatus_updateReq, countStatus_findReq_ge, noDupReqs_ap_id, noDupReqs_updateReq_id, countStatus_findReq_fle, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done)
  · rename_i s m _; have := c1 m s.reqs; simp only [stepCancel]; split <;> dsimp only <;> omega
  · rename_i s m v r hr st; cases q : matchesCancel m r with
    | false => rfl
    | true =>
      exfalso; simp only [stepCancel] at hr; split at hr
      · rename_i c; have z := ca m _ r hr st q; rw [List.isEmpty_iff.1 c] at z; cases z
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 hr; split at e
        · rw [← e] at st; cases st
        · rename_i c; rw [e] at hx c; exact c (by simpa using ca m _ r hx st q)
  · rename_i s m b k r v e st q; refine ⟨r, ?_, st⟩; simp only [stepCancel]; split
    · exact e
    · dsimp only; rw [fm]; exact e
      intro g; have f := fr _ _ _ e; have z := (cv s v m b r f.1 (by rw [f.2]; exact g)).2; rw [q] at z; cases z
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
