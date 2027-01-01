/-
  AutoPrize (autoprize.org), problem linux-iouring-msg-ring-cqe-overflow-fsm
  Accepted 2026-12-31, proof id 60017, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findRing_mem (k : Nat) (l : List UringCtx) (e : UringCtx) (h : findRing k l = some e) : e ∈ l ∧ e.ringId = k := by
  induction l <;> first | grind [findRing] | grind (splits := 20) [findRing, Option.isSome]
theorem findRing_none (k : Nat) (l : List UringCtx) (h : findRing k l = none) : ∀ e ∈ l, e.ringId ≠ k := by
  induction l <;> first | grind [findRing] | grind (splits := 20) [findRing, Option.isSome]
theorem findRing_isNone (k : Nat) (l : List UringCtx) (h : (findRing k l).isSome = false) : findRing k l = none := by
  induction l <;> first | grind [findRing, Option.isSome] | grind (splits := 20) [findRing, Option.isSome, Option.isSome]
theorem updateRing_mem (k : Nat) (fn : UringCtx → UringCtx) (l : List UringCtx) (x : UringCtx) (h : x ∈ updateRing k fn l) : x ∈ l ∨ ∃ e, findRing k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findRing, updateRing] | grind (splits := 20) [findRing, updateRing, Option.isSome]
theorem updateRing_same (k : Nat) (fn : UringCtx → UringCtx) (l : List UringCtx) (hf : ∀ e, (fn e).ringId = e.ringId) : findRing k (updateRing k fn l) = (findRing k l).map fn := by
  induction l <;> first | grind [findRing, updateRing] | grind (splits := 20) [findRing, updateRing, Option.isSome]
theorem updateRing_other (k j : Nat) (fn : UringCtx → UringCtx) (l : List UringCtx) (hf : ∀ e, (fn e).ringId = e.ringId) (h : j ≠ k) : findRing j (updateRing k fn l) = findRing j l := by
  induction l <;> first | grind [findRing, updateRing] | grind (splits := 20) [findRing, updateRing, Option.isSome]
theorem sumInjected_updateRing (k : Nat) (fn : UringCtx → UringCtx) (l : List UringCtx) (e : UringCtx) (h : findRing k l = some e) : sumInjected (updateRing k fn l) + (e.totalInjected) = sumInjected l + ((fn e).totalInjected) := by
  induction l <;> first | grind [findRing, updateRing, sumInjected] | grind (splits := 20) [findRing, updateRing, sumInjected, Option.isSome]
theorem sumInjected_findRing_le (k : Nat) (l : List UringCtx) (e : UringCtx) (h : findRing k l = some e) : (e.totalInjected) ≤ sumInjected l := by
  induction l <;> first | grind [findRing, sumInjected] | grind (splits := 20) [findRing, sumInjected, Option.isSome]
theorem updateRing_length (k : Nat) (fn : UringCtx → UringCtx) (l : List UringCtx) : (updateRing k fn l).length = l.length := by
  induction l <;> first | grind [updateRing] | grind (splits := 20) [updateRing, Option.isSome]
theorem sumInjected_append (l m : List UringCtx) : sumInjected (l ++ m) = sumInjected l + sumInjected m := by
  induction l <;> first | grind [sumInjected] | grind (splits := 20) [sumInjected, Option.isSome]
theorem findRing_gs (rid : Nat) (l : List UringCtx) (x : UringCtx) (h : findRing rid l = some x) : x ∈ l ∧ (x.ringId == rid) := by
  induction l <;> first | grind [findRing] | grind (splits := 20) [findRing, Option.isSome]
theorem findRing_gn (rid : Nat) (l : List UringCtx) (h : findRing rid l = none) : ∀ x ∈ l, ¬(x.ringId == rid) := by
  induction l <;> first | grind [findRing] | grind (splits := 20) [findRing, Option.isSome]
theorem sumInjected_app_add  (l m : List UringCtx) : sumInjected  (l ++ m) = sumInjected  l + sumInjected  m := by
  induction l <;> first | grind [sumInjected] | grind (splits := 20) [sumInjected, Option.isSome]
theorem noDupRings_n_hh (l : List UringCtx) : (noDupRings l) ↔ (l.map (·.ringId)).Nodup := by
  induction l with
  | nil => simp [noDupRings]
  | cons a0 t ih => simp only [noDupRings, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupRings_ap_id (a : UringCtx) (l : List UringCtx) (h : noDupRings l) (h2 : ∀ x ∈ l, x.ringId ≠ a.ringId) : noDupRings (l ++ [a]) := by
  rw [noDupRings_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateRing_ringId_s_hh (rid : Nat) (f : UringCtx → UringCtx) (l : List UringCtx) (hf_f : ∀ x, (f x).ringId = x.ringId) : ((updateRing rid f l).map (·.ringId)).Sublist (l.map (·.ringId)) := by
  induction l with
  | nil => simp [updateRing]
  | cons a0 t ih =>
    simp only [updateRing, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupRings_updateRing_id (rid : Nat) (f : UringCtx → UringCtx) (l : List UringCtx) (hf_f : ∀ x, (f x).ringId = x.ringId) (h : noDupRings l) : noDupRings (updateRing rid f l) := by
  rw [noDupRings_n_hh] at h ⊢; exact h.sublist (updateRing_ringId_s_hh rid f l hf_f)
theorem sumInjected_findRing_fle  (k0 : Nat) (l0 : List UringCtx) (e0 : UringCtx) (h : findRing k0 l0 = some e0) : e0.totalInjected ≤ sumInjected l0 := by
  induction l0 with
  | nil => simp [findRing] at h
  | cons a0 t0 ih =>
    simp only [findRing] at h; split at h
    · cases h; simp only [sumInjected]; omega
    · have := ih h; simp only [sumInjected]; omega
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
theorem noDupRings_UringCtx_ringId_uq_hh (l : List UringCtx) (hn : noDupRings l) (x y : UringCtx) (hx : x ∈ l) (hy : y ∈ l) (e : x.ringId = y.ringId) : x = y := by
  rw [noDupRings_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateRing_yw (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (x : UringCtx) (h : x ∈ updateRing rid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.ringId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateRing] at h
  | cons a0 t ih => simp only [updateRing] at h; grind
theorem updateRing_yz_hh (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (h : ∀ y ∈ l, y.ringId ≠ rid0) : updateRing rid0 f0 l = l := by
  induction l with
  | nil => simp [updateRing]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateRing, *]
theorem updateRing_ringId_yk_hh (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (hf : ∀ y, (f0 y).ringId = y.ringId) (hn : (l.map (·.ringId)).Nodup) (x : UringCtx) (h : x ∈ updateRing rid0 f0 l) : (x ∈ l ∧ x.ringId ≠ rid0) ∨ ∃ y ∈ l, y.ringId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateRing] at h
  | cons a0 t ih => have hz := updateRing_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateRing] at h; grind
theorem sumInjected_updateRing_ym_hh  (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (e : UringCtx) (hn : (l.map (·.ringId)).Nodup) (hm : e ∈ l) (hk : e.ringId = rid0) : sumInjected  (updateRing rid0 f0 l) + sumInjected  [e] = sumInjected  l + sumInjected  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateRing_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateRing, sumInjected, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ringId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateRing, sumInjected, c] at *; omega
theorem sumInjected_updateRing_noDupRings_yp_hh  (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (e : UringCtx) (hn : noDupRings l) (hm : e ∈ l) (hk : e.ringId = rid0) : sumInjected  (updateRing rid0 f0 l) + sumInjected  [e] = sumInjected  l + sumInjected  [f0 e] := by
  rw [noDupRings_n_hh] at hn; exact sumInjected_updateRing_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumInjected_updateRing_noDupRings_yp_hh => sumInjected  (updateRing rid0 f0 l), e ∈ l
theorem updateRing_findRing_fs (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (hf : ∀ y, (f0 y).ringId = y.ringId) : findRing rid0 (updateRing rid0 f0 l) = (findRing rid0 l).map f0 := by
  induction l with
  | nil => simp [updateRing, findRing]
  | cons a0 t ih => by_cases c : a0.ringId = rid0 <;> simp [updateRing, findRing, c, hf, ih]
theorem updateRing_findRing_fo (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (j : Nat) (hf : ∀ y, (f0 y).ringId = y.ringId) (hj : j ≠ rid0) : findRing j (updateRing rid0 f0 l) = findRing j l := by
  induction l with
  | nil => simp [updateRing, findRing]
  | cons a0 t ih => by_cases c : a0.ringId = rid0 <;> by_cases c2 : a0.ringId = j <;> first | (simp [updateRing, findRing, c, c2, hf, ih]; done) | (simp [updateRing, findRing, c, c2, hf, ih] <;> simp_all; done) | grind [updateRing, findRing]
theorem updateRing_noDupRings_yi_hh (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (y : UringCtx) (hn : noDupRings l) (h : y ∈ l) : (y ∈ updateRing rid0 f0 l ∧ y.ringId ≠ rid0) ∨ (f0 y ∈ updateRing rid0 f0 l ∧ y.ringId = rid0) := by
  rw [noDupRings_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateRing_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.ringId = rid0
      · exact Or.inr ⟨by simp [updateRing, c], c⟩
      · exact Or.inl ⟨by simp [updateRing, c], c⟩
    · by_cases c : a0.ringId = rid0
      · have e : y.ringId ≠ rid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateRing, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateRing, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateRing, c, q.1], q.2⟩
grind_pattern updateRing_noDupRings_yi_hh => updateRing rid0 f0 l, y ∈ l
theorem updateRing_noDupRings_ye_hh (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (e x : UringCtx) (hf : ∀ y, (f0 y).ringId = y.ringId) (hn : noDupRings l) (hm : e ∈ l) (hk : e.ringId = rid0) (h : x ∈ updateRing rid0 f0 l) : (x ∈ l ∧ x.ringId ≠ rid0) ∨ x = f0 e := by
  have q := hn; rw [noDupRings_n_hh] at q
  rcases updateRing_ringId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupRings_UringCtx_ringId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateRing_noDupRings_ye_hh => x ∈ updateRing rid0 f0 l, e ∈ l
theorem updateRing_noDupRings_yk (rid0 : Nat) (f0 : UringCtx → UringCtx) (l : List UringCtx) (hf : ∀ y, (f0 y).ringId = y.ringId) (hn : noDupRings l) (x : UringCtx) (h : x ∈ updateRing rid0 f0 l) : (x ∈ l ∧ x.ringId ≠ rid0) ∨ ∃ y ∈ l, y.ringId = rid0 ∧ x = f0 y := by
  rw [noDupRings_n_hh] at hn; exact updateRing_ringId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findRing_pk_hh (rid0 : Nat) (l : List UringCtx) (e : UringCtx) (h : findRing rid0 l = some e) : e ∈ l ∧ (e.ringId == rid0) := by
  induction l generalizing e with
  | nil => simp [findRing] at h
  | cons a0 t ih => first | grind [findRing] | (simp only [findRing] at h; (repeat' split at h) <;> grind)
grind_pattern findRing_pk_hh => findRing rid0 l, some e
theorem findRing_pk (rid0 : Nat) (l : List UringCtx) (e : UringCtx) (h : findRing rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findRing] at h
  | cons a0 t ih => first | grind [findRing] | (simp only [findRing] at h; (repeat' split at h) <;> grind)
theorem sumInjected_ml_hh  (l : List UringCtx) (e : UringCtx) (h : e ∈ l) : sumInjected  [e] ≤ sumInjected  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumInjected]; omega
                    · have := ih g; simp only [sumInjected] at *; omega
grind_pattern sumInjected_ml_hh => sumInjected  l, e ∈ l
--auto
theorem foz (j k : Nat) (f : UringCtx → UringCtx) (hf : ∀ x, (f x).ringId = x.ringId) (l : List UringCtx) (h : j ≠ k) : findRing j (updateRing k f l) = findRing j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateRing]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.ringId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findRing, hf, if_neg z]
                   · simp only [findRing, ih]
theorem fqz (k : Nat) (f : UringCtx → UringCtx) (hf : ∀ x, (f x).ringId = x.ringId) (l : List UringCtx) (e : UringCtx) (h : findRing k l = some e) : findRing k (updateRing k f l) = some (f e) := by
  induction l with
  | nil => simp [findRing] at h
  | cons a t ih => simp only [findRing] at h; simp only [updateRing]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findRing, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findRing, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fzz (s : MsgRingState) (op : MsgRingOp) (k : Nat) (v : UringCtx) (hp : v.status = .closed) (h : findRing k s.rings = some v) : findRing k (stepMsgRing s op).rings = some v := by
  cases op <;> simp only [stepMsgRing] <;> (repeat' split) <;> first | exact h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findRing]; split <;> simp_all; done) | grind
theorem fzr (k : Nat) (v : UringCtx) (hp : v.status = .closed) (ops : List MsgRingOp) : ∀ s : MsgRingState, findRing k s.rings = some v → findRing k (runMsgRing s ops).rings = some v := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (fzz s o k v hp h)
--nohint fzz
--nohint fzr


set_option maxHeartbeats 0 in
theorem step_ok (s : MsgRingState) (op : MsgRingOp) (h : ValidMsgRing s) : ValidMsgRing (stepMsgRing s op) := by
  simp only [ValidMsgRing] at h
  cases op <;> (try simp only [stepMsgRing]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsgRing]); (repeat' apply And.intro)))
  · grind [findRing, findRing_mem, findRing_none, findRing_isNone, findRing_gs, findRing_gn, findRing_pk]
  · grind [findRing, noDupRings, findRing_mem, findRing_none, findRing_isNone, findRing_gs, findRing_gn, noDupRings_ap_id, findRing_pk]
  · grind [findRing, findRing_mem, findRing_none, findRing_isNone, findRing_gs, findRing_gn, findRing_pk]
  · grind [findRing, sumInjected, findRing_mem, findRing_none, findRing_isNone, sumInjected_findRing_le, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, sumInjected_findRing_fle, findRing_pk]
  · grind [findRing, updateRing, noDupRings, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, noDupRings_ap_id, noDupRings_updateRing_id, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [findRing, updateRing, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, noDupRings, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, noDupRings_ap_id, noDupRings_updateRing_id, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [findRing, updateRing, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, noDupRings, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, noDupRings_ap_id, noDupRings_updateRing_id, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [findRing, updateRing, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, noDupRings, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, noDupRings_ap_id, noDupRings_updateRing_id, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [findRing, updateRing, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, noDupRings, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, noDupRings_ap_id, noDupRings_updateRing_id, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [findRing, updateRing, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, updateRing_length, findRing_gs, findRing_gn, noDupRings_updateRing_id, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [findRing, updateRing, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, noDupRings, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, noDupRings_ap_id, noDupRings_updateRing_id, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [findRing, updateRing, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, updateRing_length, findRing_gs, findRing_gn, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
  · grind [findRing, updateRing, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, findRing_pk]
theorem run_ok (ops : List MsgRingOp) : ∀ s, ValidMsgRing s → ValidMsgRing (runMsgRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMsgRing (initMsgRing ) := by
  first | (simp [ValidMsgRing, initMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]; done) | grind [ValidMsgRing, initMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk] | (simp [ValidMsgRing, initMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]; omega)
theorem reach_ok  (ops : List MsgRingOp) : ValidMsgRing (runMsgRing (initMsgRing ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMsgRing (initMsgRing ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsgRing, initMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]; done) | grind [ValidMsgRing, initMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk] | (simp [ValidMsgRing, initMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]; omega))
  · grind [ValidMsgRing, stepMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [ValidMsgRing, stepMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · grind [ValidMsgRing, stepMsgRing, findRing, updateRing, noDupRings, sumInjected, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]
  · (simp_all [findRing, updateRing, noDupRings, sumInjected, initMsgRing, stepMsgRing, runMsgRing, ValidMsgRing, msgRingWitnessTrace, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]; done)
  · (simp_all [findRing, updateRing, noDupRings, sumInjected, initMsgRing, stepMsgRing, runMsgRing, ValidMsgRing, msgRingWitnessTrace, findRing_mem, findRing_none, findRing_isNone, updateRing_mem, updateRing_same, updateRing_other, sumInjected_updateRing, sumInjected_findRing_le, updateRing_length, sumInjected_append, findRing_gs, findRing_gn, sumInjected_app_add, noDupRings_ap_id, noDupRings_updateRing_id, sumInjected_findRing_fle, updateRing_yw, updateRing_findRing_fs, updateRing_findRing_fo, updateRing_noDupRings_yk, findRing_pk]; done)
  · rename_i s ops a k b c x v h h1 h2 h3 h4
    exact ⟨v, fzr k v h4 ops s h2, h4, rfl, rfl, rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
