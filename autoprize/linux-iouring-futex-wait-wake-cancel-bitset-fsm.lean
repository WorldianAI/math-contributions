/-
  AutoPrize (autoprize.org), problem linux-iouring-futex-wait-wake-cancel-bitset-fsm
  Accepted 2026-12-31, proof id 60159, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findReq_mem (k : Nat) (l : List ReqRecord) (e : ReqRecord) (h : findReq k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_none (k : Nat) (l : List ReqRecord) (h : findReq k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_isNone (k : Nat) (l : List ReqRecord) (h : (findReq k l).isSome = false) : findReq k l = none := by
  induction l <;> first | grind [findReq, Option.isSome] | grind (splits := 20) [findReq, Option.isSome, Option.isSome]
theorem updateReq_mem (k : Nat) (fn : ReqRecord → ReqRecord) (l : List ReqRecord) (x : ReqRecord) (h : x ∈ updateReq k fn l) : x ∈ l ∨ ∃ e, findReq k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem updateReq_same (k : Nat) (fn : ReqRecord → ReqRecord) (l : List ReqRecord) (hf : ∀ e, (fn e).reqId = e.reqId) : findReq k (updateReq k fn l) = (findReq k l).map fn := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem updateReq_other (k j : Nat) (fn : ReqRecord → ReqRecord) (l : List ReqRecord) (hf : ∀ e, (fn e).reqId = e.reqId) (h : j ≠ k) : findReq j (updateReq k fn l) = findReq j l := by
  induction l <;> first | grind [findReq, updateReq] | grind (splits := 20) [findReq, updateReq, Option.isSome]
theorem sumCqes_updateReq (k : Nat) (fn : ReqRecord → ReqRecord) (l : List ReqRecord) (e : ReqRecord) (h : findReq k l = some e) : sumCqes (updateReq k fn l) + (e.cqePosted) = sumCqes l + ((fn e).cqePosted) := by
  induction l <;> first | grind [findReq, updateReq, sumCqes] | grind (splits := 20) [findReq, updateReq, sumCqes, Option.isSome]
theorem sumCqes_findReq_le (k : Nat) (l : List ReqRecord) (e : ReqRecord) (h : findReq k l = some e) : (e.cqePosted) ≤ sumCqes l := by
  induction l <;> first | grind [findReq, sumCqes] | grind (splits := 20) [findReq, sumCqes, Option.isSome]
theorem updateReq_length (k : Nat) (fn : ReqRecord → ReqRecord) (l : List ReqRecord) : (updateReq k fn l).length = l.length := by
  induction l <;> first | grind [updateReq] | grind (splits := 20) [updateReq, Option.isSome]
theorem sumCqes_append (l m : List ReqRecord) : sumCqes (l ++ m) = sumCqes l + sumCqes m := by
  induction l <;> first | grind [sumCqes] | grind (splits := 20) [sumCqes, Option.isSome]
theorem findReq_gs (rid : Nat) (l : List ReqRecord) (x : ReqRecord) (h : findReq rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem findReq_gn (rid : Nat) (l : List ReqRecord) (h : findReq rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [findReq] | grind (splits := 20) [findReq, Option.isSome]
theorem sumCqes_app_add  (l m : List ReqRecord) : sumCqes  (l ++ m) = sumCqes  l + sumCqes  m := by
  induction l <;> first | grind [sumCqes] | grind (splits := 20) [sumCqes, Option.isSome]
theorem noDupReqs_n_hh (l : List ReqRecord) : (noDupReqs l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [noDupReqs]
  | cons a0 t ih => simp only [noDupReqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupReqs_ap_id (a : ReqRecord) (l : List ReqRecord) (h : noDupReqs l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : noDupReqs (l ++ [a]) := by
  rw [noDupReqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateReq_reqId_s_hh (rid : Nat) (f : ReqRecord → ReqRecord) (l : List ReqRecord) (hf_f : ∀ x, (f x).reqId = x.reqId) : ((updateReq rid f l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [updateReq]
  | cons a0 t ih =>
    simp only [updateReq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupReqs_updateReq_id (rid : Nat) (f : ReqRecord → ReqRecord) (l : List ReqRecord) (hf_f : ∀ x, (f x).reqId = x.reqId) (h : noDupReqs l) : noDupReqs (updateReq rid f l) := by
  rw [noDupReqs_n_hh] at h ⊢; exact h.sublist (updateReq_reqId_s_hh rid f l hf_f)
theorem sumCqes_findReq_fle  (k0 : Nat) (l0 : List ReqRecord) (e0 : ReqRecord) (h : findReq k0 l0 = some e0) : e0.cqePosted ≤ sumCqes l0 := by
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
theorem noDupReqs_ReqRecord_reqId_uq_hh (l : List ReqRecord) (hn : noDupReqs l) (x y : ReqRecord) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [noDupReqs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateReq_yw (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (x : ReqRecord) (h : x ∈ updateReq rid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateReq] at h
  | cons a0 t ih => simp only [updateReq] at h; grind
theorem updateReq_yz_hh (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (h : ∀ y ∈ l, y.reqId ≠ rid0) : updateReq rid0 f0 l = l := by
  induction l with
  | nil => simp [updateReq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateReq, *]
theorem updateReq_reqId_yk_hh (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : (l.map (·.reqId)).Nodup) (x : ReqRecord) (h : x ∈ updateReq rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateReq] at h
  | cons a0 t ih => have hz := updateReq_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateReq] at h; grind
theorem sumCqes_updateReq_ym_hh  (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (e : ReqRecord) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : sumCqes  (updateReq rid0 f0 l) + sumCqes  [e] = sumCqes  l + sumCqes  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateReq_yz_hh rid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateReq, sumCqes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateReq, sumCqes, c] at *; omega
theorem sumCqes_updateReq_noDupReqs_yp_hh  (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (e : ReqRecord) (hn : noDupReqs l) (hm : e ∈ l) (hk : e.reqId = rid0) : sumCqes  (updateReq rid0 f0 l) + sumCqes  [e] = sumCqes  l + sumCqes  [f0 e] := by
  rw [noDupReqs_n_hh] at hn; exact sumCqes_updateReq_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumCqes_updateReq_noDupReqs_yp_hh => sumCqes  (updateReq rid0 f0 l), e ∈ l
theorem updateReq_findReq_fs (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (hf : ∀ y, (f0 y).reqId = y.reqId) : findReq rid0 (updateReq rid0 f0 l) = (findReq rid0 l).map f0 := by
  induction l with
  | nil => simp [updateReq, findReq]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> simp [updateReq, findReq, c, hf, ih]
theorem updateReq_findReq_fo (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (j : Nat) (hf : ∀ y, (f0 y).reqId = y.reqId) (hj : j ≠ rid0) : findReq j (updateReq rid0 f0 l) = findReq j l := by
  induction l with
  | nil => simp [updateReq, findReq]
  | cons a0 t ih => by_cases c : a0.reqId = rid0 <;> by_cases c2 : a0.reqId = j <;> first | (simp [updateReq, findReq, c, c2, hf, ih]; done) | (simp [updateReq, findReq, c, c2, hf, ih] <;> simp_all; done) | grind [updateReq, findReq]
theorem updateReq_noDupReqs_yi_hh (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (y : ReqRecord) (hn : noDupReqs l) (h : y ∈ l) : (y ∈ updateReq rid0 f0 l ∧ y.reqId ≠ rid0) ∨ (f0 y ∈ updateReq rid0 f0 l ∧ y.reqId = rid0) := by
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
theorem updateReq_noDupReqs_ye_hh (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (e x : ReqRecord) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : noDupReqs l) (hm : e ∈ l) (hk : e.reqId = rid0) (h : x ∈ updateReq rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ x = f0 e := by
  have q := hn; rw [noDupReqs_n_hh] at q
  rcases updateReq_reqId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupReqs_ReqRecord_reqId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateReq_noDupReqs_ye_hh => x ∈ updateReq rid0 f0 l, e ∈ l
theorem updateReq_noDupReqs_yk (rid0 : Nat) (f0 : ReqRecord → ReqRecord) (l : List ReqRecord) (hf : ∀ y, (f0 y).reqId = y.reqId) (hn : noDupReqs l) (x : ReqRecord) (h : x ∈ updateReq rid0 f0 l) : (x ∈ l ∧ x.reqId ≠ rid0) ∨ ∃ y ∈ l, y.reqId = rid0 ∧ x = f0 y := by
  rw [noDupReqs_n_hh] at hn; exact updateReq_reqId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findReq_pk_hh (rid0 : Nat) (l : List ReqRecord) (e : ReqRecord) (h : findReq rid0 l = some e) : e ∈ l ∧ (e.reqId == rid0) := by
  induction l generalizing e with
  | nil => simp [findReq] at h
  | cons a0 t ih => first | grind [findReq] | (simp only [findReq] at h; (repeat' split at h) <;> grind)
grind_pattern findReq_pk_hh => findReq rid0 l, some e
theorem findReq_pk (rid0 : Nat) (l : List ReqRecord) (e : ReqRecord) (h : findReq rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findReq] at h
  | cons a0 t ih => first | grind [findReq] | (simp only [findReq] at h; (repeat' split at h) <;> grind)
theorem sumCqes_ml_hh  (l : List ReqRecord) (e : ReqRecord) (h : e ∈ l) : sumCqes  [e] ≤ sumCqes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumCqes]; omega
                    · have := ih g; simp only [sumCqes] at *; omega
grind_pattern sumCqes_ml_hh => sumCqes  l, e ∈ l
--auto
theorem nr (l : List ReqRecord) : noDupReqs l ↔ (l.map (fun r => r.reqId)).Nodup := by
  induction l with
  | nil => simp [noDupReqs]
  | cons a t ih =>
    simp only [noDupReqs, List.map_cons, List.nodup_cons, ih, List.mem_map]
    constructor
    · exact fun g => ⟨fun ⟨x, hx, e⟩ => g.1 x hx e, g.2⟩
    · exact fun g => ⟨fun x hx e => g.1 ⟨x, hx, e⟩, g.2⟩
theorem ne' (l : List WaitEntry) : noDupEntries l ↔ l.Pairwise (fun e e' => ¬(e'.reqId = e.reqId ∧ e'.uaddr = e.uaddr)) := by
  induction l with
  | nil => simp [noDupEntries]
  | cons a t ih => simp only [noDupEntries, List.pairwise_cons, ih]
theorem fnr (k : Nat) (l : List ReqRecord) (h : findReq k l = none) : ∀ r ∈ l, r.reqId ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findReq] at h; split at h
                   · cases h
                   · rename_i c; exact List.forall_mem_cons.2 ⟨by simpa using c, ih h⟩
theorem na (k : Nat) (f : Nat × Nat × Nat → WaitEntry) (hf : ∀ x, (f x).reqId = k ∧ (f x).uaddr = x.1) (l : List (Nat × Nat × Nat)) (h : noDupAddrBool l = true) : noDupEntries (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    obtain ⟨p, q, m⟩ := a; simp only [noDupAddrBool, Bool.and_eq_true] at h; refine ⟨fun e he g => ?_, ih h.2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; have z := h.1; simp at z; rw [(hf _).2, (hf _).2] at g; exact z _ _ _ hx g.2
theorem cw (a m : Nat) (q : List WaitEntry) : ∀ n acc, acc.Nodup → (collectWakeIds a m n q acc).Nodup ∧ ∀ x ∈ collectWakeIds a m n q acc, x ∈ acc ∨ ∃ e ∈ q, e.reqId = x := by
  induction q with
  | nil => intro n acc h; cases n <;> exact ⟨h, fun x hx => Or.inl hx⟩
  | cons b t ih =>
    intro n acc h; cases n with
    | zero => exact ⟨h, fun x hx => Or.inl hx⟩
    | succ n =>
      simp only [collectWakeIds]; split
      · rename_i c; simp at c; have i := ih n (b.reqId :: acc) (List.nodup_cons.2 ⟨c.2, h⟩); refine ⟨i.1, fun x hx => ?_⟩
        rcases i.2 x hx with g | ⟨e, g1, g2⟩
        · rcases List.mem_cons.1 g with g | g
          · exact Or.inr ⟨b, by simp, g.symm⟩
          · exact Or.inl g
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ g1, g2⟩
      · have i := ih (n + 1) acc h; exact ⟨i.1, fun x hx => (i.2 x hx).imp id (fun ⟨e, g1, g2⟩ => ⟨e, List.mem_cons_of_mem _ g1, g2⟩)⟩
theorem cn (a m : Nat) (q : List WaitEntry) (h : ∀ e, e ∈ q → e.uaddr = a → e.bitset &&& m = 0) : ∀ n acc, collectWakeIds a m n q acc = acc := by
  induction q with
  | nil => intro n acc; cases n <;> rfl
  | cons b t ih =>
    intro n acc; cases n with
    | zero => rfl
    | succ n => simp only [collectWakeIds]; rw [if_neg (by have := h b (by simp); simp; intro e e'; exact absurd (this e) e')]; exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) _ _
theorem mi (ids : List Nat) (l : List ReqRecord) : (markWoken ids l).map (fun r => r.reqId) = l.map (fun r => r.reqId) := by
  unfold markWoken; rw [List.map_map]; apply List.map_congr_left; intro r _; simp only [Function.comp]; split <;> rfl
theorem sc (ids : List Nat) (l : List ReqRecord) (h : ∀ r ∈ l, r.reqId ∈ ids → r.cqePosted = 0) : sumCqes (markWoken ids l) = sumCqes l + ((l.map (fun r => r.reqId)).filter (fun i => ids.contains i)).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have i := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)); have et : (fun i => ids.contains i) = ids.contains := rfl; rw [et] at i ⊢; have j := h a (by simp); unfold markWoken at i ⊢
    simp only [List.map_cons, sumCqes, i]; by_cases c : ids.contains a.reqId = true
    · rw [if_pos c, List.filter_cons_of_pos c, j (by simpa using c), List.length_cons]; dsimp only; omega
    · rw [if_neg c, List.filter_cons_of_neg c]; omega
theorem sw (ids : List Nat) (l : List ReqRecord) (d : noDupReqs l) (n : ids.Nodup) (h : ∀ r ∈ l, r.reqId ∈ ids → r.cqePosted = 0) (g : ∀ i ∈ ids, ∃ r ∈ l, r.reqId = i) : sumCqes (markWoken ids l) = sumCqes l + ids.length := by
  rw [sc ids l h]; congr 1; apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (((nr l).1 d).filter _) n]; intro x; simp only [List.mem_filter, List.mem_map, List.contains_iff_mem]
  exact ⟨fun q => q.2, fun q => ⟨by obtain ⟨r, r1, r2⟩ := g x q; exact ⟨r, r1, r2⟩, q⟩⟩
theorem fm (k : Nat) (ids : List Nat) (n : k ∉ ids) (l : List ReqRecord) : findReq k (markWoken ids l) = findReq k l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold markWoken at ih ⊢; simp only [List.map_cons]; by_cases c : ids.contains a.reqId = true
    · have z : ¬ a.reqId = k := fun e => n (by rw [← e]; simpa using c)
      rw [if_pos c]; simp only [findReq]; rw [if_neg (by simpa using z), if_neg (by simpa using z)]; exact ih
    · rw [if_neg c]; simp only [findReq, ih]
theorem fu (k j : Nat) (f : ReqRecord → ReqRecord) (hf : ∀ x, (f x).reqId = x.reqId) (n : ¬ j = k) (l : List ReqRecord) : findReq k (updateReq j f l) = findReq k l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [updateReq]; split
    · rename_i c; have c' : ¬ a.reqId = k := by simp at c; rw [c]; exact n
      simp only [findReq, hf]; rw [if_neg (by simpa using c'), if_neg (by simpa using c')]
    · simp only [findReq, ih]
def PQ (k : Nat) (s : FutexState) : Prop := (∃ r, findReq k s.reqs = some r ∧ r.cqePosted = 1 ∧ (r.status = .woken ∨ r.status = .cancelled)) ∧ ∀ e, e ∈ s.waitQueue → e.reqId ≠ k
theorem p1 (k : Nat) (s : FutexState) (op : FutexOp) (h : PQ k s) : PQ k (stepFutex s op) := by
  obtain ⟨⟨r, r1, r2, r3⟩, h2⟩ := h
  have nw : ∀ i, (findReq i s.reqs == none) = true → ¬ i = k := by intro i c e; rw [e, r1] at c; simp at c
  have cc : ∀ i kd st c, ¬ i = k → findReq k (⟨i, kd, st, c⟩ :: s.reqs) = some r := by intro i kd st c n; simp only [findReq]; rw [if_neg (by simpa using n)]; exact r1
  cases op with
  | setWord a v => exact ⟨⟨r, r1, r2, r3⟩, h2⟩
  | submitWait i a x m =>
    simp only [stepFutex]; split
    · rename_i c; rw [Bool.and_eq_true] at c; have n := nw _ c.1; split
      · exact ⟨⟨r, cc _ _ _ _ n, r2, r3⟩, fun e he => by
          rcases List.mem_append.1 he with g | g
          · exact h2 e g
          · rw [List.mem_singleton.1 g]; exact n⟩
      · exact ⟨⟨r, cc _ _ _ _ n, r2, r3⟩, h2⟩
    · exact ⟨⟨r, r1, r2, r3⟩, h2⟩
  | submitWaitv i es =>
    simp only [stepFutex]; split
    · rename_i c; simp only [Bool.and_eq_true] at c; have n := nw _ c.1.1.1; split
      · exact ⟨⟨r, cc _ _ _ _ n, r2, r3⟩, fun e he => by
          rcases List.mem_append.1 he with g | g
          · exact h2 e g
          · obtain ⟨x, _, rfl⟩ := List.mem_map.1 g; exact n⟩
      · exact ⟨⟨r, cc _ _ _ _ n, r2, r3⟩, h2⟩
    · exact ⟨⟨r, r1, r2, r3⟩, h2⟩
  | futexWake a m n =>
    simp only [stepFutex]; split
    · exact ⟨⟨r, r1, r2, r3⟩, h2⟩
    · have z : k ∉ collectWakeIds a m n s.waitQueue [] := fun g => by
        rcases (cw a m s.waitQueue n [] List.nodup_nil).2 k g with q | ⟨e, q1, q2⟩
        · simp at q
        · exact h2 e q1 q2
      exact ⟨⟨r, by dsimp only; rw [fm _ _ z]; exact r1, r2, r3⟩, fun e he => h2 e (List.mem_filter.1 he).1⟩
  | futexCancel i =>
    simp only [stepFutex]; split
    · rename_i r' e; split
      · rename_i c; have n : ¬ i = k := by
          intro g; rw [g, r1] at e; cases e; rcases r3 with q | q <;> rw [q] at c <;> exact absurd c (by decide)
        exact ⟨⟨r, by dsimp only; rw [fu k i _ ?_ n]; exact r1; exact fun _ => rfl, r2, r3⟩, fun e he => h2 e (List.mem_filter.1 he).1⟩
      · exact ⟨⟨r, r1, r2, r3⟩, h2⟩
    · exact ⟨⟨r, r1, r2, r3⟩, h2⟩
theorem pr (k : Nat) (ops : List FutexOp) : ∀ s, PQ k s → PQ k (runFutex s ops) := by
  induction ops with
  | nil => exact fun s h => h
  | cons a t ih => exact fun s h => ih _ (p1 k s a h)
theorem fr (k : Nat) (l : List ReqRecord) (r : ReqRecord) (h : findReq k l = some r) : r ∈ l ∧ r.reqId = k := by
  induction l with
  | nil => simp [findReq] at h
  | cons a t ih => simp only [findReq] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem dj (s : FutexState) (h : ValidFutex s) (i : Nat) (c : (findReq i s.reqs == none) = true) : ∀ e ∈ s.waitQueue, e.reqId ≠ i := by
  intro e he g; obtain ⟨r, r1, r2, _⟩ := (h.2.2.1 e he).2; exact fnr _ _ (by simpa using c) r r1 (r2.trans g)
--nohint nr
--nohint ne
--nohint fnr
--nohint na
--nohint cw
--nohint cn
--nohint mi
--nohint sc
--nohint sw
--nohint fm
--nohint fu
--nohint PQ
--nohint p1
--nohint pr
--nohint fr
--nohint dj

set_option maxHeartbeats 0 in
theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  have hv0 := h
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro)))
  · grind [getWord, findReq, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupReqs, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, noDupReqs_ap_id, findReq_pk]
  · rename_i i a x m c _; rw [Bool.and_eq_true] at c; have d := dj s h i c.1; have q := h.2.1; rw [ne'] at q ⊢
    refine List.pairwise_append.2 ⟨q, List.pairwise_singleton _ _, fun e he e' g z => ?_⟩; rw [List.mem_singleton.1 g] at z; exact d e he z.1.symm
  · (simp_all [Option.isSome] <;> grind [getWord, findReq, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, findReq_gs, findReq_gn, sumCqes_findReq_fle, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk])
  · grind [getWord, findReq, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, sumCqes, findReq_mem, findReq_none, findReq_isNone, sumCqes_findReq_le, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, sumCqes_findReq_fle, findReq_pk]
  · grind [getWord, findReq, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupReqs, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, noDupReqs_ap_id, findReq_pk]
  · grind [getWord, findReq, noDupEntries, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, sumCqes, findReq_mem, findReq_none, findReq_isNone, sumCqes_findReq_le, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, sumCqes_findReq_fle, findReq_pk]
  · grind [getWord, findReq, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupReqs, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, noDupReqs_ap_id, findReq_pk]
  · rename_i i es c _; simp only [Bool.and_eq_true] at c; have d := dj s h i c.1.1.1; have q := h.2.1; rw [ne'] at q ⊢
    refine List.pairwise_append.2 ⟨q, (ne' _).1 (na i _ ?_ es c.1.2), fun e he e' g z => ?_⟩; exact fun _ => ⟨rfl, rfl⟩; obtain ⟨x, _, rfl⟩ := List.mem_map.1 g; exact d e he z.1.symm
  · (simp_all [Option.isSome] <;> grind [getWord, findReq, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, findReq_gs, findReq_gn, sumCqes_findReq_fle, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk])
  · grind [getWord, findReq, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupAddrBool, sumCqes, findReq_mem, findReq_none, findReq_isNone, sumCqes_findReq_le, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, sumCqes_findReq_fle, findReq_pk]
  · grind [getWord, findReq, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupReqs, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, noDupReqs_ap_id, findReq_pk]
  · grind [getWord, findReq, noDupEntries, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupAddrBool, findReq_mem, findReq_none, findReq_isNone, findReq_gs, findReq_gn, findReq_pk]
  · grind [getWord, findReq, noDupAddrBool, sumCqes, findReq_mem, findReq_none, findReq_isNone, sumCqes_findReq_le, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, sumCqes_findReq_fle, findReq_pk]
  · have q := h.1; rw [nr] at q ⊢; rw [mi]; exact q
  · have q := h.2.1; rw [ne'] at q ⊢; exact q.sublist List.filter_sublist
  · (simp_all [Option.isSome] <;> grind [collectWakeIds, markWoken])
  · grind [collectWakeIds, markWoken]
  · rename_i a m n _; have k := cw a m s.waitQueue n [] List.nodup_nil
    have k2 : ∀ x ∈ collectWakeIds a m n s.waitQueue [], ∃ e ∈ s.waitQueue, e.reqId = x := fun x hx => (k.2 x hx).resolve_left (by simp)
    rw [sw _ _ h.1 k.1 ?_ ?_, h.2.2.2.2]
    · intro r hr hi; obtain ⟨e, e1, e2⟩ := k2 _ hi; have v := h.2.2.2.1 r hr
      cases st : r.status with
      | queued => exact v.1 st
      | woken => exact absurd e2 ((v.2 (Or.inl st)).2 e e1)
      | cancelled => exact absurd e2 ((v.2 (Or.inr st)).2 e e1)
    · intro i hi; obtain ⟨e, e1, e2⟩ := k2 _ hi; obtain ⟨r, r1, r2, _⟩ := (h.2.2.1 e e1).2; exact ⟨r, r1, r2.trans e2⟩
  · grind [findReq, updateReq, noDupReqs, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, noDupReqs_ap_id, noDupReqs_updateReq_id, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]
  · have q := h.2.1; rw [ne'] at q ⊢; exact q.sublist List.filter_sublist
  · grind [findReq, updateReq, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · grind [findReq, updateReq, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, updateReq_length, findReq_gs, findReq_gn, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
  · grind [findReq, updateReq, sumCqes, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, findReq_pk]
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done) | grind [ValidFutex, initFutex, getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk] | (simp [ValidFutex, initFutex, getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done) | grind [ValidFutex, initFutex, getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk] | (simp [ValidFutex, initFutex, getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; omega))
  · (simp_all [getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done)
  · (simp_all [getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done)
  · (simp_all [getWord, setWordList, findReq, updateReq, noDupReqs, noDupEntries, noDupAddrBool, sumCqes, collectWakeIds, markWoken, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, findReq_mem, findReq_none, findReq_isNone, updateReq_mem, updateReq_same, updateReq_other, sumCqes_updateReq, sumCqes_findReq_le, updateReq_length, sumCqes_append, findReq_gs, findReq_gn, sumCqes_app_add, noDupReqs_ap_id, noDupReqs_updateReq_id, sumCqes_findReq_fle, updateReq_yw, updateReq_findReq_fs, updateReq_findReq_fo, updateReq_noDupReqs_yk, findReq_pk]; done)
  · rename_i m n g; simp only [stepFutex]; rw [if_neg (by simp [m, n]), cn _ _ _ g]; simp
  · rename_i m n g; simp only [stepFutex]; rw [if_neg (by simp [m, n]), cn _ _ _ g]; simp [markWoken]
  · rename_i m n g; simp only [stepFutex]; rw [if_neg (by simp [m, n]), cn _ _ _ g]; simp
  · rename_i s k r ops v e st; have f := fr _ _ _ e; have w := (v.2.2.2.1 r f.1).2 st
    obtain ⟨⟨r', a, b, _⟩, c⟩ := pr k ops s ⟨⟨r, e, w.1, st⟩, fun e' he => by rw [← f.2]; exact w.2 e' he⟩; exact ⟨r', a, b, c⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
