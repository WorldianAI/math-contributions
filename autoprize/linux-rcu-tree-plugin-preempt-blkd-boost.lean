/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-plugin-preempt-blkd-boost
  Accepted 2026-12-31, proof id 60104, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTask_mem (k : Nat) (l : List RcuTask) (e : RcuTask) (h : getTask k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_none (k : Nat) (l : List RcuTask) (h : getTask k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_isNone (k : Nat) (l : List RcuTask) (h : (getTask k l).isSome = false) : getTask k l = none := by
  induction l <;> first | grind [getTask, Option.isSome] | grind (splits := 20) [getTask, Option.isSome, Option.isSome]
theorem mapTask_mem (k : Nat) (fn : RcuTask → RcuTask) (l : List RcuTask) (x : RcuTask) (h : x ∈ mapTask k fn l) : x ∈ l ∨ ∃ e, getTask k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getTask, mapTask] | grind (splits := 20) [getTask, mapTask, Option.isSome]
theorem mapTask_same (k : Nat) (fn : RcuTask → RcuTask) (l : List RcuTask) (hf : ∀ e, (fn e).tid = e.tid) : getTask k (mapTask k fn l) = (getTask k l).map fn := by
  induction l <;> first | grind [getTask, mapTask] | grind (splits := 20) [getTask, mapTask, Option.isSome]
theorem mapTask_other (k j : Nat) (fn : RcuTask → RcuTask) (l : List RcuTask) (hf : ∀ e, (fn e).tid = e.tid) (h : j ≠ k) : getTask j (mapTask k fn l) = getTask j l := by
  induction l <;> first | grind [getTask, mapTask] | grind (splits := 20) [getTask, mapTask, Option.isSome]
theorem mapTask_length (k : Nat) (fn : RcuTask → RcuTask) (l : List RcuTask) : (mapTask k fn l).length = l.length := by
  induction l <;> first | grind [mapTask] | grind (splits := 20) [mapTask, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getTask_gs (tid : Nat) (l : List RcuTask) (x : RcuTask) (h : getTask tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem getTask_gn (tid : Nat) (l : List RcuTask) (h : getTask tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getTask] | grind (splits := 20) [getTask, Option.isSome]
theorem hasGpBlocker_gx (seq : Nat) (l : List RcuTask) : hasGpBlocker seq l = true ↔ ∃ x ∈ l, ((x.gpBlockSeq == some seq)) := by
  induction l <;> first | grind [hasGpBlocker] | grind (splits := 20) [hasGpBlocker, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasGpBlocker_app_or (seq : Nat) (l m : List RcuTask) : hasGpBlocker seq (l ++ m) = (hasGpBlocker seq l || hasGpBlocker seq m) := by
  induction l <;> first | grind [hasGpBlocker] | grind (splits := 20) [hasGpBlocker, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : RcuTask) (l : List RcuTask) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapTask_tid_s_hh (tid : Nat) (f : RcuTask → RcuTask) (l : List RcuTask) (hf_f : ∀ x, (f x).tid = x.tid) : ((mapTask tid f l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [mapTask]
  | cons a0 t ih =>
    simp only [mapTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_mapTask_id (tid : Nat) (f : RcuTask → RcuTask) (l : List RcuTask) (hf_f : ∀ x, (f x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((mapTask tid f l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapTask_tid_s_hh tid f l hf_f)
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
theorem NoDupNat_RcuTask_tid_uq_hh (l : List RcuTask) (hn : NoDupNat (l.map (·.tid))) (x y : RcuTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_RcuTask_tid_ax_hh (l : List RcuTask) (a : RcuTask) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapTask_yw (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (x : RcuTask) (h : x ∈ mapTask tid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapTask] at h
  | cons a0 t ih => simp only [mapTask] at h; grind
theorem mapTask_yz_hh (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (h : ∀ y ∈ l, y.tid ≠ tid0) : mapTask tid0 f0 l = l := by
  induction l with
  | nil => simp [mapTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapTask, *]
theorem mapTask_tid_yk_hh (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : RcuTask) (h : x ∈ mapTask tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapTask] at h
  | cons a0 t ih => have hz := mapTask_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapTask] at h; grind
theorem mapTask_getTask_fs (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (hf : ∀ y, (f0 y).tid = y.tid) : getTask tid0 (mapTask tid0 f0 l) = (getTask tid0 l).map f0 := by
  induction l with
  | nil => simp [mapTask, getTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [mapTask, getTask, c, hf, ih]
theorem mapTask_getTask_fo (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (j : Nat) (hf : ∀ y, (f0 y).tid = y.tid) (hj : j ≠ tid0) : getTask j (mapTask tid0 f0 l) = getTask j l := by
  induction l with
  | nil => simp [mapTask, getTask]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> first | (simp [mapTask, getTask, c, c2, hf, ih]; done) | (simp [mapTask, getTask, c, c2, hf, ih] <;> simp_all; done) | grind [mapTask, getTask]
theorem mapTask_NoDupNat_yi_hh (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (y : RcuTask) (hn : NoDupNat (l.map (·.tid))) (h : y ∈ l) : (y ∈ mapTask tid0 f0 l ∧ y.tid ≠ tid0) ∨ (f0 y ∈ mapTask tid0 f0 l ∧ y.tid = tid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapTask_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tid = tid0
      · exact Or.inr ⟨by simp [mapTask, c], c⟩
      · exact Or.inl ⟨by simp [mapTask, c], c⟩
    · by_cases c : a0.tid = tid0
      · have e : y.tid ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapTask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapTask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapTask, c, q.1], q.2⟩
grind_pattern mapTask_NoDupNat_yi_hh => mapTask tid0 f0 l, y ∈ l
theorem mapTask_NoDupNat_ye_hh (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (e x : RcuTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ mapTask tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapTask_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_RcuTask_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapTask_NoDupNat_ye_hh => x ∈ mapTask tid0 f0 l, e ∈ l
theorem mapTask_NoDupNat_yk (tid0 : Nat) (f0 : RcuTask → RcuTask) (l : List RcuTask) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : RcuTask) (h : x ∈ mapTask tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapTask_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getTask_pk_hh (tid0 : Nat) (l : List RcuTask) (e : RcuTask) (h : getTask tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getTask] at h
  | cons a0 t ih => first | grind [getTask] | (simp only [getTask] at h; (repeat' split at h) <;> grind)
grind_pattern getTask_pk_hh => getTask tid0 l, some e
theorem getTask_pk (tid0 : Nat) (l : List RcuTask) (e : RcuTask) (h : getTask tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getTask] at h
  | cons a0 t ih => first | grind [getTask] | (simp only [getTask] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
--nohint nn
theorem gm (k : Nat) (f : RcuTask → RcuTask) (hf : ∀ x, (f x).tid = x.tid) (l : List RcuTask) : getTask k (l.map f) = (getTask k l).map f ∧ (l.map f).map (fun x => x.tid) = l.map (fun x => x.tid) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [List.map_cons, getTask, hf, ih.1, ih.2]; refine ⟨?_, trivial⟩; split <;> rfl
theorem iv (l : List (Nat × Nat)) (b : Nat) (h1 : NoDupNat (l.map (fun x => x.1))) (h2 : ∀ p ∈ l, 0 < p.1) : ValidPreemptRcu (initPreemptRcu l b) := by
  refine ⟨?_, by simp [initPreemptRcu, NoDupNat], by simp [initPreemptRcu], ?_⟩
  · simp only [initPreemptRcu, List.map_map]; exact h1
  · intro t ht; obtain ⟨p, hp, e⟩ := List.mem_map.1 ht; subst e; have := h2 p hp; simp [initPreemptRcu]; exact this
--nohint gm
--nohint iv

set_option maxHeartbeats 0 in
theorem step_ok (s : PreemptRcuState) (op : PreemptRcuOp) (h : ValidPreemptRcu s) : ValidPreemptRcu (stepPreemptRcu s op) := by
  simp only [ValidPreemptRcu] at h
  cases op <;> (try simp only [stepPreemptRcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPreemptRcu]); (repeat' apply And.intro)))
  · grind [NoDupNat, getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [NoDupNat, getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [NoDupNat, getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [NoDupNat, getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · rw [(gm 0 _ (by intro x; split <;> rfl) _).2]; exact h.1
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · intro k hk; obtain ⟨t, e⟩ := h.2.2.1 k hk; exact ⟨_, by rw [(gm k _ (by intro x; split <;> rfl) _).1, e]; rfl⟩
  · grind []
  · grind [NoDupNat, getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [NoDupNat, getTask, getTask_mem, getTask_none, getTask_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [getTask, mapTask, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, getTask_gs, getTask_gn, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, getTask_pk]
  · grind [NoDupNat, hasGpBlocker, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id]
  · grind [NoDupNat, hasGpBlocker, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id]
  · grind [getTask, hasGpBlocker, getTask_mem, getTask_none, getTask_isNone, getTask_gs, getTask_gn, hasGpBlocker_gx, hasGpBlocker_app_or, getTask_pk]
  · grind [hasGpBlocker, hasGpBlocker_gx, hasGpBlocker_app_or]
theorem run_ok (ops : List PreemptRcuOp) : ∀ s, ValidPreemptRcu s → ValidPreemptRcu (runPreemptRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (iv _ _ (by assumption) (by assumption))
  · grind [ValidPreemptRcu, stepPreemptRcu, NoDupNat, getTask, mapTask, hasGpBlocker, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [ValidPreemptRcu, stepPreemptRcu, NoDupNat, getTask, mapTask, hasGpBlocker, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · (simp_all [NoDupNat, getTask, mapTask, hasGpBlocker, initPreemptRcu, stepPreemptRcu, runPreemptRcu, ValidPreemptRcu, preemptRcuWitnessTrace, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]; done)
  · (simp_all [NoDupNat, getTask, mapTask, hasGpBlocker, initPreemptRcu, stepPreemptRcu, runPreemptRcu, ValidPreemptRcu, preemptRcuWitnessTrace, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]; done)
  · (simp_all [NoDupNat, getTask, mapTask, hasGpBlocker, initPreemptRcu, stepPreemptRcu, runPreemptRcu, ValidPreemptRcu, preemptRcuWitnessTrace, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]; done)
  · grind [ValidPreemptRcu, stepPreemptRcu, NoDupNat, getTask, mapTask, hasGpBlocker, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [ValidPreemptRcu, stepPreemptRcu, NoDupNat, getTask, mapTask, hasGpBlocker, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [ValidPreemptRcu, stepPreemptRcu, NoDupNat, getTask, mapTask, hasGpBlocker, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · grind [ValidPreemptRcu, stepPreemptRcu, NoDupNat, getTask, mapTask, hasGpBlocker, getTask_mem, getTask_none, getTask_isNone, mapTask_mem, mapTask_same, mapTask_other, mapTask_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTask_gs, getTask_gn, hasGpBlocker_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasGpBlocker_app_or, NoDupNat_tid_ap_id, NoDupNat_tid_mapTask_id, mapTask_yw, mapTask_getTask_fs, mapTask_getTask_fo, mapTask_NoDupNat_yk, getTask_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
