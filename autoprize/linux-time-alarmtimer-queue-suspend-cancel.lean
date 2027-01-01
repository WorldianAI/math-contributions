/-
  AutoPrize (autoprize.org), problem linux-time-alarmtimer-queue-suspend-cancel
  Accepted 2026-12-31, proof id 60059, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getAlarm_mem (k : Nat) (l : List AlarmNode) (e : AlarmNode) (h : getAlarm k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem getAlarm_none (k : Nat) (l : List AlarmNode) (h : getAlarm k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem getAlarm_isNone (k : Nat) (l : List AlarmNode) (h : (getAlarm k l).isSome = false) : getAlarm k l = none := by
  induction l <;> first | grind [getAlarm, Option.isSome] | grind (splits := 20) [getAlarm, Option.isSome, Option.isSome]
theorem mapAlarm_mem (k : Nat) (fn : AlarmNode → AlarmNode) (l : List AlarmNode) (x : AlarmNode) (h : x ∈ mapAlarm k fn l) : x ∈ l ∨ ∃ e, getAlarm k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getAlarm, mapAlarm] | grind (splits := 20) [getAlarm, mapAlarm, Option.isSome]
theorem mapAlarm_same (k : Nat) (fn : AlarmNode → AlarmNode) (l : List AlarmNode) (hf : ∀ e, (fn e).id = e.id) : getAlarm k (mapAlarm k fn l) = (getAlarm k l).map fn := by
  induction l <;> first | grind [getAlarm, mapAlarm] | grind (splits := 20) [getAlarm, mapAlarm, Option.isSome]
theorem mapAlarm_other (k j : Nat) (fn : AlarmNode → AlarmNode) (l : List AlarmNode) (hf : ∀ e, (fn e).id = e.id) (h : j ≠ k) : getAlarm j (mapAlarm k fn l) = getAlarm j l := by
  induction l <;> first | grind [getAlarm, mapAlarm] | grind (splits := 20) [getAlarm, mapAlarm, Option.isSome]
theorem mapAlarm_length (k : Nat) (fn : AlarmNode → AlarmNode) (l : List AlarmNode) : (mapAlarm k fn l).length = l.length := by
  induction l <;> first | grind [mapAlarm] | grind (splits := 20) [mapAlarm, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getAlarm_gs (id : Nat) (l : List AlarmNode) (x : AlarmNode) (h : getAlarm id l = some x) : x ∈ l ∧ (x.id == id) := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem getAlarm_gn (id : Nat) (l : List AlarmNode) (h : getAlarm id l = none) : ∀ x ∈ l, ¬(x.id == id) := by
  induction l <;> first | grind [getAlarm] | grind (splits := 20) [getAlarm, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_id_ap_id (a : AlarmNode) (l : List AlarmNode) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapAlarm_id_s_hh (id : Nat) (f : AlarmNode → AlarmNode) (l : List AlarmNode) (hf_f : ∀ x, (f x).id = x.id) : ((mapAlarm id f l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [mapAlarm]
  | cons a0 t ih =>
    simp only [mapAlarm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_id_mapAlarm_id (id : Nat) (f : AlarmNode → AlarmNode) (l : List AlarmNode) (hf_f : ∀ x, (f x).id = x.id) (h : NoDupNat (l.map (·.id))) : NoDupNat ((mapAlarm id f l).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapAlarm_id_s_hh id f l hf_f)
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
theorem NoDupNat_AlarmNode_id_uq_hh (l : List AlarmNode) (hn : NoDupNat (l.map (·.id))) (x y : AlarmNode) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_AlarmNode_id_ax_hh (l : List AlarmNode) (a : AlarmNode) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapAlarm_yw (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (x : AlarmNode) (h : x ∈ mapAlarm id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.id = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapAlarm] at h
  | cons a0 t ih => simp only [mapAlarm] at h; grind
theorem mapAlarm_yz_hh (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (h : ∀ y ∈ l, y.id ≠ id0) : mapAlarm id0 f0 l = l := by
  induction l with
  | nil => simp [mapAlarm]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapAlarm, *]
theorem mapAlarm_id_yk_hh (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (hf : ∀ y, (f0 y).id = y.id) (hn : (l.map (·.id)).Nodup) (x : AlarmNode) (h : x ∈ mapAlarm id0 f0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapAlarm] at h
  | cons a0 t ih => have hz := mapAlarm_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapAlarm] at h; grind
theorem mapAlarm_getAlarm_fs (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (hf : ∀ y, (f0 y).id = y.id) : getAlarm id0 (mapAlarm id0 f0 l) = (getAlarm id0 l).map f0 := by
  induction l with
  | nil => simp [mapAlarm, getAlarm]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> simp [mapAlarm, getAlarm, c, hf, ih]
theorem mapAlarm_getAlarm_fo (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (j : Nat) (hf : ∀ y, (f0 y).id = y.id) (hj : j ≠ id0) : getAlarm j (mapAlarm id0 f0 l) = getAlarm j l := by
  induction l with
  | nil => simp [mapAlarm, getAlarm]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> by_cases c2 : a0.id = j <;> first | (simp [mapAlarm, getAlarm, c, c2, hf, ih]; done) | (simp [mapAlarm, getAlarm, c, c2, hf, ih] <;> simp_all; done) | grind [mapAlarm, getAlarm]
theorem mapAlarm_NoDupNat_yi_hh (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (y : AlarmNode) (hn : NoDupNat (l.map (·.id))) (h : y ∈ l) : (y ∈ mapAlarm id0 f0 l ∧ y.id ≠ id0) ∨ (f0 y ∈ mapAlarm id0 f0 l ∧ y.id = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapAlarm_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.id = id0
      · exact Or.inr ⟨by simp [mapAlarm, c], c⟩
      · exact Or.inl ⟨by simp [mapAlarm, c], c⟩
    · by_cases c : a0.id = id0
      · have e : y.id ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapAlarm, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapAlarm, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapAlarm, c, q.1], q.2⟩
grind_pattern mapAlarm_NoDupNat_yi_hh => mapAlarm id0 f0 l, y ∈ l
theorem mapAlarm_NoDupNat_ye_hh (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (e x : AlarmNode) (hf : ∀ y, (f0 y).id = y.id) (hn : NoDupNat (l.map (·.id))) (hm : e ∈ l) (hk : e.id = id0) (h : x ∈ mapAlarm id0 f0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapAlarm_id_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_AlarmNode_id_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapAlarm_NoDupNat_ye_hh => x ∈ mapAlarm id0 f0 l, e ∈ l
theorem mapAlarm_NoDupNat_yk (id0 : Nat) (f0 : AlarmNode → AlarmNode) (l : List AlarmNode) (hf : ∀ y, (f0 y).id = y.id) (hn : NoDupNat (l.map (·.id))) (x : AlarmNode) (h : x ∈ mapAlarm id0 f0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapAlarm_id_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getAlarm_pk_hh (id0 : Nat) (l : List AlarmNode) (e : AlarmNode) (h : getAlarm id0 l = some e) : e ∈ l ∧ (e.id == id0) := by
  induction l generalizing e with
  | nil => simp [getAlarm] at h
  | cons a0 t ih => first | grind [getAlarm] | (simp only [getAlarm] at h; (repeat' split at h) <;> grind)
grind_pattern getAlarm_pk_hh => getAlarm id0 l, some e
theorem getAlarm_pk (id0 : Nat) (l : List AlarmNode) (e : AlarmNode) (h : getAlarm id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getAlarm] at h
  | cons a0 t ih => first | grind [getAlarm] | (simp only [getAlarm] at h; (repeat' split at h) <;> grind)
--auto
theorem ma (l : List AlarmNode) : (∀ w, minArmedExpires l = some w → (∃ a ∈ l, a.armed = true ∧ a.expiresNs = w) ∧ ∀ a ∈ l, a.armed = true → w ≤ a.expiresNs) ∧ (minArmedExpires l = none → ∀ a ∈ l, a.armed = true → False) := by
  induction l with
  | nil => exact ⟨fun w h => (by cases h), fun _ a m => (by cases m)⟩
  | cons b t ih =>
    simp only [minArmedExpires]; cases x : b.armed with
    | false =>
      refine ⟨fun w h => ?_, fun h => List.forall_mem_cons.2 ⟨fun y => (by rw [x] at y; cases y), ih.2 h⟩⟩
      obtain ⟨⟨a, m, z⟩, q⟩ := ih.1 w h
      exact ⟨⟨a, List.mem_cons_of_mem _ m, z⟩, List.forall_mem_cons.2 ⟨fun y => (by rw [x] at y; cases y), q⟩⟩
    | true => cases e : minArmedExpires t with
      | none =>
        refine ⟨fun w h => ?_, fun h => (by cases h)⟩
        cases h; exact ⟨⟨b, by simp, x, rfl⟩, List.forall_mem_cons.2 ⟨fun _ => Nat.le_refl _, fun a m y => (ih.2 e a m y).elim⟩⟩
      | some v =>
        refine ⟨fun w h => ?_, fun h => (by cases h)⟩
        cases h; obtain ⟨⟨a, m, z⟩, q⟩ := ih.1 v e
        refine ⟨?_, List.forall_mem_cons.2 ⟨fun _ => Nat.min_le_left _ _, fun a m y => Nat.le_trans (Nat.min_le_right _ _) (q a m y)⟩⟩
        by_cases c : b.expiresNs ≤ v
        · exact ⟨b, by simp, x, (Nat.min_eq_left c).symm⟩
        · exact ⟨a, List.mem_cons_of_mem _ m, z.1, z.2.trans (Nat.min_eq_right (by omega)).symm⟩
--nohint ma

set_option maxHeartbeats 0 in
theorem step_ok (s : AlarmState) (op : AlarmOp) (h : ValidAlarm s) : ValidAlarm (stepAlarm s op) := by
  simp only [ValidAlarm] at h
  cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidAlarm]); (repeat' apply And.intro)))
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · omega
  · grind []
  · grind []
  · grind [minArmedExpires]
  · grind [NoDupNat, getAlarm, mapAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]
  · omega
  · grind [getAlarm, mapAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, getAlarm_gs, getAlarm_gn, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, getAlarm_pk]
  · grind [getAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, getAlarm_gs, getAlarm_gn, getAlarm_pk]
  · grind [getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, getAlarm_gs, getAlarm_gn, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, getAlarm_pk]
  · grind [NoDupNat, getAlarm, mapAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]
  · omega
  · grind [getAlarm, mapAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, getAlarm_gs, getAlarm_gn, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, getAlarm_pk]
  · grind [getAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, getAlarm_gs, getAlarm_gn, getAlarm_pk]
  · grind [getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, getAlarm_gs, getAlarm_gn, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, getAlarm_pk]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · omega
  · grind []
  · grind []
  · grind [minArmedExpires]
  · grind [NoDupNat, getAlarm, mapAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]
  · omega
  · grind [getAlarm, mapAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, getAlarm_gs, getAlarm_gn, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, getAlarm_pk]
  · grind [getAlarm, getAlarm_mem, getAlarm_none, getAlarm_isNone, getAlarm_gs, getAlarm_gn, getAlarm_pk]
  · grind [getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, getAlarm_gs, getAlarm_gn, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, getAlarm_pk]
  · grind [NoDupNat, minArmedExpires, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · omega
  · grind [minArmedExpires]
  · grind [minArmedExpires]
  · grind [minArmedExpires]
  · grind [NoDupNat, minArmedExpires, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · omega
  · grind [minArmedExpires]
  · grind [minArmedExpires]
  · rename_i e c; intro _; exact ⟨e.symm, fun w z => (by cases z; exact ⟨Nat.lt_of_not_le c, (ma _).1 _ e⟩)⟩
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · omega
  · grind []
  · grind []
  · grind [minArmedExpires]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · omega
  · grind []
  · grind []
  · grind [minArmedExpires]
theorem run_ok (ops : List AlarmOp) : ∀ s, ValidAlarm s → ValidAlarm (runAlarm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidAlarm (initAlarm ) := by
  first | (simp [ValidAlarm, initAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; done) | grind [ValidAlarm, initAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk] | (simp [ValidAlarm, initAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; omega)
theorem reach_ok  (ops : List AlarmOp) : ValidAlarm (runAlarm (initAlarm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runAlarm (initAlarm ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAlarm, initAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; done) | grind [ValidAlarm, initAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk] | (simp [ValidAlarm, initAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; omega))
  · (simp_all [NoDupNat, getAlarm, mapAlarm, minArmedExpires, initAlarm, stepAlarm, runAlarm, ValidAlarm, alarmWitnessTrace, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; done)
  · (simp_all [NoDupNat, getAlarm, mapAlarm, minArmedExpires, initAlarm, stepAlarm, runAlarm, ValidAlarm, alarmWitnessTrace, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; done)
  · grind [ValidAlarm, stepAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]
  · grind [ValidAlarm, stepAlarm, NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]
  · omega
  · rename_i s m h c e l a k r; have q : (stepAlarm s .suspend).alarms = s.alarms := by
      simp only [stepAlarm]; repeat' split
      all_goals rfl
    rw [q] at k; exact ((ma _).1 _ e).2 a k r
  · (simp_all [NoDupNat, getAlarm, mapAlarm, minArmedExpires, initAlarm, stepAlarm, runAlarm, ValidAlarm, alarmWitnessTrace, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; done)
  · (simp_all [NoDupNat, getAlarm, mapAlarm, minArmedExpires, initAlarm, stepAlarm, runAlarm, ValidAlarm, alarmWitnessTrace, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; done)
  · (simp_all [NoDupNat, getAlarm, mapAlarm, minArmedExpires, initAlarm, stepAlarm, runAlarm, ValidAlarm, alarmWitnessTrace, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAlarm]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getAlarm, mapAlarm, minArmedExpires, getAlarm_mem, getAlarm_none, getAlarm_isNone, mapAlarm_mem, mapAlarm_same, mapAlarm_other, mapAlarm_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getAlarm_gs, getAlarm_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapAlarm_id, mapAlarm_yw, mapAlarm_getAlarm_fs, mapAlarm_getAlarm_fo, mapAlarm_NoDupNat_yk, getAlarm_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
