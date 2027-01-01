/-
  AutoPrize (autoprize.org), problem linux-blkmq-sched-elevator-freeze-drain-swap
  Accepted 2026-12-31, proof id 61158, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTag_mem (k : Nat) (l : List TagSlot) (e : TagSlot) (h : getTag k l = some e) : e ∈ l ∧ e.tagId = k := by
  induction l <;> first | grind [getTag] | grind (splits := 20) [getTag, Option.isSome]
theorem getTag_none (k : Nat) (l : List TagSlot) (h : getTag k l = none) : ∀ e ∈ l, e.tagId ≠ k := by
  induction l <;> first | grind [getTag] | grind (splits := 20) [getTag, Option.isSome]
theorem getTag_isNone (k : Nat) (l : List TagSlot) (h : (getTag k l).isSome = false) : getTag k l = none := by
  induction l <;> first | grind [getTag, Option.isSome] | grind (splits := 20) [getTag, Option.isSome, Option.isSome]
theorem removeTag_len (k : Nat) (l : List TagSlot) (e : TagSlot) (h : getTag k l = some e) : (removeTag k l).length + 1 = l.length := by
  induction l <;> first | grind [getTag, removeTag] | grind (splits := 20) [getTag, removeTag, Option.isSome]
theorem removeTag_mem (k : Nat) (l : List TagSlot) (x : TagSlot) (h : x ∈ removeTag k l) : x ∈ l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getTag_gs (tid : Nat) (l : List TagSlot) (x : TagSlot) (h : getTag tid l = some x) : x ∈ l ∧ (x.tagId == tid) := by
  induction l <;> first | grind [getTag] | grind (splits := 20) [getTag, Option.isSome]
theorem getTag_gn (tid : Nat) (l : List TagSlot) (h : getTag tid l = none) : ∀ x ∈ l, ¬(x.tagId == tid) := by
  induction l <;> first | grind [getTag] | grind (splits := 20) [getTag, Option.isSome]
theorem removeTag_gm (tid : Nat) (l : List TagSlot) (x : TagSlot) (h : x ∈ removeTag tid l) : x ∈ l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem removeTag_gk (tid : Nat) (l : List TagSlot) (x : TagSlot) (h : x ∈ l) (hc : ¬(x.tagId == tid)) : x ∈ removeTag tid l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem removeTag_getTag_gl (tid : Nat) (l : List TagSlot) (h : (getTag tid l).isSome = true) : (removeTag tid l).length + 1 = l.length := by
  induction l <;> first | grind [removeTag, getTag, Option.isSome] | grind (splits := 20) [removeTag, getTag, Option.isSome, Option.isSome]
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
theorem NoDupNat_tagId_ap_id (a : TagSlot) (l : List TagSlot) (h : NoDupNat (l.map (·.tagId))) (h2 : ∀ x ∈ l, x.tagId ≠ a.tagId) : NoDupNat ((l ++ [a]).map (·.tagId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeTag_tagId_s_hh (tid : Nat) (l : List TagSlot) : ((removeTag tid l).map (·.tagId)).Sublist (l.map (·.tagId)) := by
  induction l with
  | nil => simp [removeTag]
  | cons a0 t ih =>
    simp only [removeTag, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tagId_removeTag_id (tid : Nat) (l : List TagSlot) (h : NoDupNat (l.map (·.tagId))) : NoDupNat ((removeTag tid l).map (·.tagId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeTag_tagId_s_hh tid l)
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
theorem NoDupNat_TagSlot_tagId_uq_hh (l : List TagSlot) (hn : NoDupNat (l.map (·.tagId))) (x y : TagSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.tagId = y.tagId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_TagSlot_tagId_ax_hh (l : List TagSlot) (a : TagSlot) (hn : NoDupNat (l.map (·.tagId))) (h : ∀ y ∈ l, y.tagId ≠ a.tagId) : NoDupNat ((l ++ [a]).map (·.tagId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getTag_pk_hh (tid0 : Nat) (l : List TagSlot) (e : TagSlot) (h : getTag tid0 l = some e) : e ∈ l ∧ (e.tagId == tid0) := by
  induction l generalizing e with
  | nil => simp [getTag] at h
  | cons a0 t ih => first | grind [getTag] | (simp only [getTag] at h; (repeat' split at h) <;> grind)
grind_pattern getTag_pk_hh => getTag tid0 l, some e
theorem getTag_pk (tid0 : Nat) (l : List TagSlot) (e : TagSlot) (h : getTag tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getTag] at h
  | cons a0 t ih => first | grind [getTag] | (simp only [getTag] at h; (repeat' split at h) <;> grind)
theorem removeTag_rz_hh (tid0 : Nat) (l : List TagSlot) (h : ∀ y ∈ l, y.tagId ≠ tid0) : removeTag tid0 l = l := by
  induction l with
  | nil => simp [removeTag]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeTag, *]
theorem removeTag_rk_hh (tid0 : Nat) (l : List TagSlot) (hn : (l.map (·.tagId)).Nodup) (x : TagSlot) : x ∈ removeTag tid0 l ↔ x ∈ l ∧ x.tagId ≠ tid0 := by
  induction l with
  | nil => simp [removeTag]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeTag_rz_hh tid0 t; have hm : ∀ y ∈ t, y.tagId ≠ a0.tagId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.tagId = tid0
    · have w := hz (by rw [← c]; exact hm); simp [removeTag, c, w]; grind
    · simp [removeTag, c, i]; grind
theorem List_length_removeTag_rm_hh  (tid0 : Nat) (l : List TagSlot) (e : TagSlot) (hn : (l.map (·.tagId)).Nodup) (hm : e ∈ l) (hk : e.tagId = tid0) : List.length  (removeTag tid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeTag_rz_hh tid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeTag, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tagId = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeTag, List.length_cons, c] at *; omega
theorem removeTag_NoDupNat_ri (tid0 : Nat) (l : List TagSlot) (hn : NoDupNat (l.map (·.tagId))) (x : TagSlot) (h : x ∈ removeTag tid0 l) : x ∈ l ∧ x.tagId ≠ tid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeTag_rk_hh _ l hn x).1 h
theorem List_length_removeTag_NoDupNat_rp_hh  (tid0 : Nat) (l : List TagSlot) (e : TagSlot) (hn : NoDupNat (l.map (·.tagId))) (hm : e ∈ l) (hk : e.tagId = tid0) : List.length  (removeTag tid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeTag_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeTag_NoDupNat_rp_hh => List.length  (removeTag tid0 l), e ∈ l
set_option maxHeartbeats 0 in
theorem step_ok (s : SchedState) (op : SchedOp) (h : ValidSched s) : ValidSched (stepSched s op) := by
  simp only [ValidSched] at h
  cases op <;> (try simp only [stepSched]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSched]); (repeat' apply And.intro)))
  · grind [NoDupNat, getTag, getTag_mem, getTag_none, getTag_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, getTag_pk]
  · grind [getTag, getTag_mem, getTag_none, getTag_isNone, getTag_gs, getTag_gn, getTag_pk]
  · omega
  · grind [getTag, getTag_mem, getTag_none, getTag_isNone, getTag_gs, getTag_gn, getTag_pk]
  · grind [NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]
  · (simp_all [Option.isSome] <;> grind [getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri])
  · (simp_all [Option.isSome] <;> grind [getTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, getTag_gs, getTag_gn, removeTag_getTag_gl, getTag_pk])
  · grind [getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, getTag_pk]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id]
  · omega
  · omega
  · grind []
theorem run_ok (ops : List SchedOp) : ∀ s, ValidSched s → ValidSched (runSched s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (elev : ElevatorType) : ValidSched (initSched elev) := by
  first | (simp [ValidSched, initSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]; done) | grind [ValidSched, initSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri] | (simp [ValidSched, initSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]; omega)
theorem reach_ok (elev : ElevatorType) (ops : List SchedOp) : ValidSched (runSched (initSched elev) ops) := run_ok ops _ (init_ok elev)
grind_pattern reach_ok => runSched (initSched elev) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSched, initSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]; done) | grind [ValidSched, initSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri] | (simp [ValidSched, initSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]; omega))
  · (simp_all [NoDupNat, getTag, removeTag, initSched, stepSched, runSched, ValidSched, schedWitness, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getTag, removeTag, initSched, stepSched, runSched, ValidSched, schedWitness, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getTag, removeTag, initSched, stepSched, runSched, ValidSched, schedWitness, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]; done)
  · grind [ValidSched, stepSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]
  · grind [ValidSched, stepSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]
  · grind [ValidSched, stepSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]
  · grind [ValidSched, stepSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]
  · grind [ValidSched, stepSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]
  · grind [ValidSched, stepSched, NoDupNat, getTag, removeTag, getTag_mem, getTag_none, getTag_isNone, removeTag_len, removeTag_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTag_gs, getTag_gn, removeTag_gm, removeTag_gk, removeTag_getTag_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tagId_ap_id, NoDupNat_tagId_removeTag_id, getTag_pk, removeTag_NoDupNat_ri]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
