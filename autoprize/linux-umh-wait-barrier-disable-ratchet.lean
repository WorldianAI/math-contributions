/-
  AutoPrize (autoprize.org), problem linux-umh-wait-barrier-disable-ratchet
  Accepted 2026-12-31, proof id 60261, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getReq_mem (k : Nat) (l : List UmhReq) (e : UmhReq) (h : getReq k l = some e) : e ∈ l ∧ e.reqId = k := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
theorem getReq_none (k : Nat) (l : List UmhReq) (h : getReq k l = none) : ∀ e ∈ l, e.reqId ≠ k := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
theorem getReq_isNone (k : Nat) (l : List UmhReq) (h : (getReq k l).isSome = false) : getReq k l = none := by
  induction l <;> first | grind [getReq, Option.isSome] | grind (splits := 20) [getReq, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getReq_gs (rid : Nat) (l : List UmhReq) (x : UmhReq) (h : getReq rid l = some x) : x ∈ l ∧ (x.reqId == rid) := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
theorem getReq_gn (rid : Nat) (l : List UmhReq) (h : getReq rid l = none) : ∀ x ∈ l, ¬(x.reqId == rid) := by
  induction l <;> first | grind [getReq] | grind (splits := 20) [getReq, Option.isSome]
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
theorem NoDupNat_reqId_ap_id (a : UmhReq) (l : List UmhReq) (h : NoDupNat (l.map (·.reqId))) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_UmhReq_reqId_uq_hh (l : List UmhReq) (hn : NoDupNat (l.map (·.reqId))) (x y : UmhReq) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_UmhReq_reqId_ax_hh (l : List UmhReq) (a : UmhReq) (hn : NoDupNat (l.map (·.reqId))) (h : ∀ y ∈ l, y.reqId ≠ a.reqId) : NoDupNat ((l ++ [a]).map (·.reqId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getReq_pk_hh (rid0 : Nat) (l : List UmhReq) (e : UmhReq) (h : getReq rid0 l = some e) : e ∈ l ∧ (e.reqId == rid0) := by
  induction l generalizing e with
  | nil => simp [getReq] at h
  | cons a0 t ih => first | grind [getReq] | (simp only [getReq] at h; (repeat' split at h) <;> grind)
grind_pattern getReq_pk_hh => getReq rid0 l, some e
theorem getReq_pk (rid0 : Nat) (l : List UmhReq) (e : UmhReq) (h : getReq rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getReq] at h
  | cons a0 t ih => first | grind [getReq] | (simp only [getReq] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem mi (g : UmhReq → UmhReq) (l : List UmhReq) (hg : ∀ x, (g x).reqId = x.reqId) : (l.map g).map (fun x => x.reqId) = l.map (fun x => x.reqId) := by
  rw [List.map_map]; exact List.map_congr_left (fun x _ => hg x)
theorem uq (k : Nat) (l : List UmhReq) (v : UmhReq) (e : getReq k l = some v) (d : NoDupNat (l.map (fun x => x.reqId))) (x : UmhReq) (hx : x ∈ l) (c : x.reqId = k) : x = v := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [getReq] at e; simp only [List.map_cons, NoDupNat] at d; split at e
    · rename_i z; simp at z; cases e; rcases List.mem_cons.1 hx with g | g
      · exact g
      · exact absurd (List.mem_map.2 ⟨x, g, c.trans z.symm⟩) d.1
    · rename_i z; rcases List.mem_cons.1 hx with g | g
      · rw [g] at c; exact absurd (by simpa using c) z
      · exact ih e d.2 g
theorem vm (a b : Nat) (r : UmhReq) (h : a ≤ b) (v : ValidReq a r) : ValidReq b r := by
  unfold ValidReq at v ⊢; obtain ⟨v1, v2, v3, v4, v5, v6⟩ := v
  exact ⟨v1, fun q => by have := v2 q; omega, fun q => by have := v3 q; omega, fun q => ⟨(v4 q).1, (v4 q).2.1, Nat.lt_of_lt_of_le (v4 q).2.2.1 h, (v4 q).2.2.2⟩, fun q => ⟨(v5 q).1, fun p => by have := (v5 q).2 p; omega⟩, fun q => ⟨(v6 q).1, fun p => by have := (v6 q).2 p; omega⟩⟩
theorem ds (ops : List UmhOp) : ∀ s : UmhState, s.disableState = .disabled → (runUmh s ops).disableState = .disabled ∧ (runUmh s ops).admittedCount = s.admittedCount := by
  induction ops with
  | nil => exact fun s h => ⟨h, rfl⟩
  | cons a t ih =>
    intro s h; have z : (stepUmh s a).disableState = .disabled ∧ (stepUmh s a).admittedCount = s.admittedCount := by
      cases a with
      | callHelper k m => simp only [stepUmh]; rw [if_pos (by rw [h]; rfl)]; exact ⟨h, rfl⟩
      | completeExec k => simp only [stepUmh]; repeat' split
                          all_goals exact ⟨h, rfl⟩
      | completeProc k => simp only [stepUmh]; repeat' split
                          all_goals exact ⟨h, rfl⟩
      | setFreezing => simp only [stepUmh]; rw [if_neg (by rw [h]; decide)]; exact ⟨h, rfl⟩
      | clearFreezing => simp only [stepUmh]; rw [if_neg (by rw [h]; decide)]; exact ⟨h, rfl⟩
      | shutdownDisable => exact ⟨rfl, rfl⟩
    have i := ih _ z.1; exact ⟨i.1, i.2.trans z.2⟩
--nohint nn
--nohint mi
--nohint uq
--nohint vm
--nohint ds

set_option maxHeartbeats 0 in
theorem step_ok (s : UmhState) (op : UmhOp) (h : ValidUmh s) : ValidUmh (stepUmh s op) := by
  simp only [ValidUmh] at h
  cases op <;> (try simp only [stepUmh]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidUmh]); (repeat' apply And.intro)))
  · grind [NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]
  · omega
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · grind [NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]
  · omega
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · have q := h.1; rw [nn] at q ⊢; rw [mi]; exact q; intro x; split <;> rfl
  · omega
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · rename_i k _ v e n m; intro r hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr; split
    · rename_i c; have z := uq _ _ _ e h.1 x hx (by simpa using c); subst z; have g := h.2.2.2 x hx
      simp at n m; have hc := h.2.1; unfold ValidReq at g ⊢; dsimp only; cases hm : x.mode <;> cases hr : x.callerReturned <;> simp_all <;> omega
    · exact vm _ _ _ (by omega) (h.2.2.2 x hx)
  · have q := h.1; rw [nn] at q ⊢; rw [mi]; exact q; intro x; split <;> rfl
  · omega
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · rename_i k _ v e n m; intro r hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr; split
    · rename_i c; have z := uq _ _ _ e h.1 x hx (by simpa using c); subst z; have g := h.2.2.2 x hx
      simp at n m; have hc := h.2.1; unfold ValidReq at g ⊢; dsimp only; cases hm : x.mode <;> cases hr : x.callerReturned <;> simp_all <;> omega
    · exact vm _ _ _ (by omega) (h.2.2.2 x hx)
  · have q := h.1; rw [nn] at q ⊢; rw [mi]; exact q; intro x; split <;> rfl
  · omega
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · rename_i k _ v e n m; intro r hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr; split
    · rename_i c; have z := uq _ _ _ e h.1 x hx (by simpa using c); subst z; have g := h.2.2.2 x hx
      simp at n m; have hc := h.2.1; unfold ValidReq at g ⊢; dsimp only; cases hm : x.mode <;> cases hr : x.callerReturned <;> simp_all <;> omega
    · exact vm _ _ _ (by omega) (h.2.2.2 x hx)
  · have q := h.1; rw [nn] at q ⊢; rw [mi]; exact q; intro x; split <;> rfl
  · omega
  · grind [getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, getReq_gs, getReq_gn, getReq_pk]
  · rename_i k _ v e n m; intro r hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr; split
    · rename_i c; have z := uq _ _ _ e h.1 x hx (by simpa using c); subst z; have g := h.2.2.2 x hx
      simp at n m; have hc := h.2.1; unfold ValidReq at g ⊢; dsimp only; cases hm : x.mode <;> cases hr : x.callerReturned <;> simp_all <;> omega
    · exact vm _ _ _ (by omega) (h.2.2.2 x hx)
theorem run_ok (ops : List UmhOp) : ∀ s, ValidUmh s → ValidUmh (runUmh s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidUmh (initUmh ) := by
  first | (simp [ValidUmh, initUmh, NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done) | grind [ValidUmh, initUmh, NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk] | (simp [ValidUmh, initUmh, NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; omega)
theorem reach_ok  (ops : List UmhOp) : ValidUmh (runUmh (initUmh ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runUmh (initUmh ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidUmh, initUmh, NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done) | grind [ValidUmh, initUmh, NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk] | (simp [ValidUmh, initUmh, NoDupNat, getReq, ValidReq, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; omega))
  · exact (ds _ _ (by assumption)).1
  · exact (ds _ _ (by assumption)).2
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [NoDupNat, getReq, initUmh, stepUmh, runUmh, ValidReq, ValidUmh, umhWitnessTrace, getReq_mem, getReq_none, getReq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReq_gs, getReq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_reqId_ap_id, getReq_pk]; done)
