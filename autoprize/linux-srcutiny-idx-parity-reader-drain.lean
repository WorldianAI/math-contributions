/-
  AutoPrize (autoprize.org), problem linux-srcutiny-idx-parity-reader-drain
  Accepted 2026-12-31, proof id 61176, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getReader_mem (k : Nat) (l : List SrcuReader) (e : SrcuReader) (h : getReader k l = some e) : e ∈ l ∧ e.rid = k := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
theorem getReader_none (k : Nat) (l : List SrcuReader) (h : getReader k l = none) : ∀ e ∈ l, e.rid ≠ k := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
theorem getReader_isNone (k : Nat) (l : List SrcuReader) (h : (getReader k l).isSome = false) : getReader k l = none := by
  induction l <;> first | grind [getReader, Option.isSome] | grind (splits := 20) [getReader, Option.isSome, Option.isSome]
theorem removeReader_len (k : Nat) (l : List SrcuReader) (e : SrcuReader) (h : getReader k l = some e) : (removeReader k l).length + 1 = l.length := by
  induction l <;> first | grind [getReader, removeReader] | grind (splits := 20) [getReader, removeReader, Option.isSome]
theorem removeReader_mem (k : Nat) (l : List SrcuReader) (x : SrcuReader) (h : x ∈ removeReader k l) : x ∈ l := by
  induction l <;> first | grind [removeReader] | grind (splits := 20) [removeReader, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getReader_gs (rid : Nat) (l : List SrcuReader) (x : SrcuReader) (h : getReader rid l = some x) : x ∈ l ∧ (x.rid == rid) := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
theorem getReader_gn (rid : Nat) (l : List SrcuReader) (h : getReader rid l = none) : ∀ x ∈ l, ¬(x.rid == rid) := by
  induction l <;> first | grind [getReader] | grind (splits := 20) [getReader, Option.isSome]
theorem removeReader_gm (rid : Nat) (l : List SrcuReader) (x : SrcuReader) (h : x ∈ removeReader rid l) : x ∈ l := by
  induction l <;> first | grind [removeReader] | grind (splits := 20) [removeReader, Option.isSome]
theorem removeReader_gk (rid : Nat) (l : List SrcuReader) (x : SrcuReader) (h : x ∈ l) (hc : ¬(x.rid == rid)) : x ∈ removeReader rid l := by
  induction l <;> first | grind [removeReader] | grind (splits := 20) [removeReader, Option.isSome]
theorem removeReader_getReader_gl (rid : Nat) (l : List SrcuReader) (h : (getReader rid l).isSome = true) : (removeReader rid l).length + 1 = l.length := by
  induction l <;> first | grind [removeReader, getReader, Option.isSome] | grind (splits := 20) [removeReader, getReader, Option.isSome, Option.isSome]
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
theorem NoDupNat_rid_ap_id (a : SrcuReader) (l : List SrcuReader) (h : NoDupNat (l.map (·.rid))) (h2 : ∀ x ∈ l, x.rid ≠ a.rid) : NoDupNat ((l ++ [a]).map (·.rid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeReader_rid_s_hh (rid : Nat) (l : List SrcuReader) : ((removeReader rid l).map (·.rid)).Sublist (l.map (·.rid)) := by
  induction l with
  | nil => simp [removeReader]
  | cons a0 t ih =>
    simp only [removeReader, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_rid_removeReader_id (rid : Nat) (l : List SrcuReader) (h : NoDupNat (l.map (·.rid))) : NoDupNat ((removeReader rid l).map (·.rid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeReader_rid_s_hh rid l)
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
theorem NoDupNat_SrcuReader_rid_uq_hh (l : List SrcuReader) (hn : NoDupNat (l.map (·.rid))) (x y : SrcuReader) (hx : x ∈ l) (hy : y ∈ l) (e : x.rid = y.rid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SrcuReader_rid_ax_hh (l : List SrcuReader) (a : SrcuReader) (hn : NoDupNat (l.map (·.rid))) (h : ∀ y ∈ l, y.rid ≠ a.rid) : NoDupNat ((l ++ [a]).map (·.rid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getReader_pk_hh (rid0 : Nat) (l : List SrcuReader) (e : SrcuReader) (h : getReader rid0 l = some e) : e ∈ l ∧ (e.rid == rid0) := by
  induction l generalizing e with
  | nil => simp [getReader] at h
  | cons a0 t ih => first | grind [getReader] | (simp only [getReader] at h; (repeat' split at h) <;> grind)
grind_pattern getReader_pk_hh => getReader rid0 l, some e
theorem getReader_pk (rid0 : Nat) (l : List SrcuReader) (e : SrcuReader) (h : getReader rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getReader] at h
  | cons a0 t ih => first | grind [getReader] | (simp only [getReader] at h; (repeat' split at h) <;> grind)
theorem removeReader_rz_hh (rid0 : Nat) (l : List SrcuReader) (h : ∀ y ∈ l, y.rid ≠ rid0) : removeReader rid0 l = l := by
  induction l with
  | nil => simp [removeReader]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeReader, *]
theorem removeReader_rk_hh (rid0 : Nat) (l : List SrcuReader) (hn : (l.map (·.rid)).Nodup) (x : SrcuReader) : x ∈ removeReader rid0 l ↔ x ∈ l ∧ x.rid ≠ rid0 := by
  induction l with
  | nil => simp [removeReader]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeReader_rz_hh rid0 t; have hm : ∀ y ∈ t, y.rid ≠ a0.rid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.rid = rid0
    · have w := hz (by rw [← c]; exact hm); simp [removeReader, c, w]; grind
    · simp [removeReader, c, i]; grind
theorem List_length_removeReader_rm_hh  (rid0 : Nat) (l : List SrcuReader) (e : SrcuReader) (hn : (l.map (·.rid)).Nodup) (hm : e ∈ l) (hk : e.rid = rid0) : List.length  (removeReader rid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeReader_rz_hh rid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeReader, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.rid = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeReader, List.length_cons, c] at *; omega
theorem removeReader_NoDupNat_ri (rid0 : Nat) (l : List SrcuReader) (hn : NoDupNat (l.map (·.rid))) (x : SrcuReader) (h : x ∈ removeReader rid0 l) : x ∈ l ∧ x.rid ≠ rid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeReader_rk_hh _ l hn x).1 h
theorem List_length_removeReader_NoDupNat_rp_hh  (rid0 : Nat) (l : List SrcuReader) (e : SrcuReader) (hn : NoDupNat (l.map (·.rid))) (hm : e ∈ l) (hk : e.rid = rid0) : List.length  (removeReader rid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeReader_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeReader_NoDupNat_rp_hh => List.length  (removeReader rid0 l), e ∈ l
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem gn (i : Nat) (l : List SrcuReader) (h : getReader i l = none) : ∀ r ∈ l, r.rid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getReader] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List SrcuReader) (h : getReader i l = none) : i ∉ l.map (·.rid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem rs (i : Nat) (l : List SrcuReader) : (removeReader i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeReader]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem cf (i : Nat) (l : List SrcuReader) (a : Nat) : l.foldl (fun acc r => acc + if r.idx == i then 1 else 0) a = a + countIdx i l := by
  induction l generalizing a with
  | nil => rfl
  | cons b t ih => show List.foldl _ _ t = a + List.foldl _ _ t; rw [ih, ih]; dsimp only; omega
theorem cc (i : Nat) (b : SrcuReader) (l : List SrcuReader) : countIdx i (b :: l) = (if b.idx == i then 1 else 0) + countIdx i l := by
  show List.foldl _ _ l = _; rw [cf]; dsimp only; omega
theorem ca (i : Nat) (b : SrcuReader) (l : List SrcuReader) : countIdx i (l ++ [b]) = countIdx i l + (if b.idx == i then 1 else 0) := by
  induction l with
  | nil => rw [List.nil_append, cc]; exact Nat.add_comm _ _
  | cons c t ih => rw [List.cons_append, cc, cc, ih]; omega
theorem cr (k : Nat) (l : List SrcuReader) (r : SrcuReader) (h : getReader k l = some r) (i : Nat) : countIdx i (removeReader k l) + (if r.idx == i then 1 else 0) = countIdx i l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getReader] at h; simp only [removeReader]; split at h
                   · rename_i z; cases h; rw [if_pos z, cc]; omega
                   · rename_i z; rw [if_neg z, cc, cc, ← ih h]; omega
theorem step_ok (s : SrcuTinyState) (o : SrcuTinyOp) (h : ValidSrcuTiny s) : ValidSrcuTiny (stepSrcuTiny s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | readLock i =>
    simp only [stepSrcuTiny]; split
    · exact h
    · rename_i z; have z := oi _ (Bool.eq_false_iff.2 z)
      refine ⟨by dsimp only; rw [List.map_append]; exact na _ _ h1 (gk _ _ z), fun r m => ?_, by dsimp only; rw [ca, h3], by dsimp only; rw [ca, h4], h5, h6, h7⟩
      rcases List.mem_append.1 m with m | m
      · exact h2 r m
      · rw [List.mem_singleton.1 m]; show s.srcuIdx % 2 = 0 ∨ s.srcuIdx % 2 = 1; omega
  | readUnlock i =>
    simp only [stepSrcuTiny]; split
    · exact h
    · rename_i r e; have q := rs i s.readers; have c0 := cr _ _ _ e 0; have c1 := cr _ _ _ e 1
      refine ⟨ns _ _ h1 (q.map _), fun r m => h2 r (q.subset m), ?_, ?_, h5, h6, h7⟩
      · dsimp only; split at c0 <;> rename_i z
        · rw [if_pos z]; omega
        · rw [if_neg z]; omega
      · dsimp only; split at c1 <;> rename_i z
        · rw [if_pos z]; omega
        · rw [if_neg z]; omega
  | callSrcu i => exact ⟨h1, h2, h3, h4, h5, by simp only [stepSrcuTiny, List.length_append, List.length_cons, List.length_nil]; omega, h7⟩
  | startGp =>
    simp only [stepSrcuTiny]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at z; have q := h5 z.1; rw [q] at h6; simp only [List.length_nil] at h6
      exact ⟨h1, h2, h3, h4, fun e => (by cases e), by simp only [List.length_nil]; omega, h7⟩
  | completeGp =>
    simp only [stepSrcuTiny]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z
      refine ⟨h1, h2, h3, h4, fun _ => rfl, by simp only [List.length_append, List.length_map, List.length_nil]; omega, fun e m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact h7 e m
      · obtain ⟨x, m, q⟩ := List.mem_map.1 m; rw [← q]; dsimp only; omega
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint rs
--nohint cf
--nohint cc
--nohint ca
--nohint cr



theorem run_ok (ops : List SrcuTinyOp) : ∀ s, ValidSrcuTiny s → ValidSrcuTiny (runSrcuTiny s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSrcuTiny (initSrcuTiny ) := by
  first | (simp [ValidSrcuTiny, initSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; done) | grind [ValidSrcuTiny, initSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri] | (simp [ValidSrcuTiny, initSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; omega)
theorem reach_ok  (ops : List SrcuTinyOp) : ValidSrcuTiny (runSrcuTiny (initSrcuTiny ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSrcuTiny (initSrcuTiny ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSrcuTiny, initSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; done) | grind [ValidSrcuTiny, initSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri] | (simp [ValidSrcuTiny, initSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; omega))
  · (rename_i s ops h; (try clear h2); (try clear h3); induction ops generalizing s with
       | nil => exact Nat.le_refl _
       | cons op t ih =>
         simp only [runSrcuTiny]; refine Nat.le_trans ?_ (ih _ (step_ok _ _ h))
         simp only [ValidSrcuTiny] at h; cases op <;> (try simp only [stepSrcuTiny]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | rfl | omega | (dsimp only; omega) | grind [NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri])
  · (simp_all [NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, initSrcuTiny, rejSrcu, stepSrcuTiny, runSrcuTiny, ValidSrcuTiny, srcuTinyWitness, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; done)
  · grind [ValidSrcuTiny, stepSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]
  · grind [ValidSrcuTiny, stepSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]
  · (simp_all [NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, initSrcuTiny, rejSrcu, stepSrcuTiny, runSrcuTiny, ValidSrcuTiny, srcuTinyWitness, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, initSrcuTiny, rejSrcu, stepSrcuTiny, runSrcuTiny, ValidSrcuTiny, srcuTinyWitness, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, initSrcuTiny, rejSrcu, stepSrcuTiny, runSrcuTiny, ValidSrcuTiny, srcuTinyWitness, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]; done)
  · grind [ValidSrcuTiny, stepSrcuTiny, NoDupNat, activeIdx, drainIdx, getReader, removeReader, countIdx, lockAt, rejSrcu, getReader_mem, getReader_none, getReader_isNone, removeReader_len, removeReader_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getReader_gs, getReader_gn, removeReader_gm, removeReader_gk, removeReader_getReader_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id, NoDupNat_rid_removeReader_id, getReader_pk, removeReader_NoDupNat_ri]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
