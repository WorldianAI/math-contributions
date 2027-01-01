/-
  AutoPrize (autoprize.org), problem linux-x86-pat-memtype-rb-cache-conflict
  Accepted 2026-12-31, proof id 61167, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getRange_mem (k : Nat) (l : List MemtypeRange) (e : MemtypeRange) (h : getRange k l = some e) : e ∈ l ∧ e.rangeId = k := by
  induction l <;> first | grind [getRange] | grind (splits := 20) [getRange, Option.isSome]
theorem getRange_none (k : Nat) (l : List MemtypeRange) (h : getRange k l = none) : ∀ e ∈ l, e.rangeId ≠ k := by
  induction l <;> first | grind [getRange] | grind (splits := 20) [getRange, Option.isSome]
theorem getRange_isNone (k : Nat) (l : List MemtypeRange) (h : (getRange k l).isSome = false) : getRange k l = none := by
  induction l <;> first | grind [getRange, Option.isSome] | grind (splits := 20) [getRange, Option.isSome, Option.isSome]
theorem removeRange_len (k : Nat) (l : List MemtypeRange) (e : MemtypeRange) (h : getRange k l = some e) : (removeRange k l).length + 1 = l.length := by
  induction l <;> first | grind [getRange, removeRange] | grind (splits := 20) [getRange, removeRange, Option.isSome]
theorem removeRange_mem (k : Nat) (l : List MemtypeRange) (x : MemtypeRange) (h : x ∈ removeRange k l) : x ∈ l := by
  induction l <;> first | grind [removeRange] | grind (splits := 20) [removeRange, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getRange_gs (rid : Nat) (l : List MemtypeRange) (x : MemtypeRange) (h : getRange rid l = some x) : x ∈ l ∧ (x.rangeId == rid) := by
  induction l <;> first | grind [getRange] | grind (splits := 20) [getRange, Option.isSome]
theorem getRange_gn (rid : Nat) (l : List MemtypeRange) (h : getRange rid l = none) : ∀ x ∈ l, ¬(x.rangeId == rid) := by
  induction l <;> first | grind [getRange] | grind (splits := 20) [getRange, Option.isSome]
theorem removeRange_gm (rid : Nat) (l : List MemtypeRange) (x : MemtypeRange) (h : x ∈ removeRange rid l) : x ∈ l := by
  induction l <;> first | grind [removeRange] | grind (splits := 20) [removeRange, Option.isSome]
theorem removeRange_gk (rid : Nat) (l : List MemtypeRange) (x : MemtypeRange) (h : x ∈ l) (hc : ¬(x.rangeId == rid)) : x ∈ removeRange rid l := by
  induction l <;> first | grind [removeRange] | grind (splits := 20) [removeRange, Option.isSome]
theorem removeRange_getRange_gl (rid : Nat) (l : List MemtypeRange) (h : (getRange rid l).isSome = true) : (removeRange rid l).length + 1 = l.length := by
  induction l <;> first | grind [removeRange, getRange, Option.isSome] | grind (splits := 20) [removeRange, getRange, Option.isSome, Option.isSome]
theorem hasConflict_gx (sPfn ePfn : Nat) (mode : PatCacheMode) (l : List MemtypeRange) : hasConflict sPfn ePfn mode l = true ↔ ∃ x ∈ l, ((overlapsBool sPfn ePfn x.startPfn x.endPfn && x.mode != mode)) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasConflict_app_or (sPfn ePfn : Nat) (mode : PatCacheMode) (l m : List MemtypeRange) : hasConflict sPfn ePfn mode (l ++ m) = (hasConflict sPfn ePfn mode l || hasConflict sPfn ePfn mode m) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_rangeId_ap_id (a : MemtypeRange) (l : List MemtypeRange) (h : NoDupNat (l.map (·.rangeId))) (h2 : ∀ x ∈ l, x.rangeId ≠ a.rangeId) : NoDupNat ((l ++ [a]).map (·.rangeId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeRange_rangeId_s_hh (rid : Nat) (l : List MemtypeRange) : ((removeRange rid l).map (·.rangeId)).Sublist (l.map (·.rangeId)) := by
  induction l with
  | nil => simp [removeRange]
  | cons a0 t ih =>
    simp only [removeRange, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_rangeId_removeRange_id (rid : Nat) (l : List MemtypeRange) (h : NoDupNat (l.map (·.rangeId))) : NoDupNat ((removeRange rid l).map (·.rangeId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeRange_rangeId_s_hh rid l)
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
theorem NoDupNat_MemtypeRange_rangeId_uq_hh (l : List MemtypeRange) (hn : NoDupNat (l.map (·.rangeId))) (x y : MemtypeRange) (hx : x ∈ l) (hy : y ∈ l) (e : x.rangeId = y.rangeId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MemtypeRange_rangeId_ax_hh (l : List MemtypeRange) (a : MemtypeRange) (hn : NoDupNat (l.map (·.rangeId))) (h : ∀ y ∈ l, y.rangeId ≠ a.rangeId) : NoDupNat ((l ++ [a]).map (·.rangeId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getRange_pk_hh (rid0 : Nat) (l : List MemtypeRange) (e : MemtypeRange) (h : getRange rid0 l = some e) : e ∈ l ∧ (e.rangeId == rid0) := by
  induction l generalizing e with
  | nil => simp [getRange] at h
  | cons a0 t ih => first | grind [getRange] | (simp only [getRange] at h; (repeat' split at h) <;> grind)
grind_pattern getRange_pk_hh => getRange rid0 l, some e
theorem getRange_pk (rid0 : Nat) (l : List MemtypeRange) (e : MemtypeRange) (h : getRange rid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getRange] at h
  | cons a0 t ih => first | grind [getRange] | (simp only [getRange] at h; (repeat' split at h) <;> grind)
theorem removeRange_rz_hh (rid0 : Nat) (l : List MemtypeRange) (h : ∀ y ∈ l, y.rangeId ≠ rid0) : removeRange rid0 l = l := by
  induction l with
  | nil => simp [removeRange]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeRange, *]
theorem removeRange_rk_hh (rid0 : Nat) (l : List MemtypeRange) (hn : (l.map (·.rangeId)).Nodup) (x : MemtypeRange) : x ∈ removeRange rid0 l ↔ x ∈ l ∧ x.rangeId ≠ rid0 := by
  induction l with
  | nil => simp [removeRange]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeRange_rz_hh rid0 t; have hm : ∀ y ∈ t, y.rangeId ≠ a0.rangeId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.rangeId = rid0
    · have w := hz (by rw [← c]; exact hm); simp [removeRange, c, w]; grind
    · simp [removeRange, c, i]; grind
theorem List_length_removeRange_rm_hh  (rid0 : Nat) (l : List MemtypeRange) (e : MemtypeRange) (hn : (l.map (·.rangeId)).Nodup) (hm : e ∈ l) (hk : e.rangeId = rid0) : List.length  (removeRange rid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeRange_rz_hh rid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeRange, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.rangeId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeRange, List.length_cons, c] at *; omega
theorem removeRange_NoDupNat_ri (rid0 : Nat) (l : List MemtypeRange) (hn : NoDupNat (l.map (·.rangeId))) (x : MemtypeRange) (h : x ∈ removeRange rid0 l) : x ∈ l ∧ x.rangeId ≠ rid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeRange_rk_hh _ l hn x).1 h
theorem List_length_removeRange_NoDupNat_rp_hh  (rid0 : Nat) (l : List MemtypeRange) (e : MemtypeRange) (hn : NoDupNat (l.map (·.rangeId))) (hm : e ∈ l) (hk : e.rangeId = rid0) : List.length  (removeRange rid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeRange_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeRange_NoDupNat_rp_hh => List.length  (removeRange rid0 l), e ∈ l
--auto
theorem mb (a b : PatCacheMode) : (a != b) = false ↔ a = b := by cases a <;> cases b <;> decide
theorem gn (i : Nat) (l : List MemtypeRange) (h : getRange i l = none) : ∀ r ∈ l, r.rangeId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getRange] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem ga (i : Nat) (l : List MemtypeRange) (r : MemtypeRange) (h : getRange i l = none) (e : r.rangeId = i) : getRange i (l ++ [r]) = some r := by
  induction l with
  | nil => simp [getRange, e]
  | cons a t ih => simp only [getRange] at h; split at h
                   · cases h
                   · rename_i z; simp only [List.cons_append, getRange]; rw [if_neg z]; exact ih h
theorem hc (a b : Nat) (m : PatCacheMode) (l : List MemtypeRange) : hasConflict a b m l = false ↔ ∀ r ∈ l, overlapsBool a b r.startPfn r.endPfn = true → r.mode = m := by
  induction l with
  | nil => exact ⟨fun _ r m => (by cases m), fun _ => rfl⟩
  | cons c t ih =>
    simp only [hasConflict, Bool.or_eq_false_iff, Bool.and_eq_false_iff, ih, mb, List.forall_mem_cons]
    refine and_congr_left fun _ => ⟨fun h k => ?_, fun h => ?_⟩
    · rcases h with h | h
      · rw [h] at k; cases k
      · exact h
    · cases k : overlapsBool a b c.startPfn c.endPfn
      · exact Or.inl rfl
      · exact Or.inr (h k)
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a r ih =>
    simp only [List.mem_cons, not_or] at g; refine ⟨fun m => ?_, ih h.2 g.2⟩
    rcases List.mem_append.1 m with m | m
    · exact h.1 m
    · exact g.1 (List.mem_singleton.1 m).symm
theorem rm (i : Nat) (l : List MemtypeRange) (h : NoDupNat (l.map (·.rangeId))) (g : ¬ (getRange i l).isNone = true) : NoDupNat ((removeRange i l).map (·.rangeId)) ∧ (removeRange i l).length + 1 = l.length ∧ ∀ r ∈ removeRange i l, r ∈ l := by
  induction l with
  | nil => exact absurd rfl g
  | cons a t ih =>
    simp only [getRange] at g; simp only [removeRange]; split
    · exact ⟨h.2, rfl, fun r m => List.mem_cons_of_mem _ m⟩
    · rename_i z; rw [if_neg z] at g; obtain ⟨a1, a2, a3⟩ := ih h.2 g
      refine ⟨⟨fun m => h.1 ?_, a1⟩, congrArg (· + 1) a2, fun r m => ?_⟩
      · obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨x, a3 x m, q⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a3 r m)
theorem step_ok (s : PatState) (o : PatOp) (h : ValidPat s) : ValidPat (stepPat s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  cases o with
  | freeRange i =>
    simp only [stepPat]; split
    · exact h
    · rename_i z; obtain ⟨a1, a2, a3⟩ := rm _ _ h1 z
      exact ⟨a1, by dsimp only; omega, fun r m => h3 r (a3 r m), fun a m b n => h4 a (a3 a m) b (a3 b n)⟩
  | reserveRange i a b m =>
    simp only [stepPat]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; split
      · exact h
      · rename_i y; have y := (hc _ _ _ _).1 (Bool.eq_false_iff.2 y)
        have g : getRange i s.ranges = none := by
          cases e : getRange i s.ranges with
          | none => rfl
          | some r => rw [e] at z; exact absurd rfl z.2
        refine ⟨?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, fun r k => ?_, fun p k q n o => ?_⟩
        · dsimp only; rw [List.map_append]; refine na _ _ h1 fun k => ?_; obtain ⟨x, k, q⟩ := List.mem_map.1 k; exact gn _ _ g x k q
        · rcases List.mem_append.1 k with k | k
          · exact h3 r k
          · rw [List.mem_singleton.1 k]; dsimp only; omega
        · rcases List.mem_append.1 k with k | k <;> rcases List.mem_append.1 n with n | n
          · exact h4 p k q n o
          · rw [List.mem_singleton.1 n] at o ⊢; exact y p k (by simp only [overlapsBool, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨o.2, o.1⟩)
          · rw [List.mem_singleton.1 k] at o ⊢; exact (y q n (by simp only [overlapsBool, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨o.1, o.2⟩)).symm
          · rw [List.mem_singleton.1 k, List.mem_singleton.1 n]
theorem rv (s : PatState) (i a b : Nat) (m : PatCacheMode) (h : a < b) (g : getRange i s.ranges = none) (c : ∀ r ∈ s.ranges, overlapsBool a b r.startPfn r.endPfn = true → r.mode = m) : getRange i (stepPat s (.reserveRange i a b m)).ranges = some { rangeId := i, startPfn := a, endPfn := b, mode := m } := by
  simp only [stepPat]; rw [if_neg (by rw [g]; simp; omega), if_neg (by rw [(hc _ _ _ _).2 c]; simp)]; exact ga _ _ _ g rfl
--nohint mb
--nohint gn
--nohint ga
--nohint hc
--nohint na
--nohint rm
--nohint rv



theorem run_ok (ops : List PatOp) : ∀ s, ValidPat s → ValidPat (runPat s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPat (initPat ) := by
  first | (simp [ValidPat, initPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]; done) | grind [ValidPat, initPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri] | (simp [ValidPat, initPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]; omega)
theorem reach_ok  (ops : List PatOp) : ValidPat (runPat (initPat ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPat (initPat ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPat, initPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]; done) | grind [ValidPat, initPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri] | (simp [ValidPat, initPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]; omega))
  · grind [ValidPat, stepPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]
  · grind [ValidPat, stepPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]
  · grind [ValidPat, stepPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]
  · grind [ValidPat, stepPat, NoDupNat, overlapsBool, Overlaps, CoversPfn, getRange, removeRange, hasConflict, getRange_mem, getRange_none, getRange_isNone, removeRange_len, removeRange_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getRange_gs, getRange_gn, removeRange_gm, removeRange_gk, removeRange_getRange_gl, hasConflict_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasConflict_app_or, NoDupNat_rangeId_ap_id, NoDupNat_rangeId_removeRange_id, getRange_pk, removeRange_NoDupNat_ri]
  · rename_i a b c; exact rv _ _ _ _ _ a b c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
