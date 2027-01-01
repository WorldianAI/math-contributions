/-
  AutoPrize (autoprize.org), problem linux-arm64-mte-granule-async-sync-gate
  Accepted 2026-12-31, proof id 61233, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getGranule_mem (k : Nat) (l : List TagGranule) (e : TagGranule) (h : getGranule k l = some e) : e ∈ l ∧ e.granuleIdx = k := by
  induction l <;> first | grind [getGranule] | grind (splits := 20) [getGranule, Option.isSome]
theorem getGranule_none (k : Nat) (l : List TagGranule) (h : getGranule k l = none) : ∀ e ∈ l, e.granuleIdx ≠ k := by
  induction l <;> first | grind [getGranule] | grind (splits := 20) [getGranule, Option.isSome]
theorem getGranule_isNone (k : Nat) (l : List TagGranule) (h : (getGranule k l).isSome = false) : getGranule k l = none := by
  induction l <;> first | grind [getGranule, Option.isSome] | grind (splits := 20) [getGranule, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getGranule_gs (idx : Nat) (l : List TagGranule) (x : TagGranule) (h : getGranule idx l = some x) : x ∈ l ∧ (x.granuleIdx == idx) := by
  induction l <;> first | grind [getGranule] | grind (splits := 20) [getGranule, Option.isSome]
theorem getGranule_gn (idx : Nat) (l : List TagGranule) (h : getGranule idx l = none) : ∀ x ∈ l, ¬(x.granuleIdx == idx) := by
  induction l <;> first | grind [getGranule] | grind (splits := 20) [getGranule, Option.isSome]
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
theorem NoDupNat_granuleIdx_ap_id (a : TagGranule) (l : List TagGranule) (h : NoDupNat (l.map (·.granuleIdx))) (h2 : ∀ x ∈ l, x.granuleIdx ≠ a.granuleIdx) : NoDupNat ((l ++ [a]).map (·.granuleIdx)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem upsertGranule_granuleIdx_up_hh (idx tag : Nat) (l : List TagGranule) (x : Nat) (h : x ∈ (upsertGranule idx tag l).map (·.granuleIdx)) : x = idx ∨ x ∈ l.map (·.granuleIdx) := by
  induction l with
  | nil => simpa [upsertGranule] using h
  | cons a0 t ih => simp only [upsertGranule] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem upsertGranule_granuleIdx_un_hh (idx tag : Nat) (l : List TagGranule) (h : (l.map (·.granuleIdx)).Nodup) : ((upsertGranule idx tag l).map (·.granuleIdx)).Nodup := by
  induction l with
  | nil => simp [upsertGranule]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := upsertGranule_granuleIdx_up_hh idx tag t
    simp only [upsertGranule]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem NoDupNat_granuleIdx_upsertGranule_id (idx tag : Nat) (l : List TagGranule) (h : NoDupNat (l.map (·.granuleIdx))) : NoDupNat ((upsertGranule idx tag l).map (·.granuleIdx)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact upsertGranule_granuleIdx_un_hh idx tag l h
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
theorem NoDupNat_TagGranule_granuleIdx_uq_hh (l : List TagGranule) (hn : NoDupNat (l.map (·.granuleIdx))) (x y : TagGranule) (hx : x ∈ l) (hy : y ∈ l) (e : x.granuleIdx = y.granuleIdx) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_TagGranule_granuleIdx_ax_hh (l : List TagGranule) (a : TagGranule) (hn : NoDupNat (l.map (·.granuleIdx))) (h : ∀ y ∈ l, y.granuleIdx ≠ a.granuleIdx) : NoDupNat ((l ++ [a]).map (·.granuleIdx)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getGranule_pk_hh (idx0 : Nat) (l : List TagGranule) (e : TagGranule) (h : getGranule idx0 l = some e) : e ∈ l ∧ (e.granuleIdx == idx0) := by
  induction l generalizing e with
  | nil => simp [getGranule] at h
  | cons a0 t ih => first | grind [getGranule] | (simp only [getGranule] at h; (repeat' split at h) <;> grind)
grind_pattern getGranule_pk_hh => getGranule idx0 l, some e
theorem getGranule_pk (idx0 : Nat) (l : List TagGranule) (e : TagGranule) (h : getGranule idx0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getGranule] at h
  | cons a0 t ih => first | grind [getGranule] | (simp only [getGranule] at h; (repeat' split at h) <;> grind)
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
theorem mf (l : List TagGranule) (h : NoDupNat (l.map (·.granuleIdx))) (d : TagGranule) (m : d ∈ l) : getGranule d.granuleIdx l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getGranule]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem cA (s : MteState) (g : TagGranule) (o : Nat) (h : ValidMte s) (m : g ∈ s.granules) (b : o < MTE_GRANULE_SIZE) : stepMte s (.memAccess (g.granuleIdx * MTE_GRANULE_SIZE + o) g.allocTag) = { s with okCount := s.okCount + 1 } := by
  have q : (g.granuleIdx * MTE_GRANULE_SIZE + o) / MTE_GRANULE_SIZE = g.granuleIdx := by simp only [MTE_GRANULE_SIZE] at b ⊢; omega
  have t := h.2.1 g m
  simp only [stepMte]; rw [if_neg (by omega), q, mf _ h.1 g m]; simp
theorem cS (s : MteState) (g : TagGranule) (o t : Nat) (h : ValidMte s) (m : g ∈ s.granules) (b : o < MTE_GRANULE_SIZE) (l : t < MTE_TAG_MOD) (n : t ≠ g.allocTag) (tc : s.tco = false) (tm : s.tcf = .tcfSync) : stepMte s (.memAccess (g.granuleIdx * MTE_GRANULE_SIZE + o) t) = { s with syncFaultCount := s.syncFaultCount + 1 } := by
  have q : (g.granuleIdx * MTE_GRANULE_SIZE + o) / MTE_GRANULE_SIZE = g.granuleIdx := by simp only [MTE_GRANULE_SIZE] at b ⊢; omega
  simp only [stepMte]; rw [if_neg (by omega), q, mf _ h.1 g m]; (try dsimp only); rw [if_neg (by simp [tc, n]), tm]
theorem cT (s : MteState) (g : TagGranule) (o t : Nat) (h : ValidMte s) (m : g ∈ s.granules) (b : o < MTE_GRANULE_SIZE) (l : t < MTE_TAG_MOD) (n : t ≠ g.allocTag) (tc : s.tco = false) (tm : s.tcf = .tcfAsync) : stepMte s (.memAccess (g.granuleIdx * MTE_GRANULE_SIZE + o) t) = { s with tfsrPending := true, asyncFaultCount := s.asyncFaultCount + 1 } := by
  have q : (g.granuleIdx * MTE_GRANULE_SIZE + o) / MTE_GRANULE_SIZE = g.granuleIdx := by simp only [MTE_GRANULE_SIZE] at b ⊢; omega
  simp only [stepMte]; rw [if_neg (by omega), q, mf _ h.1 g m]; (try dsimp only); rw [if_neg (by simp [tc, n]), tm]
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint mf
--nohint cA
--nohint cS
--nohint cT
theorem ug (i t : Nat) (l : List TagGranule) (h : NoDupNat (l.map (·.granuleIdx))) : NoDupNat ((upsertGranule i t l).map (·.granuleIdx)) ∧ (∀ k ∈ (upsertGranule i t l).map (·.granuleIdx), k = i ∨ k ∈ l.map (·.granuleIdx)) ∧ ∀ x ∈ upsertGranule i t l, x.allocTag = t ∨ x ∈ l := by
  induction l with
  | nil => exact ⟨⟨fun m => (by cases m), trivial⟩, fun k m => Or.inl (List.mem_singleton.1 m), fun x m => Or.inl (by rw [List.mem_singleton.1 m])⟩
  | cons a r ih =>
    obtain ⟨i1, i2, i3⟩ := ih h.2; simp only [upsertGranule]; split
    · refine ⟨h, fun k m => Or.inr m, fun x m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · exact Or.inl (by rw [m])
      · exact Or.inr (List.mem_cons_of_mem _ m)
    · rename_i z; refine ⟨⟨fun m => ?_, i1⟩, fun k m => ?_, fun x m => ?_⟩
      · rcases i2 _ m with q | q
        · exact z (by simpa using q)
        · exact h.1 q
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inr (by rw [m]; exact List.mem_cons_self)
        · exact (i2 k m).imp id (List.mem_cons_of_mem _)
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inr (by rw [m]; exact List.mem_cons_self)
        · exact (i3 x m).imp id (List.mem_cons_of_mem _)
theorem step_ok (s : MteState) (o : MteOp) (h : ValidMte s) : ValidMte (stepMte s o) := by
  have ⟨h1, h2, h3⟩ := h
  cases o with
  | setTcf m => exact h
  | setTco m => exact h
  | setAllocTag a t =>
    simp only [stepMte]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; have u := ug (a / MTE_GRANULE_SIZE) t _ h1
      exact ⟨u.1, fun x m => (u.2.2 x m).elim (fun q => by rw [q]; omega) (h2 x), h3⟩
  | memAccess a t =>
    simp only [stepMte]; split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · split
          · exact h
          · exact h
          · refine ⟨h1, h2, ?_⟩; simp only [if_true]; split at h3 <;> omega
  | kernelExitCheckTfsr =>
    simp only [stepMte]; split
    · rename_i z; rw [if_pos z] at h3; refine ⟨h1, h2, ?_⟩; simp only [Bool.false_eq_true, if_false]; omega
    · exact h



theorem run_ok (ops : List MteOp) : ∀ s, ValidMte s → ValidMte (runMte s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMte (initMte ) := by
  first | (simp [ValidMte, initMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]; done) | grind [ValidMte, initMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug] | (simp [ValidMte, initMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]; omega)
theorem reach_ok  (ops : List MteOp) : ValidMte (runMte (initMte ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMte (initMte ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMte, initMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]; done) | grind [ValidMte, initMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug] | (simp [ValidMte, initMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]; omega))
  · (simp_all [MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, initMte, stepMte, runMte, ValidMte, mteWitness, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]; done)
  · (simp_all [MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, initMte, stepMte, runMte, ValidMte, mteWitness, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]; done)
  · rename_i h m b; rw [cA _ _ _ h m b]
  · rename_i h m b; rw [cA _ _ _ h m b]
  · rename_i h m b; rw [cA _ _ _ h m b]
  · grind [ValidMte, stepMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]
  · grind [ValidMte, stepMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]
  · grind [ValidMte, stepMte, MTE_GRANULE_SIZE, MTE_TAG_MOD, NoDupNat, getGranule, upsertGranule, getGranule_mem, getGranule_none, getGranule_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getGranule_gs, getGranule_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_granuleIdx_ap_id, NoDupNat_granuleIdx_upsertGranule_id, getGranule_pk, ug]
  · rename_i h m b l n tc tm; rw [cS _ _ _ _ h m b l n tc tm]
  · rename_i h m b l n tc tm; rw [cS _ _ _ _ h m b l n tc tm]
  · rename_i h m b l n tc tm; rw [cT _ _ _ _ h m b l n tc tm]
  · rename_i h m b l n tc tm; rw [cT _ _ _ _ h m b l n tc tm]
  · rename_i h m b l n tc tm; rw [cT _ _ _ _ h m b l n tc tm]; simp only [stepMte]; rfl
  · rename_i h m b l n tc tm; rw [cT _ _ _ _ h m b l n tc tm]; simp only [stepMte]; rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
