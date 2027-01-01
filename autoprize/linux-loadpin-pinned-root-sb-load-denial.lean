/-
  AutoPrize (autoprize.org), problem linux-loadpin-pinned-root-sb-load-denial
  Accepted 2026-12-31, proof id 61150, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getSb_mem (k : Nat) (l : List Superblock) (e : Superblock) (h : getSb k l = some e) : e ∈ l ∧ e.sbId = k := by
  induction l <;> first | grind [getSb] | grind (splits := 20) [getSb, Option.isSome]
theorem getSb_none (k : Nat) (l : List Superblock) (h : getSb k l = none) : ∀ e ∈ l, e.sbId ≠ k := by
  induction l <;> first | grind [getSb] | grind (splits := 20) [getSb, Option.isSome]
theorem getSb_isNone (k : Nat) (l : List Superblock) (h : (getSb k l).isSome = false) : getSb k l = none := by
  induction l <;> first | grind [getSb, Option.isSome] | grind (splits := 20) [getSb, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getSb_gs (sid : Nat) (l : List Superblock) (x : Superblock) (h : getSb sid l = some x) : x ∈ l ∧ (x.sbId == sid) := by
  induction l <;> first | grind [getSb] | grind (splits := 20) [getSb, Option.isSome]
theorem getSb_gn (sid : Nat) (l : List Superblock) (h : getSb sid l = none) : ∀ x ∈ l, ¬(x.sbId == sid) := by
  induction l <;> first | grind [getSb] | grind (splits := 20) [getSb, Option.isSome]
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
theorem NoDupNat_sbId_ap_id (a : Superblock) (l : List Superblock) (h : NoDupNat (l.map (·.sbId))) (h2 : ∀ x ∈ l, x.sbId ≠ a.sbId) : NoDupNat ((l ++ [a]).map (·.sbId)) := by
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
theorem NoDupNat_Superblock_sbId_uq_hh (l : List Superblock) (hn : NoDupNat (l.map (·.sbId))) (x y : Superblock) (hx : x ∈ l) (hy : y ∈ l) (e : x.sbId = y.sbId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Superblock_sbId_ax_hh (l : List Superblock) (a : Superblock) (hn : NoDupNat (l.map (·.sbId))) (h : ∀ y ∈ l, y.sbId ≠ a.sbId) : NoDupNat ((l ++ [a]).map (·.sbId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getSb_pk_hh (sid0 : Nat) (l : List Superblock) (e : Superblock) (h : getSb sid0 l = some e) : e ∈ l ∧ (e.sbId == sid0) := by
  induction l generalizing e with
  | nil => simp [getSb] at h
  | cons a0 t ih => first | grind [getSb] | (simp only [getSb] at h; (repeat' split at h) <;> grind)
grind_pattern getSb_pk_hh => getSb sid0 l, some e
theorem getSb_pk (sid0 : Nat) (l : List Superblock) (e : Superblock) (h : getSb sid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getSb] at h
  | cons a0 t ih => first | grind [getSb] | (simp only [getSb] at h; (repeat' split at h) <;> grind)
set_option maxHeartbeats 0 in
theorem step_ok (s : LoadPinState) (op : LoadPinOp) (h : ValidLoadPin s) : ValidLoadPin (stepLoadPin s op) := by
  simp only [ValidLoadPin] at h
  cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLoadPin]); (repeat' apply And.intro)))
  · grind [NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
  · grind [getSb, getSb_mem, getSb_none, getSb_isNone, getSb_gs, getSb_gn, getSb_pk]
theorem run_ok (ops : List LoadPinOp) : ∀ s, ValidLoadPin s → ValidLoadPin (runLoadPin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (enforce : Bool) : ValidLoadPin (initLoadPin enforce) := by
  first | (simp [ValidLoadPin, initLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]; done) | grind [ValidLoadPin, initLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk] | (simp [ValidLoadPin, initLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]; omega)
theorem reach_ok (enforce : Bool) (ops : List LoadPinOp) : ValidLoadPin (runLoadPin (initLoadPin enforce) ops) := run_ok ops _ (init_ok enforce)
grind_pattern reach_ok => runLoadPin (initLoadPin enforce) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLoadPin, initLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]; done) | grind [ValidLoadPin, initLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk] | (simp [ValidLoadPin, initLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]; omega))
  · (rename_i s x ops h h2; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runLoadPin]; done)
       | cons op t ih =>
         simp only [runLoadPin] at *
         apply ih <;> (cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidLoadPin, Option.isSome, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
       | cons op t ih =>
         simp only [runLoadPin] at *
         have h1 := ih (stepLoadPin s op)
         cases op <;> simp only [stepLoadPin] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk])
  · grind [ValidLoadPin, stepLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
  · grind [ValidLoadPin, stepLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
  · grind [ValidLoadPin, stepLoadPin, NoDupNat, getSb, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]
  · (simp_all [NoDupNat, getSb, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitness, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]; done)
  · (simp_all [NoDupNat, getSb, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitness, getSb_mem, getSb_none, getSb_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSb_gs, getSb_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_sbId_ap_id, getSb_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
