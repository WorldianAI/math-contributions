/-
  AutoPrize (autoprize.org), problem linux-iouring-kbuf-pbuf-ring-advance-fsm
  Accepted 2026-12-31, proof id 59822, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem noDupNat_removeNat (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, noDupNat, removeNat_mem] | grind (splits := 20) [removeNat, noDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, noDupNat, removeNat_mem] | grind (splits := 20) [removeNat, noDupNat, removeNat_mem, Option.isSome]
theorem noDupNat_append (l : List Nat) (a : Nat) (h : noDupNat l) (h2 : a ∉ l) : noDupNat (l ++ [a]) := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_app (l : List Nat) (m : List Nat) (h : noDupNat (l ++ m)) : noDupNat l := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem inRing_ex_bid (k : Nat) (l : List RingBuf) : inRing k l = true ↔ ∃ e ∈ l, e.bid = k := by
  induction l <;> first | grind [inRing] | grind (splits := 20) [inRing, Option.isSome]
theorem inRing_gx (bid : Nat) (l : List RingBuf) : inRing bid l = true ↔ ∃ x ∈ l, (x.bid == bid) := by
  induction l <;> first | grind [inRing] | grind (splits := 20) [inRing, Option.isSome]
theorem noDupNat_nap (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDupNat] | grind (splits := 20) [noDupNat, Option.isSome]
theorem noDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : noDupNat l) : noDupNat (l.filter p) := by
  induction l <;> first | grind [noDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDupNat_ner (x : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (l.erase x) := by
  induction l <;> first | grind [noDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDupNat_nfl (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem inRing_app_or (bid : Nat) (l m : List RingBuf) : inRing bid (l ++ m) = (inRing bid l || inRing bid m) := by
  induction l <;> first | grind [inRing] | grind (splits := 20) [inRing, Option.isSome]
theorem noDupRing_n_hh (l : List RingBuf) : (noDupRing l) ↔ (l.map (·.bid)).Nodup := by
  induction l with
  | nil => simp [noDupRing]
  | cons a0 t ih => simp only [noDupRing, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih]; done) | grind [noDupNat, List.nodup_cons]
theorem noDupRing_ap_id (a : RingBuf) (l : List RingBuf) (h : noDupRing l) (h2 : ∀ x ∈ l, x.bid ≠ a.bid) : noDupRing (l ++ [a]) := by
  rw [noDupRing_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w87
theorem na (b : RingBuf) (l : List RingBuf) (h : noDupRing l) (h2 : inRing b.bid l = false) : noDupRing (l ++ [b]) := by
  induction l with
  | nil => simp [noDupRing]
  | cons a t ih =>
    simp only [inRing, Bool.or_eq_false_iff] at h2; refine ⟨fun x hx => ?_, ih h.2 h2.2⟩
    rcases List.mem_append.1 hx with q | q
    · exact h.1 x q
    · simp at q; rw [q]; have := h2.1; simp at this; exact fun e => this e.symm

theorem step_ok (s : KbufState) (op : KbufOp) (h : ValidKbuf s) : ValidKbuf (stepKbuf s op) := by
  simp only [ValidKbuf] at h
  cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKbuf]); (repeat' apply And.intro) <;> first | omega | grind [ValidKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na] | grind (splits := 20) [ValidKbuf, Option.isSome, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]) | ((skip) <;> grind [ValidKbuf, Option.isSome, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]) | (simp_all [Option.isSome]; grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]) | grind (splits := 25) (ematch := 10) [ValidKbuf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
theorem run_ok (ops : List KbufOp) : ∀ s, ValidKbuf s → ValidKbuf (runKbuf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (entries : Nat) : ValidKbuf (initKbuf entries) := by
  first | (simp [ValidKbuf, initKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]; done) | grind [ValidKbuf, initKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na] | (simp [ValidKbuf, initKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]; omega)
theorem reach_ok (entries : Nat) (ops : List KbufOp) : ValidKbuf (runKbuf (initKbuf entries) ops) := run_ok ops _ (init_ok entries)
grind_pattern reach_ok => runKbuf (initKbuf entries) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKbuf, initKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]; done) | grind [ValidKbuf, initKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na] | (simp [ValidKbuf, initKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]))
  · (simp_all [inRing, noDupRing, noDupNat, removeNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]; done)
  · (simp_all [inRing, noDupRing, noDupNat, removeNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]; done)
  · (simp_all [inRing, noDupRing, noDupNat, removeNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]; done)
  · grind [ValidKbuf, stepKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]
  · grind [ValidKbuf, stepKbuf, inRing, noDupRing, noDupNat, removeNat, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_append, noDupNat_app, noDupNat_cat, inRing_ex_bid, inRing_gx, noDupNat_nap, noDupNat_nfi, noDupNat_ner, noDupNat_nfl, inRing_app_or, noDupRing_ap_id, na]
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
