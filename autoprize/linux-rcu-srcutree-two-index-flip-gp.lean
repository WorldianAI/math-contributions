/-
  AutoPrize (autoprize.org), problem linux-rcu-srcutree-two-index-flip-gp
  Accepted 2026-12-31, proof id 60213, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem countIdx_app_add (b : Bool) (l m : List SrcuReader) : countIdx b (l ++ m) = countIdx b l + countIdx b m := by
  induction l <;> first | grind [countIdx] | grind (splits := 20) [countIdx, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_rid_ap_id (a : SrcuReader) (l : List SrcuReader) (h : NoDupNat (l.map (·.rid))) (h2 : ∀ x ∈ l, x.rid ≠ a.rid) : NoDupNat ((l ++ [a]).map (·.rid)) := by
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
theorem NoDupNat_SrcuReader_rid_uq_hh (l : List SrcuReader) (hn : NoDupNat (l.map (·.rid))) (x y : SrcuReader) (hx : x ∈ l) (hy : y ∈ l) (e : x.rid = y.rid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SrcuReader_rid_ax_hh (l : List SrcuReader) (a : SrcuReader) (hn : NoDupNat (l.map (·.rid))) (h : ∀ y ∈ l, y.rid ≠ a.rid) : NoDupNat ((l ++ [a]).map (·.rid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem countIdx_ml_hh (b0 : Bool) (l : List SrcuReader) (e : SrcuReader) (h : e ∈ l) : countIdx b0 [e] ≤ countIdx b0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countIdx]; omega
                    · have := ih g; simp only [countIdx] at *; omega
grind_pattern countIdx_ml_hh => countIdx b0 l, e ∈ l
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem rr (k : Nat) (i : Bool) (l : List SrcuReader) : ∀ m, removeReader k i l = some m → m.Sublist l ∧ ∀ b, countIdx b l = countIdx b m + (if (i == b) = true then 1 else 0) := by
  induction l with
  | nil => intro m h; cases h
  | cons a t ih =>
    intro m h; simp only [removeReader] at h; split at h
    · rename_i c; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at c; refine ⟨List.sublist_cons_self _ _, fun b => ?_⟩; simp only [countIdx, c.2]; omega
    · split at h
      · cases h
      · rename_i r e; cases h; have q := ih _ e; refine ⟨q.1.cons_cons _, fun b => ?_⟩; simp only [countIdx, q.2 b]; omega
theorem rn (k : Nat) (i : Bool) (l : List SrcuReader) (h : ∀ x ∈ l, x.rid = k → x.idx ≠ i) : removeReader k i l = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.forall_mem_cons] at h; simp only [removeReader]; rw [if_neg, ih h.2]
    simp only [Bool.and_eq_true, beq_iff_eq]; exact fun c => h.1 c.1 c.2
theorem uq (l : List SrcuReader) (h : (l.map (fun r => r.rid)).Nodup) (x y : SrcuReader) (hx : x ∈ l) (hy : y ∈ l) (e : x.rid = y.rid) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h; rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (List.mem_map.2 ⟨y, k, by rw [← e, g]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨x, g, by rw [e, k]⟩) h.1
    · exact ih h.2 g k
theorem nx (s : SrcuState) (r : SrcuReader) (i : Bool) (h : ValidSrcu s) (m : r ∈ s.readers) (n : i ≠ r.idx) : stepSrcu s (.readUnlock r.rid i) = { s with rejectTotal := s.rejectTotal + 1 } := by
  simp only [stepSrcu]; rw [rn _ _ _ (fun x hx e q => n (by rw [← uq _ ((nn _).1 h.1) x r hx m e]; exact q.symm))]
--nohint nn
--nohint rr
--nohint rn
--nohint uq
--nohint nx

set_option maxHeartbeats 0 in
theorem step_ok (s : SrcuState) (op : SrcuOp) (h : ValidSrcu s) : ValidSrcu (stepSrcu s op) := by
  have hv0 := h
  simp only [ValidSrcu] at h
  cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSrcu]); (repeat' apply And.intro)))
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_rid_ap_id]
  · grind [memNat, countIdx, memNat_iff, memNat_f, memNat_app, memNat_app_or, countIdx_app_add]
  · grind [memNat, countIdx, memNat_iff, memNat_f, memNat_app, memNat_app_or, countIdx_app_add]
  · omega
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_rid_ap_id]
  · grind [memNat, countIdx, memNat_iff, memNat_f, memNat_app, memNat_app_or, countIdx_app_add]
  · grind [memNat, countIdx, memNat_iff, memNat_f, memNat_app, memNat_app_or, countIdx_app_add]
  · omega
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · have q := rr _ _ _ _ (by assumption); rw [nn]; exact ((nn _).1 h.1).sublist (q.1.map _)
  · rename_i i _ _ e c; have q := (rr _ _ _ _ e).2 false; have a := h.2.1; cases i <;> simp at c q <;> omega
  · rename_i i _ _ e c; have q := (rr _ _ _ _ e).2 true; have a := h.2.2.1; cases i <;> simp at c q <;> omega
  · omega
  · have q := rr _ _ _ _ (by assumption); intro x hx; exact h.2.2.2.2 x (q.1.subset hx)
  · have q := rr _ _ _ _ (by assumption); rw [nn]; exact ((nn _).1 h.1).sublist (q.1.map _)
  · rename_i i _ _ e c; have q := (rr _ _ _ _ e).2 false; have a := h.2.1; cases i <;> simp at c q <;> omega
  · rename_i i _ _ e c; have q := (rr _ _ _ _ e).2 true; have a := h.2.2.1; cases i <;> simp at c q <;> omega
  · omega
  · have q := rr _ _ _ _ (by assumption); intro x hx; exact h.2.2.2.2 x (q.1.subset hx)
  · grind [NoDupNat, inactiveCleared, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id]
  · omega
  · omega
  · omega
  · grind [inactiveCleared]
  · grind [NoDupNat, inactiveCleared, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_rid_ap_id]
  · omega
  · omega
  · omega
  · grind [inactiveCleared]
theorem run_ok (ops : List SrcuOp) : ∀ s, ValidSrcu s → ValidSrcu (runSrcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSrcu (initSrcu ) := by
  first | (simp [ValidSrcu, initSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]; done) | grind [ValidSrcu, initSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id] | (simp [ValidSrcu, initSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]; omega)
theorem reach_ok  (ops : List SrcuOp) : ValidSrcu (runSrcu (initSrcu ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSrcu (initSrcu ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSrcu, initSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]; done) | grind [ValidSrcu, initSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id] | (simp [ValidSrcu, initSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]; omega))
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]
  · rw [nx _ _ _ (by assumption) (by assumption) (by assumption)]
  · rw [nx _ _ _ (by assumption) (by assumption) (by assumption)]
  · rw [nx _ _ _ (by assumption) (by assumption) (by assumption)]
  · rw [nx _ _ _ (by assumption) (by assumption) (by assumption)]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, countIdx, removeReader, inactiveCleared, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, countIdx_app_add, NoDupNat_rid_ap_id]))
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
