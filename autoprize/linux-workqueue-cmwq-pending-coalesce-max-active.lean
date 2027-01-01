/-
  AutoPrize (autoprize.org), problem linux-workqueue-cmwq-pending-coalesce-max-active
  Accepted 2026-12-31, proof id 59790, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeNat_pm (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ (removeNat k l).1) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_pl (k : Nat) (l : List Nat) (h : (removeNat k l).2 = true) : (removeNat k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_pf (k : Nat) (l : List Nat) (h : (removeNat k l).2 = false) : (removeNat k l).1 = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat_pp (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l).1 := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_pm] | grind (splits := 20) [removeNat, NoDupNat, removeNat_pm, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w122
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem nds (l m : List Nat) (p : l.Sublist m) (h : NoDupNat m) : NoDupNat l := by rw [ndi] at *; exact h.sublist p
theorem nda (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  rw [ndi] at *; rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb e => hx (by simp at hb; rw [← hb, ← e]; exact ha)⟩

theorem rr (x : Nat) (l : List Nat) (h : (removeNat x l).2 = true) : l.length = (removeNat x l).1.length + 1 ∧ (removeNat x l).1.Sublist l := by
  induction l with
  | nil => simp [removeNat] at h
  | cons a t ih => simp only [removeNat] at *; split at h
                   · rename_i c; rw [if_pos c]; exact ⟨rfl, List.sublist_cons_self _ _⟩
                   · rename_i c; rw [if_neg c]; have q := ih h; exact ⟨by simp [q.1], q.2.cons_cons a⟩
theorem fd (s : WqState) (h1 : NoDupNat s.pending) (h2 : NoDupNat s.active) (h3 : s.active.length ≤ s.maxActive) (h4 : s.pending.length + s.dispatchedTotal + s.canceledTotal = s.queuedTotal) (h5 : s.active.length + s.completedTotal = s.dispatchedTotal) : ValidWq (finishDrainIfEmpty s) := by
  unfold finishDrainIfEmpty; split
  · exact ⟨h1, h2, h3, h4, h5, by dsimp only; omega, fun q => by cases q⟩
  · rename_i c; refine ⟨h1, h2, h3, h4, h5, by omega, fun q => ?_⟩; simp [q] at c; by_cases d : s.pending = []
    · exact Or.inr (c d)
    · exact Or.inl d
theorem v1 (s : WqState) (k : Nat) (h : ValidWq s) (e : (removeNat k s.active).2 = true) : ValidWq (finishDrainIfEmpty { s with active := (removeNat k s.active).1, completedTotal := s.completedTotal + 1 }) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have q := rr _ _ e; exact fd _ b1 (nds _ _ q.2 b2) (by dsimp only; omega) b4 (by dsimp only; omega)
theorem v2 (s : WqState) (k : Nat) (h : ValidWq s) (e : (removeNat k s.pending).2 = true) : ValidWq (finishDrainIfEmpty { s with pending := (removeNat k s.pending).1, canceledTotal := s.canceledTotal + 1 }) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have q := rr _ _ e; exact fd _ (nds _ _ q.2 b1) b2 b3 (by dsimp only; omega) b5
theorem a1 (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : ¬ l.contains x = true) : NoDupNat (l ++ [x]) := nda _ _ h (by simpa using hx)
--stepalt have q := v1 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v2 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt exact a1 _ _ h.1 (by assumption)
--stepalt exact a1 _ _ h.2.1 (by assumption)

--nohint ndi
--nohint nds
--nohint nda
--nohint rr
--nohint fd
--nohint v1
--nohint v2
--nohint a1

theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  have hv0 := h
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro) <;> first | omega | (have q := v1 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2) | (have q := v2 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2) | (exact a1 _ _ h.1 (by assumption)) | (exact a1 _ _ h.2.1 (by assumption)) | grind [ValidWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp] | grind (splits := 20) [ValidWq, Option.isSome, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]) | ((skip) <;> grind [ValidWq, Option.isSome, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]) | (simp_all [Option.isSome]; grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]) | grind (splits := 25) (ematch := 10) [ValidWq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxActive : Nat) : ValidWq (initWq maxActive) := by
  first | (simp [ValidWq, initWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done) | grind [ValidWq, initWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp] | (simp [ValidWq, initWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; omega)
theorem reach_ok (maxActive : Nat) (ops : List WqOp) : ValidWq (runWq (initWq maxActive) ops) := run_ok ops _ (init_ok maxActive)
grind_pattern reach_ok => runWq (initWq maxActive) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done) | grind [ValidWq, initWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp] | (simp [ValidWq, initWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; omega))
  · (simp_all [NoDupNat, removeNat, initWq, finishDrainIfEmpty, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · (simp_all [NoDupNat, removeNat, initWq, finishDrainIfEmpty, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · grind [ValidWq, stepWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidWq, stepWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidWq, stepWq, NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · (simp_all [NoDupNat, removeNat, initWq, finishDrainIfEmpty, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · (simp_all [NoDupNat, removeNat, initWq, finishDrainIfEmpty, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · (simp_all [NoDupNat, removeNat, initWq, finishDrainIfEmpty, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · (simp_all [NoDupNat, removeNat, initWq, finishDrainIfEmpty, stepWq, runWq, ValidWq, wqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, finishDrainIfEmpty, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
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
