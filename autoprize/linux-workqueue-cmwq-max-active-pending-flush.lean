/-
  AutoPrize (autoprize.org), problem linux-workqueue-cmwq-max-active-pending-flush
  Accepted 2026-12-31, proof id 60265, first solver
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
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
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
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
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
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem rn (x : Nat) (l : List Nat) (h : l.contains x = true) : l.Perm (x :: removeNat x l) := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [removeNat]; split
    · rename_i c; have : a = x := by simpa using c
      rw [this]
    · rename_i c; have q : t.contains x = true := by
        simp only [List.contains_cons, Bool.or_eq_true] at h; rcases h with g | g
        · exact absurd (by simpa using (by simpa using g : x = a).symm) c
        · exact g
      exact ((ih q).cons a).trans (List.Perm.swap _ _ _)
theorem pd (m : Nat) (p r d : List Nat) : ((promoteDelayed m p r d).1 ++ r ++ (promoteDelayed m p r d).2.1).Perm (p ++ r ++ d) ∧ (p.length + r.length ≤ m → (promoteDelayed m p r d).1.length + r.length ≤ m) ∧ (d.length = 0 ∨ m ≤ p.length + r.length + 1 → p.length + r.length ≤ m → (promoteDelayed m p r d).2.1 ≠ [] → (promoteDelayed m p r d).1.length + r.length = m) := by
  unfold promoteDelayed; cases d with
  | nil => exact ⟨List.Perm.refl _, fun h => h, fun _ _ h => absurd rfl h⟩
  | cons w t =>
    dsimp only; split
    · rename_i c; simp at c; refine ⟨?_, fun _ => ?_, fun a b _ => ?_⟩
      · dsimp only; rw [List.append_assoc, List.append_assoc, List.append_assoc]; refine List.Perm.append_left p ?_
        rw [List.singleton_append]; exact List.perm_middle.symm
      · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at a; omega
    · rename_i c; simp at c; exact ⟨List.Perm.refl _, fun h => h, fun _ b _ => by dsimp only; omega⟩
theorem fw (s : WqState) (h : ValidWq s) (x : Nat) (c : s.running.contains x = true) : (s.pending ++ removeNat x s.running ++ s.delayed).Nodup ∧ s.running.length = (removeNat x s.running).length + 1 ∧ (s.delayed.length = 0 ∨ s.maxActive ≤ s.pending.length + (removeNat x s.running).length + 1) ∧ s.pending.length + (removeNat x s.running).length ≤ s.maxActive := by
  have p := rn x _ c; have q := p.length_eq; rw [List.length_cons] at q; have a := h.1; rw [nn] at a; unfold allWork at a; have b := h.2.1; have d := h.2.2.1; unfold nrActive at b d
  refine ⟨?_, q, ?_, by omega⟩
  · have r := ((p.append_left s.pending).append_right s.delayed).nodup_iff.1 a
    refine r.sublist (((List.Sublist.refl _).append (List.sublist_cons_self _ _)).append (List.Sublist.refl _))
  · cases e : s.delayed with
    | nil => exact Or.inl rfl
    | cons w t => have := d (by rw [e]; simp); right; omega
theorem cw (s : WqState) (h : ValidWq s) (x : Nat) (c : s.pending.contains x = true) : (removeNat x s.pending ++ s.running ++ s.delayed).Nodup ∧ s.pending.length = (removeNat x s.pending).length + 1 ∧ (s.delayed.length = 0 ∨ s.maxActive ≤ (removeNat x s.pending).length + s.running.length + 1) ∧ (removeNat x s.pending).length + s.running.length ≤ s.maxActive := by
  have p := rn x _ c; have q := p.length_eq; rw [List.length_cons] at q; have a := h.1; rw [nn] at a; unfold allWork at a; have b := h.2.1; have d := h.2.2.1; unfold nrActive at b d
  refine ⟨?_, q, ?_, by omega⟩
  · have r := ((p.append_right s.running).append_right s.delayed).nodup_iff.1 a
    refine r.sublist (((List.sublist_cons_self _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _))
  · cases e : s.delayed with
    | nil => exact Or.inl rfl
    | cons w t => have := d (by rw [e]; simp); right; omega
--nohint nn
--nohint rn
--nohint pd
--nohint fw
--nohint cw

set_option maxHeartbeats 0 in
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  have hv0 := h
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro)))
  · grind [NoDupNat, allWork, nrActive, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [allWork, nrActive]
  · grind [allWork, nrActive]
  · grind [allWork, nrActive]
  · grind [NoDupNat, allWork, nrActive, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [allWork, nrActive]
  · grind [allWork, nrActive]
  · grind [allWork, nrActive]
  · grind [NoDupNat, allWork, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [nrActive]
  · grind [nrActive]
  · grind [allWork]
  · rename_i x c; have f := fw s h x (by simpa using c); rw [nn]; exact (pd _ _ _ _).1.nodup_iff.2 f.1
  · rename_i x c; have f := fw s h x (by simpa using c); exact (pd _ _ _ _).2.1 f.2.2.2
  · rename_i x c; have f := fw s h x (by simpa using c); exact (pd _ _ _ _).2.2 f.2.2.1 f.2.2.2
  · rename_i x c; have f := fw s h x (by simpa using c); have p := (pd s.maxActive s.pending (removeNat x s.running) s.delayed).1.length_eq; have q := h.2.2.2
    have r : ((promoteDelayed s.maxActive s.pending (removeNat x s.running) s.delayed).1 ++ removeNat x s.running ++ (promoteDelayed s.maxActive s.pending (removeNat x s.running) s.delayed).2.1).length + (s.completedTotal + 1) + s.cancelledTotal = s.queuedTotal := by
      rw [p]; simp only [allWork, List.length_append] at q ⊢; have g := f.2.1; omega
    exact r
  · rename_i x c; have f := cw s h x c; rw [nn]; exact (pd _ _ _ _).1.nodup_iff.2 f.1
  · rename_i x c; have f := cw s h x c; exact (pd _ _ _ _).2.1 f.2.2.2
  · rename_i x c; have f := cw s h x c; exact (pd _ _ _ _).2.2 f.2.2.1 f.2.2.2
  · rename_i x c; have f := cw s h x c; have p := (pd s.maxActive (removeNat x s.pending) s.running s.delayed).1.length_eq; have q := h.2.2.2
    have r : ((promoteDelayed s.maxActive (removeNat x s.pending) s.running s.delayed).1 ++ s.running ++ (promoteDelayed s.maxActive (removeNat x s.pending) s.running s.delayed).2.1).length + s.completedTotal + (s.cancelledTotal + 1) = s.queuedTotal := by
      rw [p]; simp only [allWork, List.length_append] at q ⊢; have g := f.2.1; omega
    exact r
  · grind [NoDupNat, removeNat, allWork, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [removeNat, nrActive, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, nrActive, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
  · grind [removeNat, allWork, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne]
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxActive : Nat) : ValidWq (initWq maxActive) := by
  first | (simp [ValidWq, initWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidWq, initWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidWq, initWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok (maxActive : Nat) (ops : List WqOp) : ValidWq (runWq (initWq maxActive) ops) := run_ok ops _ (init_ok maxActive)
grind_pattern reach_ok => runWq (initWq maxActive) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidWq, initWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidWq, initWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · (simp_all [NoDupNat, removeNat, allWork, nrActive, initWq, promoteDelayed, stepWq, runWq, ValidWq, wqWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, removeNat, allWork, nrActive, initWq, promoteDelayed, stepWq, runWq, ValidWq, wqWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · grind [ValidWq, stepWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidWq, stepWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidWq, stepWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidWq, stepWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidWq, stepWq, NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, allWork, nrActive, promoteDelayed, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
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
