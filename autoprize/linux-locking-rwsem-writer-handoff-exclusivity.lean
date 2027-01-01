/-
  AutoPrize (autoprize.org), problem linux-locking-rwsem-writer-handoff-exclusivity
  Accepted 2026-12-31, proof id 59856, first solver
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
--w147
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem n3 (x : Nat) (a b c : List Nat) (h : x ∉ a ++ b ++ c) (n : NoDupNat (a ++ b ++ c)) : NoDupNat ((a ++ [x]) ++ b ++ c) ∧ NoDupNat (a ++ b ++ (c ++ [x])) := by
  rw [ndi] at n; have k : (x :: (a ++ b ++ c)).Nodup := List.nodup_cons.2 ⟨h, n⟩; rw [ndi, ndi]; constructor
  · refine List.Perm.nodup_iff ?_ |>.2 k; simp only [List.append_assoc, List.singleton_append]; exact List.perm_middle
  · refine List.Perm.nodup_iff ?_ |>.2 k; rw [← List.append_assoc]; exact List.perm_append_singleton _ _
theorem n4 (x : Nat) (a r b c : List Nat) (p : a.Perm (x :: r)) (n : NoDupNat (a ++ b ++ c)) : NoDupNat (r ++ b ++ c) := by
  rw [ndi] at n ⊢; have q := ((p.append_right b).append_right c).nodup_iff.1 n; exact (List.nodup_cons.1 q).2

theorem rn (x : Nat) (l : List Nat) (h : x ∈ l) : l.Perm (x :: removeNat x l) := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [removeNat]; split
                   · rename_i c; simp at c; rw [c]
                   · rename_i c; simp at c; exact ((ih ((List.mem_cons.1 h).resolve_left (Ne.symm c))).cons a).trans (List.Perm.swap _ _ _)
theorem tl (q : List RwWaiter) : (wakeLeadingReaders q).1 ++ (wakeLeadingReaders q).2.map (fun x => x.tid) = q.map (fun x => x.tid) := by
  induction q with
  | nil => rfl
  | cons a t ih => simp only [wakeLeadingReaders]; split
                   · rfl
                   · simp only [List.cons_append, List.map_cons, ih]
theorem tn (q : List RwWaiter) : (wakeLeadingReaders q).1.length + (wakeLeadingReaders q).2.length = q.length := by
  have := congrArg List.length (tl q); simpa using this
theorem wk (s : RwsemState) (w : s.writer = none) (r : s.readers = []) (n : NoDupNat (s.waitQueue.map (fun x => x.tid))) (c1 : s.readRelTotal = s.readAcqTotal + s.downgradeTotal) (c2 : s.writeRelTotal + s.downgradeTotal = s.writeAcqTotal) (c3 : s.waitQueue.length + s.wokenTotal = s.queuedTotal) : ValidRwsem (wakeWaiters s) := by
  obtain ⟨a, b, q, x1, x2, x3, x4, x5, x6, x7, x8⟩ := s; dsimp only at w r n c1 c2 c3; subst w; subst r; cases q with
  | nil => exact ⟨fun _ => rfl, trivial, fun _ => rfl, by simp [wakeWaiters]; omega, by simp [wakeWaiters]; omega, c3⟩
  | cons x t => by_cases y : x.isWriter = true
                · simp only [wakeWaiters, y, if_true]; exact ⟨fun _ => rfl, n, fun h => (by cases h.1), by (try simp); omega, by (try simp); omega, by simp at c3 ⊢; omega⟩
                · have e := tl (x :: t); have f := tn (x :: t); have z : (wakeLeadingReaders (x :: t)).1 ≠ [] := by simp [wakeLeadingReaders, y]
                  simp only [wakeWaiters, if_neg y]; refine ⟨fun h => (by cases h), ?_, fun h => absurd h.2 z, by (try dsimp only); omega, by (try simp); omega, by (try dsimp only); omega⟩
                  show NoDupNat ((wakeLeadingReaders (x :: t)).1 ++ [] ++ (wakeLeadingReaders (x :: t)).2.map (fun x => x.tid)); rw [List.append_nil, e]; exact n
theorem step_ok (s : RwsemState) (op : RwsemOp) (h : ValidRwsem s) : ValidRwsem (stepRwsem s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h
  cases op with
  | downRead t => simp only [stepRwsem]; split
                  · exact hh
                  · rename_i c; simp only [List.contains_iff_mem] at c; have k := n3 t _ _ _ c b2; split
                    · rename_i d; simp at d; exact ⟨fun g => by simp [d.1] at g, k.1, fun g => by simp at g, by simp only [List.length_append, List.length_singleton]; omega, b5, b6⟩
                    · rename_i d; simp at d; exact ⟨b1, by simp only [allRwTids, List.map_append]; exact k.2, fun g => absurd (b3 g) (d g.1), b4, b5, by simp only [List.length_append, List.length_singleton]; omega⟩
  | upRead t => simp only [stepRwsem]; split
                · exact hh
                · rename_i c; simp at c; have p := rn _ _ c; have l := p.length_eq; have k := n4 _ _ _ _ _ p b2; simp only [List.length_cons] at l
                  have w : s.writer = none := by
                    cases g : s.writer with
                    | none => rfl
                    | some x => rw [b1 (by rw [g]; rfl)] at c; simp at c
                  split
                  · rename_i d; have d' : removeNat t s.readers = [] := by simpa using d
                    rw [d'] at l k; rw [w] at k b5; exact wk _ w d' k (by simp at l ⊢; omega) (by simp at b5 ⊢; omega) b6
                  · rename_i d; exact ⟨fun g => by simp [w] at g, k, fun g => absurd (by rw [show removeNat t s.readers = [] from g.2]; rfl) d, by (try dsimp only); omega, b5, b6⟩
  | downWrite t => simp only [stepRwsem]; split
                   · exact hh
                   · rename_i c; simp only [List.contains_iff_mem] at c; have k := n3 t _ _ _ c b2; split
                     · rename_i d; simp at d; obtain ⟨⟨d1, d2⟩, d4⟩ := d; refine ⟨fun _ => d2, by simp [allRwTids, d2, d4, NoDupNat], fun g => by simp at g, b4, ?_, b6⟩
                       rw [d1] at b5; simp at b5 ⊢; omega
                     · rename_i d; simp at d; exact ⟨b1, by simp only [allRwTids, List.map_append]; exact k.2, fun g => absurd (b3 g) (d g.1 g.2), b4, b5, by simp only [List.length_append, List.length_singleton]; omega⟩
  | upWrite t => simp only [stepRwsem]; split
                 · exact hh
                 · rename_i c; simp at c; have r := b1 (by rw [c]; rfl); unfold allRwTids at b2; rw [c, r] at b2; rw [r] at b4; rw [c] at b5
                   exact wk _ rfl r b2.2 (by simp at b4 ⊢; omega) (by simp at b5 ⊢; omega) b6
  | downgradeWrite t => simp only [stepRwsem]; split
                        · exact hh
                        · rename_i c; simp at c; have r := b1 (by rw [c]; rfl); unfold allRwTids at b2; rw [c, r] at b2; rw [r] at b4; rw [c] at b5
                          have e := tl s.waitQueue; have f := tn s.waitQueue; refine ⟨fun h => (by cases h), ?_, fun g => by simp at g, by simp at b4 ⊢; omega, by simp at b5 ⊢; omega, by (try dsimp only); omega⟩
                          show NoDupNat (t :: (wakeLeadingReaders s.waitQueue).1 ++ [] ++ (wakeLeadingReaders s.waitQueue).2.map (fun x => x.tid)); rw [List.append_nil, List.cons_append, e]; exact b2

--nohint ndi
--nohint n3
--nohint n4
--nohint rn
--nohint tl
--nohint tn
--nohint wk
--nohint step_ok


theorem run_ok (ops : List RwsemOp) : ∀ s, ValidRwsem s → ValidRwsem (runRwsem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRwsem (initRwsem ) := by
  first | (simp [ValidRwsem, initRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidRwsem, initRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidRwsem, initRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok  (ops : List RwsemOp) : ValidRwsem (runRwsem (initRwsem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRwsem (initRwsem ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRwsem, initRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidRwsem, initRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidRwsem, initRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · grind [ValidRwsem, stepRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRwsem, stepRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRwsem, stepRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRwsem, stepRwsem, NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · (simp_all [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, initRwsem, wakeWaiters, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, initRwsem, wakeWaiters, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, initRwsem, wakeWaiters, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, initRwsem, wakeWaiters, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeNat, wakeLeadingReaders, allRwTids, wakeWaiters, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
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
