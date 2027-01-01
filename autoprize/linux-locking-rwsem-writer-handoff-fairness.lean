/-
  AutoPrize (autoprize.org), problem linux-locking-rwsem-writer-handoff-fairness
  Accepted 2026-12-31, proof id 60036, first solver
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
theorem waitersHasWriter_gx  (l : List RwWaiter) : waitersHasWriter  l = true ↔ ∃ x ∈ l, ((x.kind == .writer)) := by
  induction l <;> first | grind [waitersHasWriter] | grind (splits := 20) [waitersHasWriter, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem waitersHasWriter_app_or  (l m : List RwWaiter) : waitersHasWriter  (l ++ m) = (waitersHasWriter  l || waitersHasWriter  m) := by
  induction l <;> first | grind [waitersHasWriter] | grind (splits := 20) [waitersHasWriter, Option.isSome]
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

theorem rn (x : Nat) (l : List Nat) : (removeNat x l).2 = true → l.Perm (x :: (removeNat x l).1) := by
  induction l with
  | nil => simp [removeNat]
  | cons a t ih => simp only [removeNat]; split
                   · rename_i c; simp at c; intro _; rw [c]
                   · intro h; exact ((ih h).cons a).trans (List.Perm.swap _ _ _)
theorem tl (q : List RwWaiter) : (takeLeadingReaders q).1 ++ (takeLeadingReaders q).2.map (fun x => x.tid) = q.map (fun x => x.tid) := by
  induction q with
  | nil => rfl
  | cons a t ih => simp only [takeLeadingReaders]; split
                   · simp only [List.cons_append, List.map_cons, ih]
                   · rfl
theorem tn (q : List RwWaiter) : (takeLeadingReaders q).1.length + (takeLeadingReaders q).2.length = q.length := by
  have := congrArg List.length (tl q); simpa using this
theorem wa (q : List RwWaiter) (a : RwWaiter) : waitersHasWriter (q ++ [a]) = (waitersHasWriter q || a.kind == .writer) := by
  induction q with
  | nil => simp [waitersHasWriter]
  | cons b t ih => simp [waitersHasWriter, ih, Bool.or_assoc]
theorem wk (s : RwsemState) (w : s.writer = none) (r : s.readers = []) (n : NoDupNat (s.waiters.map (fun x => x.tid))) (c : s.waiters.length + s.releaseTotal = s.acquireReqTotal) : ValidRwsem (wakeNext s) := by
  obtain ⟨a, b, q, x1, x2, x3, x4, x5, x6⟩ := s; dsimp only at w r n c; subst w; subst r; cases q with
  | nil => exact ⟨trivial, fun _ => rfl, fun _ _ => rfl, rfl, by simp [wakeNext, activeCount] at c ⊢; omega⟩
  | cons x t => cases y : x.kind with
                | writer => simp only [wakeNext, y]; exact ⟨n, fun _ => rfl, fun h => (by cases h), rfl, by simp [activeCount] at c ⊢; omega⟩
                | reader => have e := tl (x :: t); have f := tn (x :: t); have z : (takeLeadingReaders (x :: t)).1 ≠ [] := by simp [takeLeadingReaders, y]
                            simp only [wakeNext, y]; refine ⟨?_, fun h => (by cases h), fun _ h => absurd h z, rfl, by simp [activeCount]; omega⟩
                            show NoDupNat ((takeLeadingReaders (x :: t)).1 ++ [] ++ (takeLeadingReaders (x :: t)).2.map (fun x => x.tid)); rw [List.append_nil, e]; exact n
theorem step_ok (s : RwsemState) (op : RwsemOp) (h : ValidRwsem s) : ValidRwsem (stepRwsem s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5⟩ := h; unfold activeCount at b5
  cases op with
  | downRead t => simp only [stepRwsem]; split
                  · exact hh
                  · rename_i c; simp only [List.contains_iff_mem] at c; have k := n3 t _ _ _ c b1; split
                    · rename_i d; refine ⟨by simp only [allTids, List.map_append]; exact k.2, b2, fun g1 g2 => ?_, by dsimp only; rw [wa, b4]; simp, by simp only [activeCount, List.length_append, List.length_singleton]; omega⟩
                      have z := b3 g1 g2; have g1' : s.writer = none := g1; rw [b4, z, g1'] at d; simp [waitersHasWriter] at d
                    · rename_i d; simp at d; exact ⟨k.1, fun g => by simp [d.1.1] at g, fun _ g => by simp at g, b4, by simp only [activeCount, List.length_append, List.length_singleton]; omega⟩
  | downWrite t => simp only [stepRwsem]; split
                   · exact hh
                   · rename_i c; simp only [List.contains_iff_mem] at c; have k := n3 t _ _ _ c b1; split
                     · rename_i d; simp at d; obtain ⟨⟨d1, d2⟩, d4⟩ := d; refine ⟨by simp [allTids, d2, d4, NoDupNat], fun _ => d2, fun g => by simp at g, b4, ?_⟩
                       rw [d1] at b5; simp [activeCount] at b5 ⊢; omega
                     · rename_i d; simp at d; exact ⟨by simp only [allTids, List.map_append]; exact k.2, b2, fun g1 g2 => absurd (b3 g1 g2) (d g1 g2), by dsimp only; rw [wa]; simp, by simp only [activeCount, List.length_append, List.length_singleton]; omega⟩
  | upRead t => simp only [stepRwsem]; split
                · exact hh
                · rename_i c; have c' : (removeNat t s.readers).2 = true := by simpa using c
                  have p := rn _ _ c'; have l := p.length_eq; have k := n4 _ _ _ _ _ p b1; simp only [List.length_cons] at l
                  have w : s.writer = none := by
                    cases g : s.writer with
                    | none => rfl
                    | some x => rw [b2 (by rw [g]; rfl)] at l; simp at l
                  split
                  · rename_i d; have d' : (removeNat t s.readers).1 = [] := by simpa using d
                    rw [d'] at l k; rw [w] at k b5; exact wk _ w rfl k (by simp at l b5 ⊢; omega)
                  · rename_i d; exact ⟨k, fun g => by simp [w] at g, fun _ g => absurd (by rw [show (removeNat t s.readers).1 = [] from g]; rfl) d, b4, by simp only [activeCount]; omega⟩
  | upWrite t => simp only [stepRwsem]; split
                 · rename_i c; simp at c; have r := b2 (by rw [c]; rfl); unfold allTids at b1; rw [c, r] at b1; rw [c, r] at b5
                   exact wk _ rfl r b1.2 (by simp at b5 ⊢; omega)
                 · exact hh
  | downgradeWrite t => simp only [stepRwsem]; split
                        · rename_i c; simp at c; have r := b2 (by rw [c]; rfl); unfold allTids at b1; rw [c, r] at b1; rw [c, r] at b5
                          have e := tl s.waiters; have f := tn s.waiters; refine ⟨?_, fun h => (by cases h), fun _ g => by simp at g, rfl, by simp [activeCount] at b5 ⊢; omega⟩
                          show NoDupNat (t :: (takeLeadingReaders s.waiters).1 ++ [] ++ (takeLeadingReaders s.waiters).2.map (fun x => x.tid)); rw [List.append_nil, List.cons_append, e]; exact b1
                        · exact hh

--nohint ndi
--nohint n3
--nohint n4
--nohint rn
--nohint tl
--nohint tn
--nohint wa
--nohint wk
--nohint step_ok
theorem hw (q : List RwWaiter) (a : RwWaiter) (t : List RwWaiter) : (takeLeadingReaders q).2 = a :: t → a.kind = .writer := by
  induction q with
  | nil => simp [takeLeadingReaders]
  | cons b r ih => simp only [takeLeadingReaders]; split
                   · exact ih
                   · rename_i c; intro h; cases h; exact c
--nohint hw


theorem run_ok (ops : List RwsemOp) : ∀ s, ValidRwsem s → ValidRwsem (runRwsem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRwsem (initRwsem ) := by
  first | (simp [ValidRwsem, initRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done) | grind [ValidRwsem, initRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp] | (simp [ValidRwsem, initRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; omega)
theorem reach_ok  (ops : List RwsemOp) : ValidRwsem (runRwsem (initRwsem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRwsem (initRwsem ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRwsem, initRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done) | grind [ValidRwsem, initRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp] | (simp [ValidRwsem, initRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; omega))
  · grind [ValidRwsem, stepRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidRwsem, stepRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidRwsem, stepRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidRwsem, stepRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidRwsem, stepRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidRwsem, stepRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · grind [ValidRwsem, stepRwsem, NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]
  · (simp_all [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, initRwsem, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · (simp_all [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, initRwsem, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]; done)
  · rename_i s w h1 a t h2
    simp only [stepRwsem, h1, beq_self_eq_true, if_true] at h2; exact hw _ _ _ h2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, waitersHasWriter, takeLeadingReaders, removeNat, allTids, activeCount, wakeNext, NoDupNat_append, NoDupNat_app, NoDupNat_cat, waitersHasWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, waitersHasWriter_app_or, removeNat_pm, removeNat_pl, removeNat_pf, NoDupNat_removeNat_pp]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
