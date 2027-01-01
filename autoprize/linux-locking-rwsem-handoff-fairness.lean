/-
  AutoPrize (autoprize.org), problem linux-locking-rwsem-handoff-fairness
  Accepted 2026-12-31, proof id 59855, first solver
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

theorem mn (x : Nat) (l : List Nat) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a t ih => simp only [memNat]; split <;> simp_all
theorem rn (x : Nat) (l : List Nat) : ∀ r, removeNat x l = some r → l.Perm (x :: r) := by
  induction l with
  | nil => simp [removeNat]
  | cons a t ih => intro r e; simp only [removeNat] at e; split at e
                   · rename_i c; simp at c; cases e; rw [c]
                   · cases g : removeNat x t with
                     | none => rw [g] at e; cases e
                     | some z => rw [g] at e; cases e; exact ((ih z g).cons a).trans (List.Perm.swap _ _ _)
theorem tl (q : List RwWaiter) : (takeLeadingReaders q).1 ++ (takeLeadingReaders q).2.map waiterTid = q.map waiterTid := by
  induction q with
  | nil => rfl
  | cons a t ih => cases a with
                   | reader w => simp only [takeLeadingReaders, List.cons_append, List.map_cons, ih]; rfl
                   | writer w => rfl
theorem tn (q : List RwWaiter) : (takeLeadingReaders q).1.length + (takeLeadingReaders q).2.length = q.length := by
  have := congrArg List.length (tl q); simpa using this
theorem wk (s : RwsemState) (w : s.writerOwner = none) (r : s.activeReaders = []) (n : NoDupNat (s.waitQueue.map waiterTid)) (c : s.waitQueue.length + s.upTotal = s.downTotal) : ValidRwsem (wakeNext s) := by
  obtain ⟨a, b, q, hd, d, u, g, rj⟩ := s; dsimp only at w r n c; subst w; subst r; cases q with
  | nil => exact ⟨trivial, fun _ => rfl, fun h => (by cases h), by simp [wakeNext] at c ⊢; omega⟩
  | cons x t => cases x with
                | writer w => exact ⟨n, fun _ => rfl, fun h => (by cases h), by simp [wakeNext] at c ⊢; omega⟩
                | reader w => have e := tl (.reader w :: t); have f := tn (.reader w :: t); refine ⟨?_, fun h => (by cases h), fun h => (by cases h), ?_⟩
                              · show NoDupNat ((takeLeadingReaders (.reader w :: t)).1 ++ [] ++ (takeLeadingReaders (.reader w :: t)).2.map waiterTid); rw [List.append_nil, e]; exact n
                              · show (takeLeadingReaders (.reader w :: t)).1.length + 0 + (takeLeadingReaders (.reader w :: t)).2.length + u = d; omega
theorem step_ok (s : RwsemState) (op : RwsemOp) (h : ValidRwsem s) : ValidRwsem (stepRwsem s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4⟩ := h
  cases op with
  | downRead t => simp only [stepRwsem]; split
                  · exact hh
                  · rename_i c; rw [mn] at c; have k := n3 t _ _ _ c b1; split
                    · rename_i d; simp at d; exact ⟨k.1, fun g => by simp [d.1.1] at g, b3, by simp only [List.length_append, List.length_singleton]; omega⟩
                    · exact ⟨by simp only [allTids, List.map_append]; exact k.2, b2, fun _ => by simp, by simp only [List.length_append, List.length_singleton]; omega⟩
  | downWrite t => simp only [stepRwsem]; split
                   · exact hh
                   · rename_i c; rw [mn] at c; have k := n3 t _ _ _ c b1; split
                     · rename_i d; simp at d; obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := d; refine ⟨by simp [allTids, d2, d4, NoDupNat], fun _ => d2, b3, ?_⟩
                       simp only [d1, d2, d4] at b4 ⊢; simp at b4 ⊢; omega
                     · exact ⟨by simp only [allTids, List.map_append]; exact k.2, b2, fun _ => by simp, by simp only [List.length_append, List.length_singleton]; omega⟩
  | setHandoff => simp only [stepRwsem]; split
                  · exact hh
                  · rename_i c; simp at c; exact ⟨b1, b2, fun _ => c, b4⟩
  | upRead t => simp only [stepRwsem]; split
                · exact hh
                · rename_i r e; have p := rn _ _ _ e; have l := p.length_eq; have k := n4 _ _ _ _ _ p b1; simp only [List.length_cons] at l
                  have w : s.writerOwner = none := by
                    cases g : s.writerOwner with
                    | none => rfl
                    | some x => rw [b2 (by rw [g]; rfl)] at l; simp at l
                  split
                  · rename_i c; have c' : r = [] := by simpa using c
                    subst c'; rw [w] at k b4; exact wk _ w rfl k (by simp at b4 l ⊢; omega)
                  · exact ⟨k, fun g => by simp [w] at g, b3, by dsimp only; omega⟩
  | upWrite t => simp only [stepRwsem]; split
                 · rename_i c; simp at c; have r := b2 (by rw [c]; rfl); unfold allTids at b1; rw [c, r] at b1; rw [c, r] at b4
                   exact wk _ rfl r b1.2 (by simp at b4 ⊢; omega)
                 · exact hh
  | downgradeWrite t => simp only [stepRwsem]; split
                        · rename_i c; simp at c; have r := b2 (by rw [c]; rfl); unfold allTids at b1; rw [c, r] at b1; rw [c, r] at b4
                          have e := tl s.waitQueue; have f := tn s.waitQueue; refine ⟨?_, fun h => (by cases h), fun g z => ?_, ?_⟩
                          · show NoDupNat (t :: (takeLeadingReaders s.waitQueue).1 ++ [] ++ (takeLeadingReaders s.waitQueue).2.map waiterTid); rw [List.append_nil, List.cons_append, e]; exact b1
                          · dsimp only at g z; rw [z] at g; cases g
                          · simp at b4 ⊢; omega
                        · exact hh

--nohint ndi
--nohint n3
--nohint n4
--nohint mn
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
  first | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done) | grind [ValidRwsem, initRwsem, waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or] | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; omega)
theorem reach_ok  (ops : List RwsemOp) : ValidRwsem (runRwsem (initRwsem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRwsem (initRwsem ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done) | grind [ValidRwsem, initRwsem, waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or] | (simp [ValidRwsem, initRwsem, waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; omega))
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (simp_all [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, initRwsem, wakeNext, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [waiterTid, NoDupNat, memNat, removeNat, headIsWriter, takeLeadingReaders, allTids, wakeNext, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
