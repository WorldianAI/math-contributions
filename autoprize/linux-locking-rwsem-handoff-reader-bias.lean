/-
  AutoPrize (autoprize.org), problem linux-locking-rwsem-handoff-reader-bias
  Accepted 2026-12-31, proof id 59812, first solver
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
--w114
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem ndp (x : Nat) (l m : List Nat) (p : m.Perm (x :: l)) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat m := by
  rw [ndi, p.nodup_iff, List.nodup_cons, ← ndi]; exact ⟨hx, h⟩
--nohint ndi
--nohint ndp

theorem nds (l m : List Nat) (p : l.Sublist m) (h : NoDupNat m) : NoDupNat l := by rw [ndi] at *; exact h.sublist p
theorem mm (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a t ih => simp only [memNat]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem rr (x : Nat) (l r : List Nat) (h : removeNat x l = some r) : l.length = r.length + 1 ∧ r.Sublist l := by
  induction l generalizing r with
  | nil => simp [removeNat] at h
  | cons a t ih => simp only [removeNat] at h; split at h
                   · cases h; exact ⟨rfl, List.sublist_cons_self _ _⟩
                   · split at h
                     · cases h
                     · rename_i u e; cases h; have q := ih _ e; exact ⟨by simp [q.1], q.2.cons_cons a⟩
theorem tl (l : List RwWaiter) : (takeLeadingReaders l).1 ++ (takeLeadingReaders l).2.map (fun w => w.tid) = l.map (fun w => w.tid) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [takeLeadingReaders]; split
                   · rfl
                   · simp [ih]
theorem wh (s : RwsemState) : allRwIds (wakeHead s) = s.waiters.map (fun w => w.tid) := by
  unfold wakeHead; split
  · rename_i e; simp [allRwIds, e]
  · rename_i a t e; split
    · simp [allRwIds, e]
    · have q := tl (a :: t); simp only [allRwIds, e, List.nil_append]; exact q
theorem wv (s : RwsemState) (h : NoDupNat (s.waiters.map (fun w => w.tid))) (h1 : s.readRelTotal = s.readAcqTotal) (h2 : s.writeRelTotal = s.writeAcqTotal) : ValidRwsem (wakeHead s) := by
  refine ⟨?_, by rw [wh]; exact h, ?_, ?_, ?_⟩
  all_goals (unfold wakeHead; split <;> (try split) <;> simp <;> first | omega | (have e := h1; have e2 := h2; simp_all; done) | (exact Eq.refl 0))
theorem nw (s : RwsemState) (h : NoDupNat (allRwIds s)) : NoDupNat (s.waiters.map (fun w => w.tid)) := nds _ _ (List.sublist_append_right _ _) h
theorem d1 (s t : RwsemState) (x : Nat) (h1 : t.owner = s.owner) (h2 : t.readers = s.readers ++ [x]) (h3 : t.waiters = s.waiters) (h : NoDupNat (allRwIds s)) (hm : ¬ memNat x (allRwIds s) = true) : NoDupNat (allRwIds t) := by
  refine ndp x (allRwIds s) _ ?_ h (fun q => hm ((mm _ _).2 q))
  simp only [allRwIds, h1, h2, h3, ← List.append_assoc]; rw [List.append_assoc _ [x], List.singleton_append]; exact List.perm_middle
theorem d2 (s t : RwsemState) (x : RwWaiter) (h1 : t.owner = s.owner) (h2 : t.readers = s.readers) (h3 : t.waiters = s.waiters ++ [x]) (h : NoDupNat (allRwIds s)) (hm : ¬ memNat x.tid (allRwIds s) = true) : NoDupNat (allRwIds t) := by
  refine ndp x.tid (allRwIds s) _ ?_ h (fun q => hm ((mm _ _).2 q))
  simp only [allRwIds, h1, h2, h3, List.map_append, ← List.append_assoc]; exact List.perm_append_singleton _ _
theorem d3 (s t : RwsemState) (x : Nat) (h1 : t.owner = some x) (h2 : t.readers = s.readers) (h3 : t.waiters = s.waiters) (h4 : s.owner = none) (h : NoDupNat (allRwIds s)) (hm : ¬ memNat x (allRwIds s) = true) : NoDupNat (allRwIds t) := by
  refine ndp x (allRwIds s) _ ?_ h (fun q => hm ((mm _ _).2 q))
  simp only [allRwIds, h1, h2, h3, h4]; exact List.Perm.refl _
theorem d4 (s t : RwsemState) (h1 : t.owner = s.owner) (h2 : t.readers.Sublist s.readers) (h3 : t.waiters = s.waiters) (h : NoDupNat (allRwIds s)) : NoDupNat (allRwIds t) := by
  refine nds _ _ ?_ h; simp only [allRwIds, h1, h3]; exact ((List.Sublist.refl _).append h2).append (List.Sublist.refl _)
theorem wr1 (s : RwsemState) (x : Nat) (h : ValidRwsem s) (e : removeNat x s.readers = some []) : ValidRwsem (wakeHead { s with readers := [], readRelTotal := s.readRelTotal + 1 }) := by
  have q := (rr _ _ _ e).1; have o : s.owner = none := by cases c : s.owner with
    | none => rfl
    | some z => have := h.1 z c; rw [this] at q; simp at q
  have a := h.2.2.2.1; have b := h.2.2.2.2; rw [o] at b; simp at b q
  exact wv _ (nw s h.2.1) (by show s.readRelTotal + 1 = s.readAcqTotal; omega) b
theorem ww1 (s : RwsemState) (x : Nat) (h : ValidRwsem s) (e : (s.owner == some x) = true) : ValidRwsem (wakeHead { s with owner := none, writeRelTotal := s.writeRelTotal + 1 }) := by
  simp at e; have r := h.1 x e; have a := h.2.2.2.1; have b := h.2.2.2.2; rw [e] at b; rw [r] at a; simp at a b
  exact wv _ (nw s h.2.1) a (by show s.writeRelTotal + 1 = s.writeAcqTotal; omega)
--nohint nds
--nohint mm
--nohint tl
--nohint wh
--nohint wv
--nohint d1
--nohint d2
--nohint d3
--nohint d4
--nohint wr1
--nohint ww1
--stepalt exact d1 s _ _ rfl rfl rfl h.2.1 (by assumption)
--stepalt exact d2 s _ _ rfl rfl rfl h.2.1 (by assumption)
--stepalt exact d3 s _ _ rfl rfl rfl (by simp_all) h.2.1 (by assumption)
--stepalt exact d4 s _ rfl (rr _ _ _ (by assumption)).2 rfl h.2.1
--stepalt have q := wr1 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2
--stepalt have q := ww1 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2
--stepalt (have zz := (rr _ _ _ (by assumption)).1; have := h.2.2.2.1; omega)
theorem tr (r m : List RwWaiter) (h : ∀ x, x ∈ r → x.isWriter = false) (h1 : ∀ (a : RwWaiter) (t : List RwWaiter), m = a :: t → a.isWriter = true) : takeLeadingReaders (r ++ m) = (r.map (fun x => x.tid), m) := by
  induction r with
  | nil => cases m with
    | nil => rfl
    | cons a t => simp [takeLeadingReaders, h1 a t rfl]
  | cons a t ih => simp only [List.cons_append, takeLeadingReaders, h a (by simp), Bool.false_eq_true, if_false]; rw [ih (fun x hx => h x (by simp [hx]))]; rfl
theorem uw (s : RwsemState) (w : Nat) (r m : List RwWaiter) (h0 : s.owner = some w) (h : ∀ x, x ∈ r → x.isWriter = false) (hr : r ≠ []) (h1 : ∀ (a : RwWaiter) (t : List RwWaiter), m = a :: t → a.isWriter = true) (h2 : s.waiters = r ++ m) : (stepRwsem s (.upWrite w)).owner = none ∧ (stepRwsem s (.upWrite w)).readers = r.map (fun x => x.tid) ∧ (stepRwsem s (.upWrite w)).waiters = m ∧ (stepRwsem s (.upWrite w)).readAcqTotal = s.readAcqTotal + r.length := by
  have e := tr r m h h1; cases r with
  | nil => exact absurd rfl hr
  | cons a t => have z := h a (by simp); simp only [List.cons_append] at e h2; simp only [stepRwsem, h0, beq_self_eq_true, if_true, wakeHead, h2, z, Bool.false_eq_true, if_false, e]; simp
--nohint tr
--nohint uw
--genstep
theorem step_ok (s : RwsemState) (op : RwsemOp) (h : ValidRwsem s) : ValidRwsem (stepRwsem s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact hv0 | (exact wr1 s _ hv0 (by assumption)) | (exact ww1 s _ hv0 (by assumption)) | (simp only [ValidRwsem] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (exact d1 s _ _ rfl rfl rfl h.2.1 (by assumption)) | (exact d2 s _ _ rfl rfl rfl h.2.1 (by assumption)) | (exact d3 s _ _ rfl rfl rfl (by simp_all) h.2.1 (by assumption)) | (exact d4 s _ rfl (rr _ _ _ (by assumption)).2 rfl h.2.1) | ((have zz := (rr _ _ _ (by assumption)).1; have := h.2.2.2.1; omega)) | (simp_all; done) | (simp_all; omega) | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, rr, nw] | simp_all [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead] | skip)
--endgenstep


theorem run_ok (ops : List RwsemOp) : ∀ s, ValidRwsem s → ValidRwsem (runRwsem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRwsem (initRwsem ) := by
  first | (simp [ValidRwsem, initRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; done) | grind [ValidRwsem, initRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw] | (simp [ValidRwsem, initRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; omega)
theorem reach_ok  (ops : List RwsemOp) : ValidRwsem (runRwsem (initRwsem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRwsem (initRwsem ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRwsem, initRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; done) | grind [ValidRwsem, initRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw] | (simp [ValidRwsem, initRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; omega))
  · grind [ValidRwsem, stepRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]
  · grind [ValidRwsem, stepRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]
  · grind [ValidRwsem, stepRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]
  · grind [ValidRwsem, stepRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]
  · (simp_all [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, initRwsem, wakeHead, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; done)
  · (simp_all [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, initRwsem, wakeHead, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; done)
  · (simp_all [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, initRwsem, wakeHead, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; done)
  · (simp_all [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, initRwsem, wakeHead, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; done)
  · (simp_all [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, initRwsem, wakeHead, stepRwsem, runRwsem, ValidRwsem, rwsemWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]; done)
  · rename_i s w r m h h0 h1 h2 h3 h4
    exact (uw s w r m h0 h1 h2 h3 h4).1
  · rename_i s w r m h h0 h1 h2 h3 h4
    exact (uw s w r m h0 h1 h2 h3 h4).2.1
  · rename_i s w r m h h0 h1 h2 h3 h4
    exact (uw s w r m h0 h1 h2 h3 h4).2.2.1
  · grind [ValidRwsem, stepRwsem, NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]
  · rename_i s w r m h h0 h1 h2 h3 h4
    exact (uw s w r m h0 h1 h2 h3 h4).2.2.2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRwsem]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, takeLeadingReaders, allRwIds, wakeHead, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, rr, nw]))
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
