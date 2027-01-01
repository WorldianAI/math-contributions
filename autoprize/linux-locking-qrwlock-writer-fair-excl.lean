/-
  AutoPrize (autoprize.org), problem linux-locking-qrwlock-writer-fair-excl
  Accepted 2026-12-31, proof id 59825, first solver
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
theorem hasQueuedWriter_gx  (l : List RwWaiter) : hasQueuedWriter  l = true ↔ ∃ x ∈ l, ((x.kind == .writer)) := by
  induction l <;> first | grind [hasQueuedWriter] | grind (splits := 20) [hasQueuedWriter, Option.isSome]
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
theorem hasQueuedWriter_app_or  (l m : List RwWaiter) : hasQueuedWriter  (l ++ m) = (hasQueuedWriter  l || hasQueuedWriter  m) := by
  induction l <;> first | grind [hasQueuedWriter] | grind (splits := 20) [hasQueuedWriter, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w137
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem mn (k : Nat) (l : List Nat) (h : ¬ memNat k l = true) : k ∉ l := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [memNat] at h; split at h
                   · simp at h
                   · rename_i c; simp at c; simp [c, ih h]
theorem rn (k : Nat) (l : List Nat) : ∀ r, removeNat k l = some r → r.Sublist l ∧ l.length = r.length + 1 := by
  induction l with
  | nil => intro r h; simp [removeNat] at h
  | cons a t ih => intro r h; simp only [removeNat] at h; split at h
                   · cases h; exact ⟨List.sublist_cons_self _ _, rfl⟩
                   · split at h
                     · cases h
                     · rename_i e; cases h; have q := ih _ e; exact ⟨q.1.cons_cons a, by simp [q.2]⟩
theorem pl (l : List RwWaiter) : (popLeadingReaders l).1 ++ (popLeadingReaders l).2.map (fun w => w.tid) = l.map (fun w => w.tid) ∧ (popLeadingReaders l).1.length + (popLeadingReaders l).2.length = l.length ∧ (∀ a t, (popLeadingReaders l).2 = a :: t → a.kind = .writer) := by
  induction l with
  | nil => simp [popLeadingReaders]
  | cons a t ih => obtain ⟨p, q, r⟩ := ih; simp only [popLeadingReaders]; split
                   · exact ⟨by simp [p], by simp only [List.length_cons]; omega, r⟩
                   · rename_i c; refine ⟨rfl, by simp, fun b u e => ?_⟩; cases e; cases w : a.kind with
                     | reader => simp [w] at c
                     | writer => rfl
theorem dr (s : QrwState) (h0 : s.activeWriter = none) (h1 : (s.activeReaders ++ s.waitQueue.map (fun w => w.tid)).Nodup) (h2 : s.activeReaders = [] ∨ ∀ a t, s.waitQueue = a :: t → a.kind = .writer) (h3 : s.activeReaders.length + s.releaseTotal = s.grantTotal) (h4 : s.waitQueue.length + s.grantTotal = s.reqTotal) : ValidQrw (drainWaiters s) := by
  obtain ⟨ar, aw, wq, a, b, c, d⟩ := s; dsimp only at *; subst h0
  cases wq with
  | nil => exact ⟨(ndi _).2 (by simpa [allTids, drainWaiters] using h1), by simp [drainWaiters], by simp [drainWaiters], by simpa [drainWaiters] using h3, h4⟩
  | cons w r => cases k : w.kind with
    | writer => cases ar with
      | nil => simp only [drainWaiters, k, List.isEmpty_nil, if_true]; exact ⟨(ndi _).2 (by simpa [allTids] using h1), by simp, by simp, by simp at h3 ⊢; omega, by simp at h4 ⊢; omega⟩
      | cons x y => simp only [drainWaiters, k, List.isEmpty_cons, Bool.false_eq_true, if_false]; exact ⟨(ndi _).2 (by simpa [allTids] using h1), by simp, by simp [k], by simpa using h3, h4⟩
    | reader => rcases h2 with h2 | h2
                · subst h2; obtain ⟨p, q, z⟩ := pl (w :: r); have pe : (popLeadingReaders (w :: r)).1 ≠ [] := by simp [popLeadingReaders, k]
                  simp only [drainWaiters, k]; generalize popLeadingReaders (w :: r) = u at p q z pe ⊢; obtain ⟨u1, u2⟩ := u; dsimp only at p q z pe ⊢
                  refine ⟨(ndi _).2 (by simp only [allTids, List.nil_append, List.append_nil]; rw [p]; simpa using h1), by simp, fun _ => ?_, by simp at h3 ⊢; omega, by dsimp only; omega⟩
                  cases u2 with
                  | nil => trivial
                  | cons g t => exact ⟨z g t rfl, by simpa using pe⟩
                · have := h2 w r rfl; rw [k] at this; cases this
theorem hw (s : QrwState) (h : ValidQrw s) (e : s.activeWriter = none) : ∀ a t, s.waitQueue = a :: t → a.kind = .writer := by
  intro a t g; have := h.2.2.1 e; rw [g] at this; exact this.1
theorem step_ok (s : QrwState) (op : QrwOp) (h : ValidQrw s) : ValidQrw (stepQrw s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5⟩ := h; rw [ndi] at b1
  have nz : ∀ k, ¬ memNat k (allTids s) = true → (allTids s ++ [k]).Nodup := fun k g => List.nodup_append.2 ⟨b1, by simp, fun x hx y hy e => by simp at hy; subst hy; subst e; exact mn _ _ g hx⟩
  cases op with
  | readLock k => simp only [stepQrw]; split
                  · exact hh
                  · rename_i c; have n := nz k c; split
                    · rename_i d; simp at d; cases w : s.activeWriter with
                      | some z => simp [w] at d
                      | none => refine ⟨(ndi _).2 (by simpa [allTids, w, d.2] using n), by simp [w], by simp [d.2], by simp [w] at b4 ⊢; omega, by dsimp only; omega⟩
                    · rename_i d; refine ⟨(ndi _).2 (by simpa [allTids] using n), b2, fun e => ?_, b4, by simp only [List.length_append, List.length_singleton]; omega⟩
                      dsimp only at e ⊢; have := b3 e; cases w : s.waitQueue with
                      | nil => simp [e, w] at d
                      | cons a t => rw [w] at this; exact this
  | writeLock k => simp only [stepQrw]; split
                   · exact hh
                   · rename_i c; have n := nz k c; split
                     · rename_i d; simp at d; cases w : s.activeWriter with
                       | some z => simp [w] at d
                       | none => refine ⟨(ndi _).2 (by simpa [allTids, w, d.2, d.1.2] using n), fun _ => d.1.2, by simp, by simp [w] at b4 ⊢; omega, by dsimp only; omega⟩
                     · rename_i d; refine ⟨(ndi _).2 (by simpa [allTids] using n), b2, fun e => ?_, b4, by simp only [List.length_append, List.length_singleton]; omega⟩
                       dsimp only at e ⊢; have := b3 e; cases w : s.waitQueue with
                       | nil => refine ⟨rfl, fun g => ?_⟩; simp [e, w, g] at d
                       | cons a t => rw [w] at this; exact this
  | readUnlock k => simp only [stepQrw]; split
                    · exact hh
                    · rename_i r e; have q := rn _ _ _ e; cases w : s.activeWriter with
                      | some z => have := b2 (by simp [w]); rw [this] at q; simp at q
                      | none => refine dr _ rfl ?_ (Or.inr (hw s hh w)) ?_ b5
                                · simp only [allTids, w, List.append_nil] at b1; exact b1.sublist (q.1.append (List.Sublist.refl _))
                                · simp [w] at b4; dsimp only; omega
  | writeUnlock k => simp only [stepQrw]; split
                     · rename_i c; simp at c; have z := b2 (by simp [c]); refine dr _ rfl ?_ (Or.inl z) ?_ b5
                       · simp only [allTids, c, z] at b1 ⊢; exact b1.sublist (by simp)
                       · simp [c, z] at b4 ⊢; omega
                     · exact hh

--nohint ndi
--nohint mn
--nohint rn
--nohint pl
--nohint dr
--nohint hw
--nohint step_ok


theorem run_ok (ops : List QrwOp) : ∀ s, ValidQrw s → ValidQrw (runQrw s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidQrw (initQrw ) := by
  first | (simp [ValidQrw, initQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done) | grind [ValidQrw, initQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or] | (simp [ValidQrw, initQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; omega)
theorem reach_ok  (ops : List QrwOp) : ValidQrw (runQrw (initQrw ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runQrw (initQrw ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQrw, initQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done) | grind [ValidQrw, initQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or] | (simp [ValidQrw, initQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; omega))
  · grind [ValidQrw, stepQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]
  · grind [ValidQrw, stepQrw, NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]
  · (simp_all [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, initQrw, stepQrw, runQrw, ValidQrw, qrwWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, initQrw, stepQrw, runQrw, ValidQrw, qrwWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, initQrw, stepQrw, runQrw, ValidQrw, qrwWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, initQrw, stepQrw, runQrw, ValidQrw, qrwWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, initQrw, stepQrw, runQrw, ValidQrw, qrwWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done)
  · (simp_all [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, initQrw, stepQrw, runQrw, ValidQrw, qrwWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQrw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQrw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeNat, hasQueuedWriter, popLeadingReaders, allTids, drainWaiters, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasQueuedWriter_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasQueuedWriter_app_or]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
