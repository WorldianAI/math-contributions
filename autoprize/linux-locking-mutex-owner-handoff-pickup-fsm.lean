/-
  AutoPrize (autoprize.org), problem linux-locking-mutex-owner-handoff-pickup-fsm
  Accepted 2026-12-31, proof id 59660, first solver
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
theorem en (o : Option Nat) (w h p : Bool) : wordHasWaiters (encodeOwnerWord o w h p) = w ∧ wordHasHandoff (encodeOwnerWord o w h p) = h ∧ wordHasPickup (encodeOwnerWord o w h p) = p ∧ wordOwnerTid (encodeOwnerWord o w h p) = o.getD 0 := by
  generalize hx : o.getD 0 = x
  cases w <;> cases h <;> cases p <;> simp only [wordHasWaiters, wordHasHandoff, wordHasPickup, wordOwnerTid, encodeOwnerWord, hx, beq_iff_eq, beq_eq_false_iff_ne, if_true, if_false, Bool.false_eq_true] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem q1 (v : Nat) (o : Option Nat) (w h p : Bool) (e : v = encodeOwnerWord o w h p) : wordHasWaiters v = w ∧ wordHasHandoff v = h ∧ wordHasPickup v = p ∧ wordOwnerTid v = o.getD 0 := by
  subst e; exact en o w h p
theorem mk (s : MutexState) (hb : Bool) (n : NoDupNat (allMutexTids s)) (p : ∀ t ∈ allMutexTids s, 0 < t) (a : s.holder.isSome → s.handoffTarget = none) (b : hb = true → s.holder.isSome ∧ s.waitList ≠ [] ∧ s.handoffTarget = none)
    (e : s.ownerWord = encodeOwnerWord (match s.holder, s.handoffTarget with | some h, _ => some h | none, ht => ht) (!s.waitList.isEmpty) hb s.handoffTarget.isSome) : ValidMutex s := by
  have q := q1 _ _ _ _ _ e
  refine ⟨n, p, a, q.2.2.1, q.1, fun h => b (q.2.1.symm.trans h), ?_⟩
  rw [q.2.1]; exact e
theorem na (l : List Nat) (x : Nat) (h : NoDupNat l) (h2 : x ∉ l) : NoDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h2
    refine ⟨?_, ih h.2 h2.2⟩
    show a ∉ t ++ [x]
    rw [List.mem_append, List.mem_singleton, not_or]; exact ⟨h.1, fun e => h2.1 e.symm⟩
theorem step_ok (s : MutexState) (op : MutexOp) (h : ValidMutex s) : ValidMutex (stepMutex s op) := by
  have h0 := h
  obtain ⟨n, p, e3, e4, e5, e6, e7⟩ := h
  have q := q1 _ _ _ _ _ e7
  cases op with
  | trylock t =>
    simp only [stepMutex]; split
    · exact h0
    · split
      · rename_i c1 c2; simp [tidActive] at c1 c2
        have hh : s.holder = none := by
          cases z : s.holder with
          | none => rfl
          | some x => have := p x (by simp [allMutexTids, z]); have := q.2.2.2; simp [z] at this; omega
        have ht : s.handoffTarget = none := by
          cases z : s.handoffTarget with
          | none => rfl
          | some x => rw [z] at e4; simp [c2.2] at e4
        refine mk _ false ?_ ?_ (fun _ => ht) (by simp) (by simp [ht])
        · simp only [allMutexTids, hh, ht] at n ⊢; exact ⟨by simpa using c1.2.2, n⟩
        · simp only [allMutexTids, hh, ht] at p ⊢; intro y hy; simp at hy p
          rcases hy with rfl | hy
          · omega
          · exact p y hy
      · exact h0
  | lockSlow t =>
    simp only [stepMutex]; split
    · exact h0
    · rename_i c1; simp [tidActive] at c1
      split
      · rename_i c2; simp at c2
        have hw := c2.2
        have hh : s.holder = none := by
          cases z : s.holder with
          | none => rfl
          | some x => have := p x (by simp [allMutexTids, z]); have := q.2.2.2; simp [z, c2.1, wordOwnerTid] at this; omega
        have ht : s.handoffTarget = none := by
          cases z : s.handoffTarget with
          | none => rfl
          | some x => rw [z, c2.1] at e4; simp [wordHasPickup] at e4
        refine mk _ false ?_ ?_ (fun _ => ht) (by simp) (by simp [ht, hw])
        · simp only [allMutexTids, hh, ht, hw]; exact ⟨by simp, trivial⟩
        · simp only [allMutexTids, hh, ht, hw]; intro y hy; simp at hy; omega
      · have al : ∀ r, allMutexTids { s with waitList := s.waitList ++ [t], ownerWord := r } = allMutexTids s ++ [t] := by
          intro r; simp [allMutexTids]
        refine mk _ (wordHasHandoff s.ownerWord) ?_ ?_ e3 (fun z => ?_) ?_
        · rw [al]; refine na _ _ n ?_
          clear e4 e5 e6 e7 q h0 n p
          cases z1 : s.holder <;> cases z2 : s.handoffTarget <;> simp_all [allMutexTids] <;> (try exact fun e => c1.2.1 e.symm) <;> (try grind)
        · rw [al]; intro y hy; rcases List.mem_append.1 hy with hy | hy
          · exact p y hy
          · simp at hy; omega
        · have := e6 z; exact ⟨this.1, by simp, this.2.2⟩
        · dsimp only; rw [e4]; cases z1 : s.holder <;> cases z2 : s.handoffTarget <;> cases s.waitList <;> simp [z1, z2]
  | setHandoff t =>
    simp only [stepMutex]; split
    · split
      · rename_i w r e c; simp at c
        have ht := e3 c.1.1.2
        refine mk _ true n p e3 (fun _ => ⟨c.1.1.2, by simp [e], ht⟩) ?_
        dsimp only; rw [ht, e]; cases s.holder <;> simp
      · exact h0
    · exact h0
  | unlock t =>
    simp only [stepMutex]; split
    · exact h0
    · rename_i c; simp at c
      have ht := e3 (by simp [c])
      split
      · rename_i c2
        split
        · rename_i w r e
          simp only [allMutexTids, c, ht, e] at n p
          refine mk _ false n.2 (fun y hy => p y (List.mem_cons_of_mem _ hy)) (by simp) (by simp) (by simp)
        · rename_i e; exact absurd e (e6 c2).2.1
      · simp only [allMutexTids, c, ht] at n p
        refine mk _ false ?_ ?_ (by simp) (by simp) (by simp [ht])
        · simp only [allMutexTids, ht]; exact n.2
        · simp only [allMutexTids, ht]; exact fun y hy => p y (List.mem_cons_of_mem _ hy)
  | pickupLock t =>
    simp only [stepMutex]; split
    · exact h0
    · rename_i c; simp at c
      have hh : s.holder = none := by
        cases z : s.holder with
        | none => rfl
        | some x => have := e3 (by simp [z]); simp [c.1] at this
      simp only [allMutexTids, hh, c.1] at n p
      exact mk _ false n p (by simp) (by simp) (by simp)
  | wakeWaiter t =>
    simp only [stepMutex]; split
    · rename_i w r e
      split
      · rename_i c; simp at c
        simp only [allMutexTids, c.1.1.2, c.1.2, e] at n p
        have ht := c.1.2
        refine mk _ false ?_ ?_ (fun _ => ht) (by simp) (by simp [ht])
        · simp only [allMutexTids, ht]; exact n
        · simp only [allMutexTids, ht]; exact p
      · exact h0
    · exact h0
theorem ot (s : MutexState) (a : Nat) (h : ValidMutex s) (h1 : s.holder = some a) : wordOwnerTid s.ownerWord = a ∧ 0 < a := by
  obtain ⟨n, p, e3, e4, e5, e6, e7⟩ := h
  have q := q1 _ _ _ _ _ e7
  exact ⟨by rw [q.2.2.2, h1]; rfl, p a (by simp [allMutexTids, h1])⟩
--nohint en
--nohint q1
--nohint mk
--nohint na
--nohint ot


theorem run_ok (ops : List MutexOp) : ∀ s, ValidMutex s → ValidMutex (runMutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMutex (initMutex ) := by
  first | (simp [ValidMutex, initMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidMutex, initMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidMutex, initMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok  (ops : List MutexOp) : ValidMutex (runMutex (initMutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMutex (initMutex ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMutex, initMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidMutex, initMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidMutex, initMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · rename_i s a b h h1 h2
    have q := ot s a h h1
    simp only [stepMutex]; split
    · exact h1
    · split
      · rename_i c; simp at c; omega
      · exact h1
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidMutex, stepMutex, encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMutex]) <;> (repeat' split) <;> first | rfl | grind [encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMutex]) <;> (repeat' split) <;> first | rfl | grind [encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMutex]) <;> (repeat' split) <;> first | rfl | grind [encodeOwnerWord, wordOwnerTid, wordHasWaiters, wordHasHandoff, wordHasPickup, NoDupNat, tidActive, allMutexTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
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
