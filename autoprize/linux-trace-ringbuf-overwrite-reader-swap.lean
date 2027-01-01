/-
  AutoPrize (autoprize.org), problem linux-trace-ringbuf-overwrite-reader-swap
  Accepted 2026-12-31, proof id 59760, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalEvents_append (l m : List RbPage) : totalEvents (l ++ m) = totalEvents l + totalEvents m := by
  induction l <;> first | grind [totalEvents] | grind (splits := 20) [totalEvents, Option.isSome]
theorem SortedStrictSeq_so (a : RbPage) (l : List RbPage) : SortedStrictSeq (a :: l) ↔ (∀ x ∈ l, a.seq < x.seq) ∧ SortedStrictSeq l := by
  induction l generalizing a <;> first | grind [SortedStrictSeq] | grind (splits := 20) [SortedStrictSeq, Option.isSome]
theorem SortedStrictSeq_st (a : RbPage) (l : List RbPage) (h : SortedStrictSeq (a :: l)) : SortedStrictSeq l := by
  induction l <;> first | grind [SortedStrictSeq] | grind (splits := 20) [SortedStrictSeq, Option.isSome]
theorem SortedStrictSeq_sa (b : RbPage) (l : List RbPage) (h : SortedStrictSeq l) (h2 : ∀ x ∈ l, x.seq < b.seq) : SortedStrictSeq (l ++ [b]) := by
  induction l <;> first | grind [SortedStrictSeq, SortedStrictSeq_so] | grind (splits := 20) [SortedStrictSeq, SortedStrictSeq_so, Option.isSome]
theorem totalEvents_app_add  (l m : List RbPage) : totalEvents  (l ++ m) = totalEvents  l + totalEvents  m := by
  induction l <;> first | grind [totalEvents] | grind (splits := 20) [totalEvents, Option.isSome]
--w103
theorem ta (l : List RbPage) (x : RbPage) : totalEvents (l ++ [x]) = totalEvents l + x.events.length := by
  induction l with
  | nil => simp [totalEvents]
  | cons a t ih => simp only [List.cons_append, totalEvents, ih]; omega
theorem sl (l i : List RbPage) (x : RbPage) (h : splitLast l = some (i, x)) : l = i ++ [x] := by
  induction l generalizing i x with
  | nil => simp [splitLast] at h
  | cons a t ih => cases t with
    | nil => simp [splitLast] at h; simp [← h.1, ← h.2]
    | cons b r => simp only [splitLast] at h; split at h
                  · cases h
                  · rename_i j y e; cases h; rw [ih _ _ e]; rfl
theorem sx (l : List RbPage) (h : SortedStrictSeq l) : l.Pairwise (fun a b => a.seq < b.seq) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih => cases t with
    | nil => simp
    | cons b r => have q := ih h.2; refine List.pairwise_cons.2 ⟨fun x hx => ?_, q⟩; have := h.1; rcases List.mem_cons.1 hx with e | e
                  · rw [e]; exact this
                  · exact Nat.lt_trans this ((List.pairwise_cons.1 q).1 x e)
theorem sy (l : List RbPage) (h : l.Pairwise (fun a b => a.seq < b.seq)) : SortedStrictSeq l := by
  induction l with
  | nil => trivial
  | cons a t ih => cases t with
    | nil => trivial
    | cons b r => have q := List.pairwise_cons.1 h; exact ⟨q.1 b (by simp), ih q.2⟩
theorem sa (l : List RbPage) (y : RbPage) (h : SortedStrictSeq l) (hy : ∀ x ∈ l, x.seq < y.seq) : SortedStrictSeq (l ++ [y]) := by
  refine sy _ (List.pairwise_append.2 ⟨sx _ h, by simp, fun a ha b hb => ?_⟩); simp at hb; rw [hb]; exact hy a ha
theorem sb (l i : List RbPage) (x : RbPage) (h : splitLast l = some (i, x)) (hs : SortedStrictSeq l) : SortedStrictSeq i ∧ (∀ y ∈ i, y.seq < x.seq) ∧ l.length = i.length + 1 ∧ totalEvents l = totalEvents i + x.events.length ∧ x ∈ l ∧ ∀ y ∈ i, y ∈ l := by
  have e := sl _ _ _ h; subst e; have q := List.pairwise_append.1 (sx _ hs)
  exact ⟨sy _ q.1, fun y hy => q.2.2 y hy x (by simp), by simp, ta _ _, by simp, fun y hy => by simp [hy]⟩
theorem st (a : RbPage) (l : List RbPage) (h : SortedStrictSeq (a :: l)) : SortedStrictSeq l ∧ ∀ y ∈ l, a.seq < y.seq := by
  have q := List.pairwise_cons.1 (sx _ h); exact ⟨sy _ q.2, q.1⟩
theorem sc (l i : List RbPage) (x : RbPage) (e : List Nat) (n : Nat) (h : splitLast l = some (i, x)) (hs : SortedStrictSeq l) : SortedStrictSeq (i ++ [{ seq := x.seq, events := e, bytesUsed := n }]) := by
  have q := sb _ _ _ h hs; exact sa _ _ q.1 q.2.1
--nohint sl
--nohint sx
--nohint sy

theorem step_ok (s : RbState) (op : RbOp) (h : ValidRb s) : ValidRb (stepRb s op) := by
  simp only [ValidRb] at h
  cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRb]); (repeat' apply And.intro) <;> first | omega | grind [ValidRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc] | grind (splits := 20) [ValidRb, Option.isSome, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]) | ((skip) <;> grind [ValidRb, Option.isSome, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]) | (simp_all [Option.isSome]; grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]) | grind (splits := 25) (ematch := 10) [ValidRb, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]))
theorem run_ok (ops : List RbOp) : ∀ s, ValidRb s → ValidRb (runRb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRb, initRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]; done) | grind [ValidRb, initRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc] | (simp [ValidRb, initRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]; omega))
  · grind [ValidRb, stepRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]
  · grind [ValidRb, stepRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]
  · grind [ValidRb, stepRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]
  · grind [ValidRb, stepRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]
  · grind [ValidRb, stepRb, totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRb]) <;> (repeat' split) <;> first | rfl | grind [totalEvents, SortedStrictSeq, splitLast, totalEvents_append, SortedStrictSeq_so, SortedStrictSeq_st, SortedStrictSeq_sa, totalEvents_app_add, ta, sa, sb, st, sc]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
