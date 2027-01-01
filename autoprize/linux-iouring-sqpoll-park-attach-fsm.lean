/-
  AutoPrize (autoprize.org), problem linux-iouring-sqpoll-park-attach-fsm
  Accepted 2026-12-31, proof id 59823, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasRing_iff (k : Nat) (l : List Nat) : hasRing k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasRing] | grind (splits := 20) [hasRing, Option.isSome]
theorem hasRing_f (k : Nat) (l : List Nat) (h : hasRing k l = false) : k ∉ l := by
  induction l <;> first | grind [hasRing] | grind (splits := 20) [hasRing, Option.isSome]
theorem hasRing_app (k : Nat) (l m : List Nat) : hasRing k (l ++ m) = (hasRing k l || hasRing k m) := by
  induction l <;> first | grind [hasRing] | grind (splits := 20) [hasRing, Option.isSome]
theorem AllRingIdsPos_mem (l : List Nat) (e : Nat) (h : AllRingIdsPos l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllRingIdsPos] | grind (splits := 20) [AllRingIdsPos, Option.isSome]
theorem AllRingIdsPos_append (l m : List Nat) : AllRingIdsPos (l ++ m) ↔ AllRingIdsPos l ∧ AllRingIdsPos m := by
  induction l <;> first | grind [AllRingIdsPos] | grind (splits := 20) [AllRingIdsPos, Option.isSome]
theorem NoDupRing_append (l : List Nat) (a : Nat) (h : NoDupRing l) (h2 : a ∉ l) : NoDupRing (l ++ [a]) := by
  induction l <;> first | grind [NoDupRing, hasRing_iff] | grind (splits := 20) [NoDupRing, hasRing_iff, Option.isSome]
theorem removeRing_len_le (r : Nat) (l : List Nat) : (removeRing r l).length ≤ l.length := by
  induction l <;> first | grind [removeRing] | grind (splits := 20) [removeRing, Option.isSome]
theorem removeRing_sub (r : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeRing r l) : x ∈ l := by
  induction l <;> first | grind [removeRing] | grind (splits := 20) [removeRing, Option.isSome]
theorem AllRingIdsPos_removeRing (r : Nat) (l : List Nat) (h : AllRingIdsPos l) (ha : 0 < r) : AllRingIdsPos (removeRing r l) := by
  induction l <;> first | grind [removeRing, AllRingIdsPos] | grind (splits := 20) [removeRing, AllRingIdsPos, Option.isSome]
theorem AllRingIdsPos_removeRing_p (r : Nat) (l : List Nat) (h : AllRingIdsPos l) : AllRingIdsPos (removeRing r l) := by
  induction l <;> first | grind [removeRing, AllRingIdsPos, removeRing_sub] | grind (splits := 20) [removeRing, AllRingIdsPos, removeRing_sub, Option.isSome]
theorem NoDupRing_removeRing_p (r : Nat) (l : List Nat) (h : NoDupRing l) : NoDupRing (removeRing r l) := by
  induction l <;> first | grind [removeRing, NoDupRing, removeRing_sub] | grind (splits := 20) [removeRing, NoDupRing, removeRing_sub, Option.isSome]
theorem NoDupRing_app (l : List Nat) (m : List Nat) (h : NoDupRing (l ++ m)) : NoDupRing l := by
  induction l <;> first | grind [NoDupRing] | grind (splits := 20) [NoDupRing, Option.isSome]
theorem AllRingIdsPos_cat (l m : List Nat) : AllRingIdsPos (l ++ m) ↔ AllRingIdsPos l ∧ AllRingIdsPos m := by
  induction l <;> first | grind [AllRingIdsPos] | grind (splits := 20) [AllRingIdsPos, Option.isSome]
theorem NoDupRing_cat (l m : List Nat) : NoDupRing (l ++ m) ↔ NoDupRing l ∧ NoDupRing m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupRing, hasRing_iff] | grind (splits := 20) [NoDupRing, hasRing_iff, Option.isSome]
theorem hasRing_gx (r : Nat) (l : List Nat) : hasRing r l = true ↔ ∃ x ∈ l, (x == r) := by
  induction l <;> first | grind [hasRing] | grind (splits := 20) [hasRing, Option.isSome]
theorem removeRing_gm (r : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeRing r l) : x ∈ l := by
  induction l <;> first | grind [removeRing] | grind (splits := 20) [removeRing, Option.isSome]
theorem removeRing_gi (r : Nat) (l : List Nat) (x : Nat) : x ∈ removeRing r l ↔ x ∈ l ∧ ¬(x == r) := by
  induction l <;> first | grind [removeRing] | grind (splits := 20) [removeRing, Option.isSome]
theorem AllRingIdsPos_gp  (l : List Nat) (x : Nat) (h : AllRingIdsPos l) (hm : x ∈ l) : (0 < x) := by
  induction l <;> first | grind [AllRingIdsPos] | grind (splits := 20) [AllRingIdsPos, Option.isSome]
theorem hasRing_app_or (r : Nat) (l m : List Nat) : hasRing r (l ++ m) = (hasRing r l || hasRing r m) := by
  induction l <;> first | grind [hasRing] | grind (splits := 20) [hasRing, Option.isSome]
theorem NoDupRing_n_hh (l : List Nat) : (NoDupRing l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupRing]
  | cons a0 t ih => first | (simp only [NoDupRing, List.nodup_cons, ih]; done) | grind [NoDupRing, List.nodup_cons]
--w87
theorem rz (k : Nat) (l : List Nat) (h : ∀ x ∈ l, k ≠ x) : removeRing k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [removeRing]; rw [if_neg (by have := h a (by simp); simpa using fun q => this q.symm), ih (fun x hx => h x (by simp [hx]))]
theorem ln (k : Nat) (l : List Nat) (h : NoDupRing l) (hk : hasRing k l = true) : l.length = (removeRing k l).length + 1 := by
  induction l with
  | nil => simp [hasRing] at hk
  | cons a t ih =>
    simp only [hasRing] at hk; simp only [removeRing]; split at hk
    · rename_i c; simp only [c, if_true]; simp at c; rw [rz _ _ (by rw [← c]; exact h.1)]; rfl
    · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ← ih h.2 hk]
--nohint rz

theorem step_ok (s : SqPollState) (op : SqPollOp) (h : ValidSqPoll s) : ValidSqPoll (stepSqPoll s op) := by
  simp only [ValidSqPoll] at h
  cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSqPoll]); (repeat' apply And.intro) <;> first | omega | grind [ValidSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln] | grind (splits := 20) [ValidSqPoll, Option.isSome, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]) | ((skip) <;> grind [ValidSqPoll, Option.isSome, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]) | (simp_all [Option.isSome]; grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]) | grind (splits := 25) (ematch := 10) [ValidSqPoll, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
theorem run_ok (ops : List SqPollOp) : ∀ s, ValidSqPoll s → ValidSqPoll (runSqPoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mr : Nat) : ValidSqPoll (initSqPoll mr) := by
  first | (simp [ValidSqPoll, initSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]; done) | grind [ValidSqPoll, initSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln] | (simp [ValidSqPoll, initSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]; omega)
theorem reach_ok (mr : Nat) (ops : List SqPollOp) : ValidSqPoll (runSqPoll (initSqPoll mr) ops) := run_ok ops _ (init_ok mr)
grind_pattern reach_ok => runSqPoll (initSqPoll mr) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSqPoll, initSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]; done) | grind [ValidSqPoll, initSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln] | (simp [ValidSqPoll, initSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind [hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runSqPoll]; done)
       | cons op t ih =>
         simp only [runSqPoll] at *
         apply ih <;> (cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidSqPoll, Option.isSome, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]))
  · grind [ValidSqPoll, stepSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]
  · grind [ValidSqPoll, stepSqPoll, hasRing, removeRing, AllRingIdsPos, NoDupRing, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]
  · (simp_all [hasRing, removeRing, AllRingIdsPos, NoDupRing, initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]; done)
  · (simp_all [hasRing, removeRing, AllRingIdsPos, NoDupRing, initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace, hasRing_iff, hasRing_f, hasRing_app, AllRingIdsPos_mem, AllRingIdsPos_append, NoDupRing_append, removeRing_len_le, removeRing_sub, AllRingIdsPos_removeRing, AllRingIdsPos_removeRing_p, NoDupRing_removeRing_p, NoDupRing_app, AllRingIdsPos_cat, NoDupRing_cat, hasRing_gx, removeRing_gm, removeRing_gi, AllRingIdsPos_gp, hasRing_app_or, ln]; done)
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
