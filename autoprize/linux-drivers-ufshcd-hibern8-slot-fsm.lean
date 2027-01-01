/-
  AutoPrize (autoprize.org), problem linux-drivers-ufshcd-hibern8-slot-fsm
  Accepted 2026-12-31, proof id 59829, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasSlot_iff (k : Nat) (l : List Nat) : hasSlot k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasSlot] | grind (splits := 20) [hasSlot, Option.isSome]
theorem hasSlot_f (k : Nat) (l : List Nat) (h : hasSlot k l = false) : k ∉ l := by
  induction l <;> first | grind [hasSlot] | grind (splits := 20) [hasSlot, Option.isSome]
theorem hasSlot_app (k : Nat) (l m : List Nat) : hasSlot k (l ++ m) = (hasSlot k l || hasSlot k m) := by
  induction l <;> first | grind [hasSlot] | grind (splits := 20) [hasSlot, Option.isSome]
theorem NoDupSlot_append (l : List Nat) (a : Nat) (h : NoDupSlot l) (h2 : a ∉ l) : NoDupSlot (l ++ [a]) := by
  induction l <;> first | grind [NoDupSlot, hasSlot_iff] | grind (splits := 20) [NoDupSlot, hasSlot_iff, Option.isSome]
theorem removeSlot_len_le (t : Nat) (l : List Nat) : (removeSlot t l).length ≤ l.length := by
  induction l <;> first | grind [removeSlot] | grind (splits := 20) [removeSlot, Option.isSome]
theorem removeSlot_sub (t : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeSlot t l) : x ∈ l := by
  induction l <;> first | grind [removeSlot] | grind (splits := 20) [removeSlot, Option.isSome]
theorem NoDupSlot_removeSlot_p (t : Nat) (l : List Nat) (h : NoDupSlot l) : NoDupSlot (removeSlot t l) := by
  induction l <;> first | grind [removeSlot, NoDupSlot, removeSlot_sub] | grind (splits := 20) [removeSlot, NoDupSlot, removeSlot_sub, Option.isSome]
theorem NoDupSlot_app (l : List Nat) (m : List Nat) (h : NoDupSlot (l ++ m)) : NoDupSlot l := by
  induction l <;> first | grind [NoDupSlot] | grind (splits := 20) [NoDupSlot, Option.isSome]
theorem NoDupSlot_cat (l m : List Nat) : NoDupSlot (l ++ m) ↔ NoDupSlot l ∧ NoDupSlot m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupSlot, hasSlot_iff] | grind (splits := 20) [NoDupSlot, hasSlot_iff, Option.isSome]
theorem AllSlotsInRange_cat (k : Nat) (l m : List Nat) : AllSlotsInRange k (l ++ m) ↔ AllSlotsInRange k l ∧ AllSlotsInRange k m := by
  induction l <;> first | grind [AllSlotsInRange] | grind (splits := 20) [AllSlotsInRange, Option.isSome]
theorem AllSlotsInRange_removeSlot_p (k : Nat) (q : Nat) (l : List Nat) (h : AllSlotsInRange k l) : AllSlotsInRange k (removeSlot q l) := by
  induction l <;> first | grind [AllSlotsInRange, removeSlot] | grind (splits := 20) [AllSlotsInRange, removeSlot, Option.isSome]
theorem AllSlotsInRange_mono (k j : Nat) (l : List Nat) (h : AllSlotsInRange k l) (hj : k ≤ j) : AllSlotsInRange j l := by
  induction l <;> first | grind [AllSlotsInRange] | grind (splits := 20) [AllSlotsInRange, Option.isSome]
theorem AllSlotsInRange_lt (k : Nat) (l : List Nat) (e : Nat) (h : AllSlotsInRange k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [AllSlotsInRange] | grind (splits := 20) [AllSlotsInRange, Option.isSome]
theorem hasSlot_gx (t : Nat) (l : List Nat) : hasSlot t l = true ↔ ∃ x ∈ l, (x == t) := by
  induction l <;> first | grind [hasSlot] | grind (splits := 20) [hasSlot, Option.isSome]
theorem removeSlot_gm (t : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeSlot t l) : x ∈ l := by
  induction l <;> first | grind [removeSlot] | grind (splits := 20) [removeSlot, Option.isSome]
theorem removeSlot_gi (t : Nat) (l : List Nat) (x : Nat) : x ∈ removeSlot t l ↔ x ∈ l ∧ ¬(x == t) := by
  induction l <;> first | grind [removeSlot] | grind (splits := 20) [removeSlot, Option.isSome]
theorem AllSlotsInRange_gp (ms : Nat) (l : List Nat) : AllSlotsInRange ms l ↔ ∀ x ∈ l, (x < ms) := by
  induction l <;> first | grind [AllSlotsInRange] | grind (splits := 20) [AllSlotsInRange, Option.isSome]
theorem hasSlot_app_or (t : Nat) (l m : List Nat) : hasSlot t (l ++ m) = (hasSlot t l || hasSlot t m) := by
  induction l <;> first | grind [hasSlot] | grind (splits := 20) [hasSlot, Option.isSome]
theorem NoDupSlot_n_hh (l : List Nat) : (NoDupSlot l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupSlot]
  | cons a0 t ih => first | (simp only [NoDupSlot, List.nodup_cons, ih]; done) | grind [NoDupSlot, List.nodup_cons]
--w87
theorem rz (k : Nat) (l : List Nat) (h : ∀ x ∈ l, k ≠ x) : removeSlot k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [removeSlot]; rw [if_neg (by have := h a (by simp); simpa using fun q => this q.symm), ih (fun x hx => h x (by simp [hx]))]
theorem ln (k : Nat) (l : List Nat) (h : NoDupSlot l) (hk : hasSlot k l = true) : l.length = (removeSlot k l).length + 1 := by
  induction l with
  | nil => simp [hasSlot] at hk
  | cons a t ih =>
    simp only [hasSlot] at hk; simp only [removeSlot]; split at hk
    · rename_i c; simp only [c, if_true]; simp at c; rw [rz _ _ (by rw [← c]; exact h.1)]; rfl
    · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ← ih h.2 hk]
--nohint rz

theorem step_ok (s : UfsState) (op : UfsOp) (h : ValidUfs s) : ValidUfs (stepUfs s op) := by
  simp only [ValidUfs] at h
  cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidUfs]); (repeat' apply And.intro) <;> first | omega | grind [ValidUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln] | grind (splits := 20) [ValidUfs, Option.isSome, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln, cases UicLinkState] | (simp_all; done) | ((cases hq0 : s.linkState) <;> simp_all [Option.isSome] <;> grind [ValidUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln, cases UicLinkState]) | ((cases hq0 : s.linkState) <;> grind [ValidUfs, Option.isSome, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln, cases UicLinkState]) | (simp_all [Option.isSome]; grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]) | grind (splits := 25) (ematch := 10) [ValidUfs, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln, cases UicLinkState]))
theorem run_ok (ops : List UfsOp) : ∀ s, ValidUfs s → ValidUfs (runUfs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ms : Nat) : ValidUfs (initUfs ms) := by
  first | (simp [ValidUfs, initUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done) | grind [ValidUfs, initUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln] | (simp [ValidUfs, initUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; omega)
theorem reach_ok (ms : Nat) (ops : List UfsOp) : ValidUfs (runUfs (initUfs ms) ops) := run_ok ops _ (init_ok ms)
grind_pattern reach_ok => runUfs (initUfs ms) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidUfs, initUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done) | grind [ValidUfs, initUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln] | (simp [ValidUfs, initUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUfs]) <;> (repeat' split) <;> first | rfl | grind [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]))
  · grind [ValidUfs, stepUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]
  · grind [ValidUfs, stepUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]
  · grind [ValidUfs, stepUfs, hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]
  · (simp_all [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, initUfs, stepUfs, runUfs, ValidUfs, ufsWitnessTrace, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done)
  · (simp_all [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, initUfs, stepUfs, runUfs, ValidUfs, ufsWitnessTrace, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done)
  · (simp_all [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, initUfs, stepUfs, runUfs, ValidUfs, ufsWitnessTrace, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done)
  · (simp_all [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, initUfs, stepUfs, runUfs, ValidUfs, ufsWitnessTrace, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done)
  · (simp_all [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, initUfs, stepUfs, runUfs, ValidUfs, ufsWitnessTrace, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done)
  · (simp_all [hasSlot, removeSlot, AllSlotsInRange, NoDupSlot, initUfs, stepUfs, runUfs, ValidUfs, ufsWitnessTrace, hasSlot_iff, hasSlot_f, hasSlot_app, NoDupSlot_append, removeSlot_len_le, removeSlot_sub, NoDupSlot_removeSlot_p, NoDupSlot_app, NoDupSlot_cat, AllSlotsInRange_cat, AllSlotsInRange_removeSlot_p, AllSlotsInRange_mono, AllSlotsInRange_lt, hasSlot_gx, removeSlot_gm, removeSlot_gi, AllSlotsInRange_gp, hasSlot_app_or, ln]; done)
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
