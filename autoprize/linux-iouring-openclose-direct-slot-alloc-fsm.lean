/-
  AutoPrize (autoprize.org), problem linux-iouring-openclose-direct-slot-alloc-fsm
  Accepted 2026-12-31, proof id 59668, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeSlot_len_le (x : Nat) (l : List Nat) : (removeSlot x l).length ≤ l.length := by
  induction l <;> first | grind [removeSlot] | grind (splits := 20) [removeSlot, Option.isSome]
theorem memSlot_iff (k : Nat) (l : List Nat) : memSlot k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memSlot] | grind (splits := 20) [memSlot, Option.isSome]
theorem AllLt_cat (k : Nat) (l m : List Nat) : AllLt k (l ++ m) ↔ AllLt k l ∧ AllLt k m := by
  induction l <;> first | grind [AllLt] | grind (splits := 20) [AllLt, Option.isSome]
theorem AllLt_removeSlot_p (k : Nat) (q : Nat) (l : List Nat) (h : AllLt k l) : AllLt k (removeSlot q l) := by
  induction l <;> first | grind [AllLt, removeSlot] | grind (splits := 20) [AllLt, removeSlot, Option.isSome]
theorem AllLt_mono (k j : Nat) (l : List Nat) (h : AllLt k l) (hj : k ≤ j) : AllLt j l := by
  induction l <;> first | grind [AllLt] | grind (splits := 20) [AllLt, Option.isSome]
theorem AllLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : AllLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [AllLt] | grind (splits := 20) [AllLt, Option.isSome]
theorem AllLt_gp (bound : Nat) (l : List Nat) : AllLt bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [AllLt] | grind (splits := 20) [AllLt, Option.isSome]
theorem memSlot_mt (k : Nat) (l : List Nat) : memSlot k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memSlot] | grind (splits := 20) [memSlot, Option.isSome]
theorem memSlot_app_or (x : Nat) (l m : List Nat) : memSlot x (l ++ m) = (memSlot x l || memSlot x m) := by
  induction l <;> first | grind [memSlot] | grind (splits := 20) [memSlot, Option.isSome]
theorem removeSlot_memSlot_z (k : Nat) (l : List Nat) (h : memSlot k l = false) : removeSlot k l = l := by
  induction l <;> first | grind [removeSlot, memSlot] | grind (splits := 20) [removeSlot, memSlot, Option.isSome]
theorem removeSlot_memSlot_r (k x : Nat) (l : List Nat) (h : memSlot x l = false) : memSlot x (removeSlot k l) = false := by
  induction l <;> first | grind [removeSlot, memSlot] | grind (splits := 20) [removeSlot, memSlot, Option.isSome]
theorem UniqueSlot_removeSlot_u (k : Nat) (l : List Nat) (h : UniqueSlot l) : UniqueSlot (removeSlot k l) := by
  induction l <;> first | grind [UniqueSlot, removeSlot, removeSlot_memSlot_r] | grind (splits := 20) [UniqueSlot, removeSlot, removeSlot_memSlot_r, Option.isSome]
theorem removeSlot_memSlot_l (k : Nat) (l : List Nat) (h : UniqueSlot l) (h2 : memSlot k l = true) : (removeSlot k l).length + 1 = l.length := by
  induction l <;> first | grind [UniqueSlot, removeSlot, memSlot, removeSlot_memSlot_z] | grind (splits := 20) [UniqueSlot, removeSlot, memSlot, removeSlot_memSlot_z, Option.isSome]
theorem mz (x : Nat) (l : List Nat) (h : memSlot x l = false) : removeSlot x l = l := by
  induction l <;> grind [memSlot, removeSlot]
theorem mr (x y : Nat) (l : List Nat) (h : memSlot y l = false) : memSlot y (removeSlot x l) = false := by
  induction l <;> grind [memSlot, removeSlot]
theorem ur (x : Nat) (l : List Nat) (h : UniqueSlot l) : UniqueSlot (removeSlot x l) := by
  induction l <;> grind [UniqueSlot, removeSlot, mr]
theorem lr (x : Nat) (l : List Nat) (h : UniqueSlot l) (h2 : memSlot x l = true) : (removeSlot x l).length + 1 = l.length := by
  induction l <;> grind [UniqueSlot, removeSlot, memSlot, mz]
theorem ff (occ : List Nat) (k : Nat) : ∀ st x, findFreeInRange st k occ = some x → st ≤ x ∧ x < st + k ∧ memSlot x occ = false := by
  induction k with
  | zero => intro st x h; simp [findFreeInRange] at h
  | succ k ih =>
    intro st x h; simp only [findFreeInRange] at h; split at h
    · rename_i c; simp at c h; subst h; exact ⟨Nat.le_refl _, by omega, c⟩
    · have := ih _ _ h; exact ⟨by omega, by omega, this.2.2⟩
theorem f1 (st k x : Nat) (occ : List Nat) (h : findFreeInRange st k occ = some x) : x < st + k := (ff _ _ _ _ h).2.1
theorem f2 (st k x : Nat) (occ : List Nat) (h : findFreeInRange st k occ = some x) : memSlot x occ = false := (ff _ _ _ _ h).2.2
theorem al (b : Nat) (l : List Nat) : AllLt b l ↔ ∀ x ∈ l, x < b := by
  induction l <;> simp_all [AllLt]
theorem rm (x y : Nat) (l : List Nat) (h : y ∈ removeSlot x l) : y ∈ l := by
  induction l <;> grind [removeSlot]
theorem step_ok (s : DirectSlotState) (op : DirectSlotOp) (h : ValidDirectSlots s) : ValidDirectSlots (stepDirectSlots s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | setAllocRange a b =>
    simp only [stepDirectSlots]; split
    · exact ⟨h1, ‹_›, h3, h4, h5⟩
    · exact h0
  | installAuto =>
    simp only [stepDirectSlots]; split
    · rename_i x e; have := ff _ _ _ _ e
      refine ⟨h1, h2, ⟨by dsimp only; omega, h3⟩, ⟨this.2.2, h4⟩, ?_⟩
      dsimp only; simp only [List.length_cons]; omega
    · exact h0
  | installAt x =>
    simp only [stepDirectSlots]; split
    · rename_i c; simp at c
      refine ⟨h1, h2, ⟨c.1, h3⟩, ⟨c.2, h4⟩, ?_⟩
      dsimp only; simp only [List.length_cons]; omega
    · exact h0
  | closeSlot x =>
    simp only [stepDirectSlots]; split
    · rename_i c
      refine ⟨h1, h2, ?_, ur _ _ h4, ?_⟩
      · rw [al] at *; exact fun y hy => h3 y (rm _ _ _ hy)
      · have := lr _ _ h4 c; dsimp only; omega
    · exact h0
--nohint al
--nohint rm
--nohint ff
--nohint mz
--nohint mr


theorem run_ok (ops : List DirectSlotOp) : ∀ s, ValidDirectSlots s → ValidDirectSlots (runDirectSlots s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidDirectSlots (initDirectSlots n) := by
  first | (simp [ValidDirectSlots, initDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]; done) | grind [ValidDirectSlots, initDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2] | (simp [ValidDirectSlots, initDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]; omega)
theorem reach_ok (n : Nat) (ops : List DirectSlotOp) : ValidDirectSlots (runDirectSlots (initDirectSlots n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runDirectSlots (initDirectSlots n) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDirectSlots, initDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]; done) | grind [ValidDirectSlots, initDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2] | (simp [ValidDirectSlots, initDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]; omega))
  · exact (ff _ _ _ _ ‹_›).1
  · exact (ff _ _ _ _ ‹_›).2.1
  · grind [ValidDirectSlots, stepDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | rfl | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | rfl | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | rfl | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | rfl | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | rfl | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirectSlots]) <;> (repeat' split) <;> first | rfl | grind [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]))
  · grind [ValidDirectSlots, stepDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]
  · grind [ValidDirectSlots, stepDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]
  · grind [ValidDirectSlots, stepDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]
  · grind [ValidDirectSlots, stepDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]
  · grind [ValidDirectSlots, stepDirectSlots, memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]
  · (simp_all [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, initDirectSlots, stepDirectSlots, runDirectSlots, ValidDirectSlots, directSlotWitnessTrace, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]; done)
  · (simp_all [memSlot, removeSlot, findFreeInRange, AllLt, UniqueSlot, initDirectSlots, stepDirectSlots, runDirectSlots, ValidDirectSlots, directSlotWitnessTrace, removeSlot_len_le, memSlot_iff, AllLt_cat, AllLt_removeSlot_p, AllLt_mono, AllLt_lt, AllLt_gp, memSlot_mt, memSlot_app_or, removeSlot_memSlot_z, removeSlot_memSlot_r, UniqueSlot_removeSlot_u, removeSlot_memSlot_l, ur, lr, f1, f2]; done)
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
