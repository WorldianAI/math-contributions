/-
  AutoPrize (autoprize.org), problem linux-kvm-guest-memfd-bind-inval-hole-fsm
  Accepted 2026-12-31, proof id 59651, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllPosSlotId_mem (l : List Nat) (e : Nat) (h : AllPosSlotId l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllPosSlotId] | grind (splits := 20) [AllPosSlotId, Option.isSome]
theorem AllPosSlotId_append (l m : List Nat) : AllPosSlotId (l ++ m) ↔ AllPosSlotId l ∧ AllPosSlotId m := by
  induction l <;> first | grind [AllPosSlotId] | grind (splits := 20) [AllPosSlotId, Option.isSome]
theorem removeSlotId_len_le (x : Nat) (l : List Nat) : (removeSlotId x l).length ≤ l.length := by
  induction l <;> first | grind [removeSlotId] | grind (splits := 20) [removeSlotId, Option.isSome]
theorem AllPosSlotId_removeSlotId (x : Nat) (l : List Nat) (h : AllPosSlotId l) (ha : 0 < x) : AllPosSlotId (removeSlotId x l) := by
  induction l <;> first | grind [removeSlotId, AllPosSlotId] | grind (splits := 20) [removeSlotId, AllPosSlotId, Option.isSome]
theorem AllPosSlotId_cat (l m : List Nat) : AllPosSlotId (l ++ m) ↔ AllPosSlotId l ∧ AllPosSlotId m := by
  induction l <;> first | grind [AllPosSlotId] | grind (splits := 20) [AllPosSlotId, Option.isSome]
theorem memSlotId_iff (k : Nat) (l : List Nat) : memSlotId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memSlotId] | grind (splits := 20) [memSlotId, Option.isSome]
theorem AllPosSlotId_gp  (l : List Nat) (x : Nat) (h : AllPosSlotId l) (hm : x ∈ l) : (0 < x) := by
  induction l <;> first | grind [AllPosSlotId] | grind (splits := 20) [AllPosSlotId, Option.isSome]
theorem memSlotId_mt (k : Nat) (l : List Nat) : memSlotId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memSlotId] | grind (splits := 20) [memSlotId, Option.isSome]
theorem memSlotId_app_or (x : Nat) (l m : List Nat) : memSlotId x (l ++ m) = (memSlotId x l || memSlotId x m) := by
  induction l <;> first | grind [memSlotId] | grind (splits := 20) [memSlotId, Option.isSome]
theorem mm (x : Nat) (l : List Nat) : memSlotId x l = true ↔ x ∈ l := by
  induction l <;> grind [memSlotId]
theorem rr (x : Nat) (l : List Nat) (h : x ∉ l) : removeSlotId x l = l := by
  induction l <;> grind [removeSlotId]
theorem rsu (x y : Nat) (l : List Nat) (h : y ∈ removeSlotId x l) : y ∈ l := by
  induction l <;> grind [removeSlotId]
theorem ru (x : Nat) (l : List Nat) (h : UniqueSlotId l) : UniqueSlotId (removeSlotId x l) := by
  induction l <;> grind [removeSlotId, UniqueSlotId, mm, rsu]
theorem rlen (x : Nat) (l : List Nat) (h : UniqueSlotId l) (h2 : memSlotId x l = true) : (removeSlotId x l).length + 1 = l.length := by
  induction l <;> grind [removeSlotId, UniqueSlotId, mm, rr]
--nohint rsu
--nohint rr

theorem step_ok (s : GmemState) (op : GmemOp) (h : ValidGmem s) : ValidGmem (stepGmem s op) := by
  simp only [ValidGmem] at h
  cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidGmem]); (repeat' apply And.intro) <;> first | omega | grind [ValidGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen] | grind (splits := 20) [ValidGmem, Option.isSome, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]) | ((skip) <;> grind [ValidGmem, Option.isSome, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]) | (simp_all [Option.isSome]; grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]) | grind (splits := 25) (ematch := 10) [ValidGmem, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
theorem run_ok (ops : List GmemOp) : ∀ s, ValidGmem s → ValidGmem (runGmem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ms np : Nat) : ValidGmem (initGmem ms np) := by
  first | (simp [ValidGmem, initGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]; done) | grind [ValidGmem, initGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen] | (simp [ValidGmem, initGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]; omega)
theorem reach_ok (ms np : Nat) (ops : List GmemOp) : ValidGmem (runGmem (initGmem ms np) ops) := run_ok ops _ (init_ok ms np)
grind_pattern reach_ok => runGmem (initGmem ms np) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGmem, initGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]; done) | grind [ValidGmem, initGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen] | (simp [ValidGmem, initGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGmem]) <;> (repeat' split) <;> first | rfl | grind [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]))
  · grind [ValidGmem, stepGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]
  · grind [ValidGmem, stepGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]
  · (simp_all [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, initGmem, stepGmem, runGmem, ValidGmem, gmemWitnessTrace, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]; done)
  · (simp_all [memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, initGmem, stepGmem, runGmem, ValidGmem, gmemWitnessTrace, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]; done)
  · grind [ValidGmem, stepGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]
  · grind [ValidGmem, stepGmem, memSlotId, removeSlotId, AllPosSlotId, UniqueSlotId, AllPosSlotId_mem, AllPosSlotId_append, removeSlotId_len_le, AllPosSlotId_removeSlotId, AllPosSlotId_cat, memSlotId_iff, AllPosSlotId_gp, memSlotId_mt, memSlotId_app_or, mm, ru, rlen]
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
