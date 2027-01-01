/-
  AutoPrize (autoprize.org), problem linux-drivers-iio-trigger-poll-consumer-fsm
  Accepted 2026-12-30, proof id 59627, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllPosCid_mem (l : List Nat) (e : Nat) (h : AllPosCid l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllPosCid] | grind (splits := 20) [AllPosCid, Option.isSome]
theorem AllPosCid_append (l m : List Nat) : AllPosCid (l ++ m) ↔ AllPosCid l ∧ AllPosCid m := by
  induction l <;> first | grind [AllPosCid] | grind (splits := 20) [AllPosCid, Option.isSome]
theorem removeCid_len_le (x : Nat) (l : List Nat) : (removeCid x l).length ≤ l.length := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem AllPosCid_removeCid (x : Nat) (l : List Nat) (h : AllPosCid l) (ha : 0 < x) : AllPosCid (removeCid x l) := by
  induction l <;> first | grind [removeCid, AllPosCid] | grind (splits := 20) [removeCid, AllPosCid, Option.isSome]
theorem AllPosCid_cat (l m : List Nat) : AllPosCid (l ++ m) ↔ AllPosCid l ∧ AllPosCid m := by
  induction l <;> first | grind [AllPosCid] | grind (splits := 20) [AllPosCid, Option.isSome]
theorem memCid_iff (k : Nat) (l : List Nat) : memCid k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memCid] | grind (splits := 20) [memCid, Option.isSome]
theorem AllPosCid_gp  (l : List Nat) (x : Nat) (h : AllPosCid l) (hm : x ∈ l) : (0 < x) := by
  induction l <;> first | grind [AllPosCid] | grind (splits := 20) [AllPosCid, Option.isSome]
theorem memCid_mt (k : Nat) (l : List Nat) : memCid k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memCid] | grind (splits := 20) [memCid, Option.isSome]
theorem memCid_app_or (x : Nat) (l m : List Nat) : memCid x (l ++ m) = (memCid x l || memCid x m) := by
  induction l <;> first | grind [memCid] | grind (splits := 20) [memCid, Option.isSome]
theorem mz (x : Nat) (l : List Nat) (h : memCid x l = false) : removeCid x l = l := by
  induction l <;> grind [memCid, removeCid]
theorem mr (x y : Nat) (l : List Nat) (h : memCid y l = false) : memCid y (removeCid x l) = false := by
  induction l <;> grind [memCid, removeCid]
theorem ur (x : Nat) (l : List Nat) (h : UniqueCid l) : UniqueCid (removeCid x l) := by
  induction l <;> grind [UniqueCid, removeCid, mr]
theorem lr (x : Nat) (l : List Nat) (h : UniqueCid l) (h2 : memCid x l = true) : (removeCid x l).length + 1 = l.length := by
  induction l <;> grind [UniqueCid, removeCid, memCid, mz]
--nohint mz
--nohint mr

theorem step_ok (s : IioTrigState) (op : IioTrigOp) (h : ValidIioTrig s) : ValidIioTrig (stepIioTrig s op) := by
  simp only [ValidIioTrig] at h
  cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIioTrig]); (repeat' apply And.intro) <;> first | omega | grind [ValidIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr] | grind (splits := 20) [ValidIioTrig, Option.isSome, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]) | ((skip) <;> grind [ValidIioTrig, Option.isSome, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]) | (simp_all [Option.isSome]; grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]) | grind (splits := 25) (ematch := 10) [ValidIioTrig, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
theorem run_ok (ops : List IioTrigOp) : ∀ s, ValidIioTrig s → ValidIioTrig (runIioTrig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mc : Nat) : ValidIioTrig (initIioTrig mc) := by
  first | (simp [ValidIioTrig, initIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done) | grind [ValidIioTrig, initIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr] | (simp [ValidIioTrig, initIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; omega)
theorem reach_ok (mc : Nat) (ops : List IioTrigOp) : ValidIioTrig (runIioTrig (initIioTrig mc) ops) := run_ok ops _ (init_ok mc)
grind_pattern reach_ok => runIioTrig (initIioTrig mc) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIioTrig, initIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done) | grind [ValidIioTrig, initIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr] | (simp [ValidIioTrig, initIioTrig, memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | rfl | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | rfl | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | rfl | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | rfl | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | rfl | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | rfl | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIioTrig]) <;> (repeat' split) <;> first | rfl | grind [memCid, removeCid, AllPosCid, UniqueCid, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]))
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
  · (simp_all [memCid, removeCid, AllPosCid, UniqueCid, initIioTrig, stepIioTrig, runIioTrig, ValidIioTrig, iioTrigWitnessTrace, AllPosCid_mem, AllPosCid_append, removeCid_len_le, AllPosCid_removeCid, AllPosCid_cat, memCid_iff, AllPosCid_gp, memCid_mt, memCid_app_or, ur, lr]; done)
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
