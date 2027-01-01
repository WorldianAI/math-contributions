/-
  AutoPrize (autoprize.org), problem linux-block-blk-rq-qos-inflight-wait-fsm
  Accepted 2026-12-30, proof id 59626, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllPosNat_mem (l : List Nat) (e : Nat) (h : AllPosNat l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllPosNat] | grind (splits := 20) [AllPosNat, Option.isSome]
theorem AllPosNat_append (l m : List Nat) : AllPosNat (l ++ m) ↔ AllPosNat l ∧ AllPosNat m := by
  induction l <;> first | grind [AllPosNat] | grind (splits := 20) [AllPosNat, Option.isSome]
theorem removeNat_len_le (x : Nat) (l : List Nat) : (removeNat x l).length ≤ l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem AllPosNat_removeNat (x : Nat) (l : List Nat) (h : AllPosNat l) (ha : 0 < x) : AllPosNat (removeNat x l) := by
  induction l <;> first | grind [removeNat, AllPosNat] | grind (splits := 20) [removeNat, AllPosNat, Option.isSome]
theorem AllPosNat_cat (l m : List Nat) : AllPosNat (l ++ m) ↔ AllPosNat l ∧ AllPosNat m := by
  induction l <;> first | grind [AllPosNat] | grind (splits := 20) [AllPosNat, Option.isSome]
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem AllPosNat_gp  (l : List Nat) (x : Nat) (h : AllPosNat l) (hm : x ∈ l) : (0 < x) := by
  induction l <;> first | grind [AllPosNat] | grind (splits := 20) [AllPosNat, Option.isSome]
theorem memNat_mt (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem mz (x : Nat) (l : List Nat) (h : memNat x l = false) : removeNat x l = l := by
  induction l <;> grind [memNat, removeNat]
theorem mr (x y : Nat) (l : List Nat) (h : memNat y l = false) : memNat y (removeNat x l) = false := by
  induction l <;> grind [memNat, removeNat]
theorem ur (x : Nat) (l : List Nat) (h : UniqueNat l) : UniqueNat (removeNat x l) := by
  induction l <;> grind [UniqueNat, removeNat, mr]
theorem lr (x : Nat) (l : List Nat) (h : UniqueNat l) (h2 : memNat x l = true) : (removeNat x l).length + 1 = l.length := by
  induction l <;> grind [UniqueNat, removeNat, memNat, mz]
--nohint mz
--nohint mr

theorem step_ok (s : RqQosState) (op : RqQosOp) (h : ValidRqQos s) : ValidRqQos (stepRqQos s op) := by
  simp only [ValidRqQos] at h
  cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRqQos]); (repeat' apply And.intro) <;> first | omega | grind [ValidRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr] | grind (splits := 20) [ValidRqQos, Option.isSome, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]) | ((skip) <;> grind [ValidRqQos, Option.isSome, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]) | (simp_all [Option.isSome]; grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]) | grind (splits := 25) (ematch := 10) [ValidRqQos, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]))
theorem run_ok (ops : List RqQosOp) : ∀ s, ValidRqQos s → ValidRqQos (runRqQos s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (md mw : Nat) : ValidRqQos (initRqQos md mw) := by
  first | (simp [ValidRqQos, initRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; done) | grind [ValidRqQos, initRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr] | (simp [ValidRqQos, initRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; omega)
theorem reach_ok (md mw : Nat) (ops : List RqQosOp) : ValidRqQos (runRqQos (initRqQos md mw) ops) := run_ok ops _ (init_ok md mw)
grind_pattern reach_ok => runRqQos (initRqQos md mw) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRqQos, initRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; done) | grind [ValidRqQos, initRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr] | (simp [ValidRqQos, initRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | rfl | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | rfl | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | rfl | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | rfl | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | rfl | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRqQos]) <;> (repeat' split) <;> first | rfl | grind [memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]))
  · (simp_all [memNat, removeNat, AllPosNat, UniqueNat, initRqQos, stepRqQos, runRqQos, ValidRqQos, rqQosWitnessTrace, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; done)
  · (simp_all [memNat, removeNat, AllPosNat, UniqueNat, initRqQos, stepRqQos, runRqQos, ValidRqQos, rqQosWitnessTrace, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; done)
  · (simp_all [memNat, removeNat, AllPosNat, UniqueNat, initRqQos, stepRqQos, runRqQos, ValidRqQos, rqQosWitnessTrace, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; done)
  · grind [ValidRqQos, stepRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]
  · grind [ValidRqQos, stepRqQos, memNat, removeNat, AllPosNat, UniqueNat, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]
  · (simp_all [memNat, removeNat, AllPosNat, UniqueNat, initRqQos, stepRqQos, runRqQos, ValidRqQos, rqQosWitnessTrace, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; done)
  · (simp_all [memNat, removeNat, AllPosNat, UniqueNat, initRqQos, stepRqQos, runRqQos, ValidRqQos, rqQosWitnessTrace, AllPosNat_mem, AllPosNat_append, removeNat_len_le, AllPosNat_removeNat, AllPosNat_cat, memNat_iff, AllPosNat_gp, memNat_mt, memNat_app_or, ur, lr]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
