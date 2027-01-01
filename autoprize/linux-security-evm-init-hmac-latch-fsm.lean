/-
  AutoPrize (autoprize.org), problem linux-security-evm-init-hmac-latch-fsm
  Accepted 2026-12-30, proof id 59578, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllPosIno_mem (l : List Nat) (e : Nat) (h : AllPosIno l) (hm : e ∈ l) : 0 < e := by
  induction l <;> first | grind [AllPosIno] | grind (splits := 20) [AllPosIno, Option.isSome]
theorem AllPosIno_append (l m : List Nat) : AllPosIno (l ++ m) ↔ AllPosIno l ∧ AllPosIno m := by
  induction l <;> first | grind [AllPosIno] | grind (splits := 20) [AllPosIno, Option.isSome]
theorem AllPosIno_cat (l m : List Nat) : AllPosIno (l ++ m) ↔ AllPosIno l ∧ AllPosIno m := by
  induction l <;> first | grind [AllPosIno] | grind (splits := 20) [AllPosIno, Option.isSome]
theorem memIno_iff (k : Nat) (l : List Nat) : memIno k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memIno] | grind (splits := 20) [memIno, Option.isSome]
theorem memIno_app_or (x : Nat) (l m : List Nat) : memIno x (l ++ m) = (memIno x l || memIno x m) := by
  induction l <;> first | grind [memIno] | grind (splits := 20) [memIno, Option.isSome]
theorem step_ok (s : EvmState) (op : EvmOp) (h : ValidEvm s) : ValidEvm (stepEvm s op) := by
  simp only [ValidEvm] at h
  cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEvm]); (repeat' apply And.intro) <;> first | omega | grind [ValidEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or] | grind (splits := 20) [ValidEvm, Option.isSome, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or] | (simp_all; done) | (simp_all [Option.isSome]; grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])))
theorem run_ok (ops : List EvmOp) : ∀ s, ValidEvm s → ValidEvm (runEvm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEvm (initEvm ) := by
  first | (simp [ValidEvm, initEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done) | grind [ValidEvm, initEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or] | (simp [ValidEvm, initEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; omega)
theorem reach_ok  (ops : List EvmOp) : ValidEvm (runEvm (initEvm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEvm (initEvm ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEvm, initEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done) | grind [ValidEvm, initEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or] | (simp [ValidEvm, initEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]
       | cons op t ih =>
         simp only [runEvm] at *
         have h1 := ih (stepEvm s op)
         cases op <;> simp only [stepEvm] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEvm, memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | rfl | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | rfl | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | rfl | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | rfl | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | rfl | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | rfl | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEvm]) <;> (repeat' split) <;> first | rfl | grind [memIno, AllPosIno, UniqueIno, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]))
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
  · (simp_all [memIno, AllPosIno, UniqueIno, initEvm, stepEvm, runEvm, ValidEvm, evmWitnessTrace, AllPosIno_mem, AllPosIno_append, AllPosIno_cat, memIno_iff, memIno_app_or]; done)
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
  · decide +kernel
