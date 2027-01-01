/-
  AutoPrize (autoprize.org), problem linux-bpf-trampoline-fentry-fexit-fsm
  Accepted 2026-12-30, proof id 59507, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem noDupNat_removeNat (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, noDupNat, removeNat_mem, hasNat_iff] | grind (splits := 20) [removeNat, noDupNat, removeNat_mem, hasNat_iff, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, noDupNat, removeNat_mem, hasNat_iff] | grind (splits := 20) [removeNat, noDupNat, removeNat_mem, hasNat_iff, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem step_ok (s : TrampState) (op : TrampOp) (h : ValidTramp s) : ValidTramp (stepTramp s op) := by
  simp only [ValidTramp] at h
  cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTramp]); (repeat' apply And.intro) <;> first | omega | grind [ValidTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or] | grind (splits := 20) [ValidTramp, Option.isSome, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or, cases TrampHook] | (simp_all; done) | (simp_all [Option.isSome]; grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])))
theorem run_ok (ops : List TrampOp) : ∀ s, ValidTramp s → ValidTramp (runTramp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (capIn : Nat) : ValidTramp (initTramp capIn) := by
  first | (simp [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done) | grind [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or] | (simp [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; omega)
theorem reach_ok (capIn : Nat) (ops : List TrampOp) : ValidTramp (runTramp (initTramp capIn) ops) := run_ok ops _ (init_ok capIn)
grind_pattern reach_ok => runTramp (initTramp capIn) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done) | grind [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or] | (simp [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; omega))
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · (simp_all [hasNat, noDupNat, removeNat, initTramp, allProgs, stepTramp, runTramp, ValidTramp, trampWitnessOps, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done)
  · ((try simp only [stepTramp]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTramp, stepTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
  · ((try simp only [stepTramp]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTramp, stepTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
  · ((try simp only [stepTramp]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTramp, stepTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
  · ((try simp only [stepTramp]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTramp, stepTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
  · ((try simp only [stepTramp]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTramp, stepTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]))
  · (with_reducible apply run_ok; first | (simp [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; done) | grind [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or] | (simp [ValidTramp, initTramp, hasNat, noDupNat, removeNat, allProgs, hasNat_iff, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDupNat_removeNat, removeNat_not, noDupNat_cat, hasNat_app_or]; omega))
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
