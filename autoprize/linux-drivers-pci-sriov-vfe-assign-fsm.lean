/-
  AutoPrize (autoprize.org), problem linux-drivers-pci-sriov-vfe-assign-fsm
  Accepted 2026-12-30, proof id 59493, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasVf_iff (k : Nat) (l : List Nat) : hasVf k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasVf] | grind (splits := 20) [hasVf, Option.isSome]
theorem removeVf_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeVf k l) : x ∈ l := by
  induction l <;> first | grind [removeVf] | grind (splits := 20) [removeVf, Option.isSome]
theorem removeVf_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeVf k l).length + 1 = l.length := by
  induction l <;> first | grind [removeVf] | grind (splits := 20) [removeVf, Option.isSome]
theorem removeVf_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeVf k l = l := by
  induction l <;> first | grind [removeVf] | grind (splits := 20) [removeVf, Option.isSome]
theorem removeVf_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeVf k l := by
  induction l <;> first | grind [removeVf] | grind (splits := 20) [removeVf, Option.isSome]
theorem NoDupNat_removeVf (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeVf k l) := by
  induction l <;> first | grind [removeVf, NoDupNat, removeVf_mem, hasVf_iff] | grind (splits := 20) [removeVf, NoDupNat, removeVf_mem, hasVf_iff, Option.isSome]
theorem removeVf_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeVf k l := by
  induction l <;> first | grind [removeVf, NoDupNat, removeVf_mem, hasVf_iff] | grind (splits := 20) [removeVf, NoDupNat, removeVf_mem, hasVf_iff, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasVf_iff] | grind (splits := 20) [NoDupNat, hasVf_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasVf_iff] | grind (splits := 20) [NoDupNat, hasVf_iff, Option.isSome]
theorem AllVfsInRange_cat (k : Nat) (l m : List Nat) : AllVfsInRange k (l ++ m) ↔ AllVfsInRange k l ∧ AllVfsInRange k m := by
  induction l <;> first | grind [AllVfsInRange] | grind (splits := 20) [AllVfsInRange, Option.isSome]
theorem AllVfsInRange_removeVf_p (k : Nat) (q : Nat) (l : List Nat) (h : AllVfsInRange k l) : AllVfsInRange k (removeVf q l) := by
  induction l <;> first | grind [AllVfsInRange, removeVf] | grind (splits := 20) [AllVfsInRange, removeVf, Option.isSome]
theorem AllVfsInRange_mono (k j : Nat) (l : List Nat) (h : AllVfsInRange k l) (hj : k ≤ j) : AllVfsInRange j l := by
  induction l <;> first | grind [AllVfsInRange] | grind (splits := 20) [AllVfsInRange, Option.isSome]
theorem AllVfsInRange_lt (k : Nat) (l : List Nat) (e : Nat) (h : AllVfsInRange k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [AllVfsInRange] | grind (splits := 20) [AllVfsInRange, Option.isSome]
theorem hasVf_app_or (v : Nat) (l m : List Nat) : hasVf v (l ++ m) = (hasVf v l || hasVf v m) := by
  induction l <;> first | grind [hasVf] | grind (splits := 20) [hasVf, Option.isSome]
theorem step_ok (s : SriovState) (op : SriovOp) (h : ValidSriov s) : ValidSriov (stepSriov s op) := by
  simp only [ValidSriov] at h
  cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSriov]); (repeat' apply And.intro) <;> first | omega | grind [ValidSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or] | grind (splits := 20) [ValidSriov, Option.isSome, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or] | (simp_all; done) | (simp_all [Option.isSome]; grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])))
theorem run_ok (ops : List SriovOp) : ∀ s, ValidSriov s → ValidSriov (runSriov s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (tot : Nat) : ValidSriov (initSriov tot) := by
  first | (simp [ValidSriov, initSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done) | grind [ValidSriov, initSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or] | (simp [ValidSriov, initSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; omega)
theorem reach_ok (tot : Nat) (ops : List SriovOp) : ValidSriov (runSriov (initSriov tot) ops) := run_ok ops _ (init_ok tot)
grind_pattern reach_ok => runSriov (initSriov tot) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSriov, initSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done) | grind [ValidSriov, initSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or] | (simp [ValidSriov, initSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]))
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · (simp_all [hasVf, removeVf, AllVfsInRange, NoDupNat, initSriov, stepSriov, runSriov, ValidSriov, sriovWitnessTrace, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]; done)
  · grind [ValidSriov, stepSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]
  · grind [ValidSriov, stepSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]
  · grind [ValidSriov, stepSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]
  · grind [ValidSriov, stepSriov, hasVf, removeVf, AllVfsInRange, NoDupNat, hasVf_iff, removeVf_mem, removeVf_len, removeVf_len0, removeVf_memne, NoDupNat_removeVf, removeVf_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllVfsInRange_cat, AllVfsInRange_removeVf_p, AllVfsInRange_mono, AllVfsInRange_lt, hasVf_app_or]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
