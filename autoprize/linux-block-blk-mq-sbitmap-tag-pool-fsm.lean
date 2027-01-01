/-
  AutoPrize (autoprize.org), problem linux-block-blk-mq-sbitmap-tag-pool-fsm
  Accepted 2026-12-30, proof id 59502, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem noDup_removeNat (k : Nat) (l : List Nat) (h : noDup l) : noDup (removeNat k l) := by
  induction l <;> first | grind [removeNat, noDup, removeNat_mem] | grind (splits := 20) [removeNat, noDup, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : noDup l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, noDup, removeNat_mem] | grind (splits := 20) [removeNat, noDup, removeNat_mem, Option.isSome]
theorem noDup_append (l : List Nat) (a : Nat) (h : noDup l) (h2 : a ∉ l) : noDup (l ++ [a]) := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_app (l : List Nat) (m : List Nat) (h : noDup (l ++ m)) : noDup l := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_cat (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem step_ok (s : BlkTagState) (op : BlkTagOp) (h : ValidBlkTag s) : ValidBlkTag (stepBlkTag s op) := by
  simp only [ValidBlkTag] at h
  cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBlkTag]); (repeat' apply And.intro) <;> first | omega | grind [ValidBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat] | grind (splits := 20) [ValidBlkTag, Option.isSome, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat] | (simp_all; done) | (simp_all [Option.isSome]; grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])))
theorem run_ok (ops : List BlkTagOp) : ∀ s, ValidBlkTag s → ValidBlkTag (runBlkTag s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (nrTags nrRes batch : Nat) : ValidBlkTag (initBlkTag nrTags nrRes batch) := by
  first | (simp [ValidBlkTag, initBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]; done) | grind [ValidBlkTag, initBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat] | (simp [ValidBlkTag, initBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]; omega)
theorem reach_ok (nrTags nrRes batch : Nat) (ops : List BlkTagOp) : ValidBlkTag (runBlkTag (initBlkTag nrTags nrRes batch) ops) := run_ok ops _ (init_ok nrTags nrRes batch)
grind_pattern reach_ok => runBlkTag (initBlkTag nrTags nrRes batch) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBlkTag, initBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]; done) | grind [ValidBlkTag, initBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat] | (simp [ValidBlkTag, initBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkTag]) <;> (repeat' split) <;> first | rfl | grind [noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]))
  · (simp_all [noDup, removeNat, initBlkTag, applyWakeOnFree, stepBlkTag, runBlkTag, ValidBlkTag, blkTagWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]; done)
  · (simp_all [noDup, removeNat, initBlkTag, applyWakeOnFree, stepBlkTag, runBlkTag, ValidBlkTag, blkTagWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]; done)
  · grind [ValidBlkTag, stepBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]
  · grind [ValidBlkTag, stepBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]
  · grind [ValidBlkTag, stepBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]
  · grind [ValidBlkTag, stepBlkTag, noDup, removeNat, applyWakeOnFree, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, noDup_removeNat, removeNat_not, noDup_append, noDup_app, noDup_cat]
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
