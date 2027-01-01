/-
  AutoPrize (autoprize.org), problem linux-iouring-kbuf-pbuf-ring-fsm
  Accepted 2026-12-30, proof id 59521, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeId k l = l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeId k l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem NoDupNat_removeId (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeId k l) := by
  induction l <;> first | grind [removeId, NoDupNat, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, NoDupNat, removeId_mem, hasId_iff, Option.isSome]
theorem removeId_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeId k l := by
  induction l <;> first | grind [removeId, NoDupNat, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, NoDupNat, removeId_mem, hasId_iff, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasId_iff] | grind (splits := 20) [NoDupNat, hasId_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasId_iff] | grind (splits := 20) [NoDupNat, hasId_iff, Option.isSome]
theorem hasId_app_or (id : Nat) (l m : List Nat) : hasId id (l ++ m) = (hasId id l || hasId id m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem step_ok (s : KbufState) (op : KbufOp) (h : ValidKbuf s) : ValidKbuf (stepKbuf s op) := by
  simp only [ValidKbuf] at h
  cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKbuf]); (repeat' apply And.intro) <;> first | omega | grind [ValidKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or] | grind (splits := 20) [ValidKbuf, Option.isSome, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or] | (simp_all; done) | (simp_all [Option.isSome]; grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])))
theorem run_ok (ops : List KbufOp) : ∀ s, ValidKbuf s → ValidKbuf (runKbuf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKbuf (initKbuf ) := by
  first | (simp [ValidKbuf, initKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done) | grind [ValidKbuf, initKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or] | (simp [ValidKbuf, initKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; omega)
theorem reach_ok  (ops : List KbufOp) : ValidKbuf (runKbuf (initKbuf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKbuf (initKbuf ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKbuf, initKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done) | grind [ValidKbuf, initKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or] | (simp [ValidKbuf, initKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKbuf]) <;> (repeat' split) <;> first | rfl | grind [hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]))
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
  · grind [ValidKbuf, stepKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]
  · grind [ValidKbuf, stepKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]
  · grind [ValidKbuf, stepKbuf, hasId, removeId, NoDupNat, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
  · (simp_all [hasId, removeId, NoDupNat, initKbuf, stepKbuf, runKbuf, ValidKbuf, kbufWitnessTrace, hasId_iff, removeId_mem, removeId_len, removeId_len0, removeId_memne, NoDupNat_removeId, removeId_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasId_app_or]; done)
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
