/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-vfio-noncoherent-dma-fsm
  Accepted 2026-12-30, proof id 59495, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDev_mem (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : e ∈ l ∧ e.devId = k := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_none (k : Nat) (l : List VfioDev) (h : findDev k l = none) : ∀ e ∈ l, e.devId ≠ k := by
  induction l <;> first | grind [findDev] | grind (splits := 20) [findDev, Option.isSome]
theorem findDev_isNone (k : Nat) (l : List VfioDev) (h : (findDev k l).isSome = false) : findDev k l = none := by
  induction l <;> first | grind [findDev, Option.isSome] | grind (splits := 20) [findDev, Option.isSome, Option.isSome]
theorem findDev_uniq (l : List VfioDev) (e : VfioDev) (hn : NoDupDevId l) (h : e ∈ l) : findDev e.devId l = some e := by
  induction l <;> first | grind [findDev, NoDupDevId] | grind (splits := 20) [findDev, NoDupDevId, Option.isSome]
theorem countNoncoherent_findDev_le (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : ((if e.dmaCoherent then 0 else 1)) ≤ countNoncoherent l := by
  induction l <;> first | grind [findDev, countNoncoherent] | grind (splits := 20) [findDev, countNoncoherent, Option.isSome]
theorem countNoncoherent_removeDev (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : countNoncoherent (removeDev k l) + ((if e.dmaCoherent then 0 else 1)) = countNoncoherent l := by
  induction l <;> first | grind [findDev, removeDev, countNoncoherent] | grind (splits := 20) [findDev, removeDev, countNoncoherent, Option.isSome]
theorem removeDev_len (k : Nat) (l : List VfioDev) (e : VfioDev) (h : findDev k l = some e) : (removeDev k l).length + 1 = l.length := by
  induction l <;> first | grind [findDev, removeDev] | grind (splits := 20) [findDev, removeDev, Option.isSome]
theorem removeDev_mem (k : Nat) (l : List VfioDev) (x : VfioDev) (h : x ∈ removeDev k l) : x ∈ l := by
  induction l <;> first | grind [removeDev] | grind (splits := 20) [removeDev, Option.isSome]
theorem NoDupDevId_removeDev (k : Nat) (l : List VfioDev) (h : NoDupDevId l) : NoDupDevId (removeDev k l) := by
  induction l <;> first | grind [removeDev, NoDupDevId, removeDev_mem] | grind (splits := 20) [removeDev, NoDupDevId, removeDev_mem, Option.isSome]
theorem removeDev_ne (k : Nat) (l : List VfioDev) (x : VfioDev) (hn : NoDupDevId l) (h : x ∈ removeDev k l) : x.devId ≠ k := by
  induction l <;> first | grind [removeDev, NoDupDevId, removeDev_mem] | grind (splits := 20) [removeDev, NoDupDevId, removeDev_mem, Option.isSome]
theorem countNoncoherent_append (l m : List VfioDev) : countNoncoherent (l ++ m) = countNoncoherent l + countNoncoherent m := by
  induction l <;> first | grind [countNoncoherent] | grind (splits := 20) [countNoncoherent, Option.isSome]
theorem NoDupDevId_append (l : List VfioDev) (a : VfioDev) (h : NoDupDevId l) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : NoDupDevId (l ++ [a]) := by
  induction l <;> first | grind [NoDupDevId] | grind (splits := 20) [NoDupDevId, Option.isSome]
theorem NoDupDevId_cat_devId (l m : List VfioDev) : NoDupDevId (l ++ m) ↔ NoDupDevId l ∧ NoDupDevId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.devId ≠ y.devId := by
  induction l <;> first | grind [NoDupDevId] | grind (splits := 20) [NoDupDevId, Option.isSome]
theorem countNoncoherent_app_add  (l m : List VfioDev) : countNoncoherent  (l ++ m) = countNoncoherent  l + countNoncoherent  m := by
  induction l <;> first | grind [countNoncoherent] | grind (splits := 20) [countNoncoherent, Option.isSome]
theorem step_ok (s : KvmVfioState) (op : KvmVfioOp) (h : ValidKvmVfio s) : ValidKvmVfio (stepKvmVfio s op) := by
  simp only [ValidKvmVfio] at h
  cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKvmVfio]); (repeat' apply And.intro) <;> first | omega | grind [ValidKvmVfio, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add] | grind (splits := 20) [ValidKvmVfio, Option.isSome, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add])))
theorem run_ok (ops : List KvmVfioOp) : ∀ s, ValidKvmVfio s → ValidKvmVfio (runKvmVfio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKvmVfio (initKvmVfio ) := by
  first | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done) | grind [ValidKvmVfio, initKvmVfio, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add] | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; omega)
theorem reach_ok  (ops : List KvmVfioOp) : ValidKvmVfio (runKvmVfio (initKvmVfio ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKvmVfio (initKvmVfio ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done) | grind [ValidKvmVfio, initKvmVfio, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add] | (simp [ValidKvmVfio, initKvmVfio, findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKvmVfio]) <;> (repeat' split) <;> first | rfl | grind [findDev, removeDev, countNoncoherent, NoDupDevId, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]))
  · (simp_all [findDev, removeDev, countNoncoherent, NoDupDevId, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done)
  · (simp_all [findDev, removeDev, countNoncoherent, NoDupDevId, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done)
  · (simp_all [findDev, removeDev, countNoncoherent, NoDupDevId, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done)
  · (simp_all [findDev, removeDev, countNoncoherent, NoDupDevId, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done)
  · (simp_all [findDev, removeDev, countNoncoherent, NoDupDevId, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done)
  · (simp_all [findDev, removeDev, countNoncoherent, NoDupDevId, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done)
  · (simp_all [findDev, removeDev, countNoncoherent, NoDupDevId, initKvmVfio, stepKvmVfio, runKvmVfio, ValidKvmVfio, kvmVfioWitnessTrace, findDev_mem, findDev_none, findDev_isNone, findDev_uniq, countNoncoherent_findDev_le, countNoncoherent_removeDev, removeDev_len, removeDev_mem, NoDupDevId_removeDev, removeDev_ne, countNoncoherent_append, NoDupDevId_append, NoDupDevId_cat_devId, countNoncoherent_app_add]; done)
  · rfl
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
