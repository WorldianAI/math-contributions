/-
  AutoPrize (autoprize.org), problem linux-net-sch-plug-checkpoint-fsm
  Accepted 2026-12-30, proof id 59558, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPos_mem (l : List Nat) (e : Nat) (h : allPos l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem sumNat_append (l m : List Nat) : sumNat (l ++ m) = sumNat l + sumNat m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem allPos_append (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allPos_cat (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem sumNat_app_add  (l m : List Nat) : sumNat  (l ++ m) = sumNat  l + sumNat  m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem step_ok (s : PlugState) (op : PlugOp) (h : ValidPlug s) : ValidPlug (stepPlug s op) := by
  simp only [ValidPlug] at h
  cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPlug]); (repeat' apply And.intro) <;> first | omega | grind [ValidPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add] | grind (splits := 20) [ValidPlug, Option.isSome, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])))
theorem run_ok (ops : List PlugOp) : ∀ s, ValidPlug s → ValidPlug (runPlug s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limIn : Nat) : ValidPlug (initPlug limIn) := by
  first | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done) | grind [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add] | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; omega)
theorem reach_ok (limIn : Nat) (ops : List PlugOp) : ValidPlug (runPlug (initPlug limIn) ops) := run_ok ops _ (init_ok limIn)
grind_pattern reach_ok => runPlug (initPlug limIn) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done) | grind [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add] | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; omega))
  · (simp_all [sumNat, allPos, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done)
  · (simp_all [sumNat, allPos, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done)
  · (simp_all [sumNat, allPos, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done)
  · (simp_all [sumNat, allPos, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done)
  · rfl
  · rfl
  · rfl
  · rfl
  · (simp_all [sumNat, allPos, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done)
  · rfl
  · rfl
  · rfl
  · rfl
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]))
  · (with_reducible apply run_ok; first | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; done) | grind [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add] | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, sumNat_app_add]; omega))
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
