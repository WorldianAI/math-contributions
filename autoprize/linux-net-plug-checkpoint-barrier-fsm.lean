/-
  AutoPrize (autoprize.org), problem linux-net-plug-checkpoint-barrier-fsm
  Accepted 2026-12-30, proof id 59477, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPos_mem (l : List Nat) (e : Nat) (h : allPos l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> grind [allPos]
theorem sumNat_append (l m : List Nat) : sumNat (l ++ m) = sumNat l + sumNat m := by
  induction l <;> grind [sumNat]
theorem allPos_append (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> grind [allPos]
theorem step_ok (s : PlugState) (op : PlugOp) (h : ValidPlug s) : ValidPlug (stepPlug s op) := by
  simp only [ValidPlug] at h
  cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPlug]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append] | grind (splits := 20) [ValidPlug, Option.isSome, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
theorem run_ok (ops : List PlugOp) : ∀ s, ValidPlug s → ValidPlug (runPlug s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]; done) | grind [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append] | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]; omega))
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · grind [ValidPlug, stepPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]
  · (simp_all [sumNat, allPos, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessOps, allPos_mem, sumNat_append, allPos_append]; done)
  · rfl
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> first | rfl | grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append]))
  · (with_reducible apply run_ok; first | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]; done) | grind [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append] | (simp [ValidPlug, initPlug, sumNat, allPos, allPos_mem, sumNat_append, allPos_append]; omega))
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
