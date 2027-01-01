/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-dirty-ring-softlimit-fsm
  Accepted 2026-12-30, proof id 59458, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : DirtyRingState) (op : DirtyRingOp) (h : ValidDirtyRing s) : ValidDirtyRing (stepDirtyRing s op) := by
  simp only [ValidDirtyRing] at h
  cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDirtyRing]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidDirtyRing, reservedHeadroom, dirtyOccupancy] | grind (splits := 20) [ValidDirtyRing, Option.isSome, reservedHeadroom, dirtyOccupancy]))
theorem run_ok (ops : List DirtyRingOp) : ∀ s, ValidDirtyRing s → ValidDirtyRing (runDirtyRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDirtyRing, initDirtyRing, reservedHeadroom, dirtyOccupancy]; done) | grind [ValidDirtyRing, initDirtyRing, reservedHeadroom, dirtyOccupancy] | (simp [ValidDirtyRing, initDirtyRing, reservedHeadroom, dirtyOccupancy]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [reservedHeadroom, dirtyOccupancy])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind [reservedHeadroom, dirtyOccupancy]))
  · (simp_all [reservedHeadroom, dirtyOccupancy, initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [reservedHeadroom, dirtyOccupancy, initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · grind [ValidDirtyRing, stepDirtyRing, reservedHeadroom, dirtyOccupancy]
  · grind [ValidDirtyRing, stepDirtyRing, reservedHeadroom, dirtyOccupancy]
  · grind [ValidDirtyRing, stepDirtyRing, reservedHeadroom, dirtyOccupancy]
  · grind [ValidDirtyRing, stepDirtyRing, reservedHeadroom, dirtyOccupancy]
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
