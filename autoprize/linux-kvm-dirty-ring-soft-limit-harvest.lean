/-
  AutoPrize (autoprize.org), problem linux-kvm-dirty-ring-soft-limit-harvest
  Accepted 2026-12-30, proof id 59534, first solver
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
  cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDirtyRing]); (repeat' apply And.intro) <;> first | omega | grind [ValidDirtyRing] | grind (splits := 20) [ValidDirtyRing, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List DirtyRingOp) : ∀ s, ValidDirtyRing s → ValidDirtyRing (runDirtyRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rsize slimit : Nat) : ValidDirtyRing (initDirtyRing rsize slimit) := by
  first | (simp [ValidDirtyRing, initDirtyRing]; done) | grind [ValidDirtyRing, initDirtyRing] | (simp [ValidDirtyRing, initDirtyRing]; omega)
theorem reach_ok (rsize slimit : Nat) (ops : List DirtyRingOp) : ValidDirtyRing (runDirtyRing (initDirtyRing rsize slimit) ops) := run_ok ops _ (init_ok rsize slimit)
grind_pattern reach_ok => runDirtyRing (initDirtyRing rsize slimit) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDirtyRing, initDirtyRing]; done) | grind [ValidDirtyRing, initDirtyRing] | (simp [ValidDirtyRing, initDirtyRing]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDirtyRing]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
  · (simp_all [initDirtyRing, stepDirtyRing, runDirtyRing, ValidDirtyRing, dirtyRingWitnessTrace]; done)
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
