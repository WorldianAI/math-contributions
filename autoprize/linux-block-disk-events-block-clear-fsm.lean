/-
  AutoPrize (autoprize.org), problem linux-block-disk-events-block-clear-fsm
  Accepted 2026-12-30, proof id 59487, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem ms_refl (a : Nat) : MaskSubset a a := by simp [MaskSubset]
theorem ms_trans (a b c : Nat) (h : MaskSubset a b) (h2 : MaskSubset b c) : MaskSubset a c := by
  unfold MaskSubset at *; rw [← h, Nat.and_assoc, h2]
theorem ms_or (a b : Nat) : MaskSubset a (a ||| b) := by
  unfold MaskSubset; apply Nat.eq_of_testBit_eq; intro i; simp; cases a.testBit i <;> simp
theorem del_mono (ops : List DiskEventsOp) : ∀ s, MaskSubset s.deliveredMask (runDiskEvents s ops).deliveredMask := by
  induction ops with
  | nil => intro s; exact ms_refl _
  | cons a t ih =>
    intro s; refine ms_trans _ _ _ ?_ (ih _)
    cases a <;> simp only [stepDiskEvents] <;> (repeat' split) <;> first | exact ms_refl _ | exact ms_or _ _
--nohint ms_refl
--nohint ms_trans
--nohint ms_or
--nohint del_mono

theorem step_ok (s : DiskEventsState) (op : DiskEventsOp) (h : ValidDiskEvents s) : ValidDiskEvents (stepDiskEvents s op) := by
  simp only [ValidDiskEvents] at h
  cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDiskEvents]); (repeat' apply And.intro) <;> first | omega | grind [ValidDiskEvents, clearBits, MaskSubset] | grind (splits := 20) [ValidDiskEvents, Option.isSome, clearBits, MaskSubset] | (simp_all; done) | (simp_all [Option.isSome]; grind [clearBits, MaskSubset])))
theorem run_ok (ops : List DiskEventsOp) : ∀ s, ValidDiskEvents s → ValidDiskEvents (runDiskEvents s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (sm : Nat) : ValidDiskEvents (initDiskEvents sm) := by
  first | (simp [ValidDiskEvents, initDiskEvents, clearBits, MaskSubset]; done) | grind [ValidDiskEvents, initDiskEvents, clearBits, MaskSubset] | (simp [ValidDiskEvents, initDiskEvents, clearBits, MaskSubset]; omega)
theorem reach_ok (sm : Nat) (ops : List DiskEventsOp) : ValidDiskEvents (runDiskEvents (initDiskEvents sm) ops) := run_ok ops _ (init_ok sm)
grind_pattern reach_ok => runDiskEvents (initDiskEvents sm) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDiskEvents, initDiskEvents, clearBits, MaskSubset]; done) | grind [ValidDiskEvents, initDiskEvents, clearBits, MaskSubset] | (simp [ValidDiskEvents, initDiskEvents, clearBits, MaskSubset]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset]))
  · exact del_mono _ _
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clearBits, MaskSubset])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDiskEvents]) <;> (repeat' split) <;> first | rfl | grind [clearBits, MaskSubset]))
  · grind [ValidDiskEvents, stepDiskEvents, clearBits, MaskSubset]
  · grind [ValidDiskEvents, stepDiskEvents, clearBits, MaskSubset]
  · grind [ValidDiskEvents, stepDiskEvents, clearBits, MaskSubset]
  · (simp_all [clearBits, MaskSubset, initDiskEvents, stepDiskEvents, runDiskEvents, ValidDiskEvents, diskEventsWitnessTrace]; done)
  · (simp_all [clearBits, MaskSubset, initDiskEvents, stepDiskEvents, runDiskEvents, ValidDiskEvents, diskEventsWitnessTrace]; done)
  · grind [ValidDiskEvents, stepDiskEvents, clearBits, MaskSubset]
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
