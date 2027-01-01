/-
  AutoPrize (autoprize.org), problem linux-block-blk-zoned-wplug-wp-cond-fsm
  Accepted 2026-12-30, proof id 59505, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ZoneState) (op : ZoneOp) (h : ValidZone s) : ValidZone (stepZone s op) := by
  simp only [ValidZone] at h
  cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidZone]); (repeat' apply And.intro) <;> first | omega | grind [ValidZone] | grind (splits := 20) [ValidZone, Option.isSome, cases ZoneCond] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List ZoneOp) : ∀ s, ValidZone s → ValidZone (runZone s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidZone (initZone cap) := by
  first | (simp [ValidZone, initZone]; done) | grind [ValidZone, initZone] | (simp [ValidZone, initZone]; omega)
theorem reach_ok (cap : Nat) (ops : List ZoneOp) : ValidZone (runZone (initZone cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runZone (initZone cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidZone, initZone]; done) | grind [ValidZone, initZone] | (simp [ValidZone, initZone]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZone]) <;> (repeat' split) <;> first | rfl | grind []))
  · grind [ValidZone, stepZone]
  · grind [ValidZone, stepZone]
  · grind [ValidZone, stepZone]
  · grind [ValidZone, stepZone]
  · grind [ValidZone, stepZone]
  · (simp_all [initZone, stepZone, runZone, ValidZone, zoneWitnessTrace]; done)
  · (simp_all [initZone, stepZone, runZone, ValidZone, zoneWitnessTrace]; done)
  · (simp_all [initZone, stepZone, runZone, ValidZone, zoneWitnessTrace]; done)
  · (simp_all [initZone, stepZone, runZone, ValidZone, zoneWitnessTrace]; done)
  · (simp_all [initZone, stepZone, runZone, ValidZone, zoneWitnessTrace]; done)
  · (simp_all [initZone, stepZone, runZone, ValidZone, zoneWitnessTrace]; done)
  · (simp_all [initZone, stepZone, runZone, ValidZone, zoneWitnessTrace]; done)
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
