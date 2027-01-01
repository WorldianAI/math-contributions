/-
  AutoPrize (autoprize.org), problem linux-drivers-pciehp-slot-power-ctrl-fsm
  Accepted 2026-12-30, proof id 59538, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : PciehpState) (op : PciehpOp) (h : ValidPciehp s) : ValidPciehp (stepPciehp s op) := by
  simp only [ValidPciehp] at h
  cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPciehp]); (repeat' apply And.intro) <;> first | omega | grind [ValidPciehp] | grind (splits := 20) [ValidPciehp, Option.isSome, cases SlotState] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List PciehpOp) : ∀ s, ValidPciehp s → ValidPciehp (runPciehp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPciehp (initPciehp ) := by
  first | (simp [ValidPciehp, initPciehp]; done) | grind [ValidPciehp, initPciehp] | (simp [ValidPciehp, initPciehp]; omega)
theorem reach_ok  (ops : List PciehpOp) : ValidPciehp (runPciehp (initPciehp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPciehp (initPciehp ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPciehp, initPciehp]; done) | grind [ValidPciehp, initPciehp] | (simp [ValidPciehp, initPciehp]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPciehp]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initPciehp, stepPciehp, runPciehp, ValidPciehp, pciehpWitnessTrace]; done)
  · (simp_all [initPciehp, stepPciehp, runPciehp, ValidPciehp, pciehpWitnessTrace]; done)
  · (simp_all [initPciehp, stepPciehp, runPciehp, ValidPciehp, pciehpWitnessTrace]; done)
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
  · grind [ValidPciehp, stepPciehp]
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
