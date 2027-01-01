/-
  AutoPrize (autoprize.org), problem linux-kvm-eventfd-irqfd-resampler-eoi-fsm
  Accepted 2026-12-30, proof id 59535, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : IrqfdState) (op : IrqfdOp) (h : ValidIrqfd s) : ValidIrqfd (stepIrqfd s op) := by
  simp only [ValidIrqfd] at h
  cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIrqfd]); (repeat' apply And.intro) <;> first | omega | grind [ValidIrqfd] | grind (splits := 20) [ValidIrqfd, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List IrqfdOp) : ∀ s, ValidIrqfd s → ValidIrqfd (runIrqfd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidIrqfd (initIrqfd cap) := by
  first | (simp [ValidIrqfd, initIrqfd]; done) | grind [ValidIrqfd, initIrqfd] | (simp [ValidIrqfd, initIrqfd]; omega)
theorem reach_ok (cap : Nat) (ops : List IrqfdOp) : ValidIrqfd (runIrqfd (initIrqfd cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runIrqfd (initIrqfd cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrqfd, initIrqfd]; done) | grind [ValidIrqfd, initIrqfd] | (simp [ValidIrqfd, initIrqfd]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqfd]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runIrqfd]
       | cons op t ih =>
         simp only [runIrqfd] at *
         have h1 := ih (stepIrqfd s op)
         cases op <;> simp only [stepIrqfd] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIrqfd])
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
  · (simp_all [initIrqfd, stepIrqfd, runIrqfd, ValidIrqfd, irqfdWitnessTrace]; done)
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
  · decide +kernel
