/-
  AutoPrize (autoprize.org), problem linux-block-zoned-wp-open-active-fsm
  Accepted 2026-12-30, proof id 59528, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ZonedState) (op : ZonedOp) (h : ValidZoned s) : ValidZoned (stepZoned s op) := by
  simp only [ValidZoned] at h
  cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidZoned]); (repeat' apply And.intro) <;> first | omega | grind [ValidZoned, zoneIsOpen, zoneIsActive, setCond] | grind (splits := 20) [ValidZoned, Option.isSome, zoneIsOpen, zoneIsActive, setCond, cases ZoneCond] | (simp_all; done) | (simp_all [Option.isSome]; grind [zoneIsOpen, zoneIsActive, setCond])))
theorem run_ok (ops : List ZonedOp) : ∀ s, ValidZoned s → ValidZoned (runZoned s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap maxOpen maxAct : Nat) : ValidZoned (initZoned cap maxOpen maxAct) := by
  first | (simp [ValidZoned, initZoned, zoneIsOpen, zoneIsActive, setCond]; done) | grind [ValidZoned, initZoned, zoneIsOpen, zoneIsActive, setCond] | (simp [ValidZoned, initZoned, zoneIsOpen, zoneIsActive, setCond]; omega)
theorem reach_ok (cap maxOpen maxAct : Nat) (ops : List ZonedOp) : ValidZoned (runZoned (initZoned cap maxOpen maxAct) ops) := run_ok ops _ (init_ok cap maxOpen maxAct)
grind_pattern reach_ok => runZoned (initZoned cap maxOpen maxAct) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidZoned, initZoned, zoneIsOpen, zoneIsActive, setCond]; done) | grind [ValidZoned, initZoned, zoneIsOpen, zoneIsActive, setCond] | (simp [ValidZoned, initZoned, zoneIsOpen, zoneIsActive, setCond]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [zoneIsOpen, zoneIsActive, setCond])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZoned]) <;> (repeat' split) <;> first | rfl | grind [zoneIsOpen, zoneIsActive, setCond]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runZoned, zoneIsOpen, zoneIsActive, setCond]
       | cons op t ih =>
         simp only [runZoned] at *
         have h1 := ih (stepZoned s op)
         cases op <;> simp only [stepZoned] at * <;> (repeat' split at *) <;> first | omega | grind [ValidZoned, zoneIsOpen, zoneIsActive, setCond])
  · grind [ValidZoned, stepZoned, zoneIsOpen, zoneIsActive, setCond]
  · grind [ValidZoned, stepZoned, zoneIsOpen, zoneIsActive, setCond]
  · grind [ValidZoned, stepZoned, zoneIsOpen, zoneIsActive, setCond]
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
