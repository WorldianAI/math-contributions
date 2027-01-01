/-
  AutoPrize (autoprize.org), problem linux-arch-riscv-vector-srvs-prctl-fsm
  Accepted 2026-12-30, proof id 59482, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RiscvVecState) (op : RiscvVecOp) (h : ValidRiscvVec s) : ValidRiscvVec (stepRiscvVec s op) := by
  simp only [ValidRiscvVec] at h
  cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRiscvVec]); (repeat' apply And.intro) <;> first | omega | grind [ValidRiscvVec] | grind (splits := 20) [ValidRiscvVec, Option.isSome, cases SrVs] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List RiscvVecOp) : ∀ s, ValidRiscvVec s → ValidRiscvVec (runRiscvVec s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initEn : Bool) : ValidRiscvVec (initRiscvVec initEn) := by
  first | (simp [ValidRiscvVec, initRiscvVec]; done) | grind [ValidRiscvVec, initRiscvVec] | (simp [ValidRiscvVec, initRiscvVec]; omega)
theorem reach_ok (initEn : Bool) (ops : List RiscvVecOp) : ValidRiscvVec (runRiscvVec (initRiscvVec initEn) ops) := run_ok ops _ (init_ok initEn)
grind_pattern reach_ok => runRiscvVec (initRiscvVec initEn) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRiscvVec, initRiscvVec]; done) | grind [ValidRiscvVec, initRiscvVec] | (simp [ValidRiscvVec, initRiscvVec]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runRiscvVec]; done)
       | cons op t ih =>
         simp only [runRiscvVec] at *
         apply ih <;> (cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidRiscvVec, Option.isSome]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRiscvVec]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initRiscvVec, stepRiscvVec, runRiscvVec, ValidRiscvVec, riscvVecWitnessTrace]; done)
  · (simp_all [initRiscvVec, stepRiscvVec, runRiscvVec, ValidRiscvVec, riscvVecWitnessTrace]; done)
  · (simp_all [initRiscvVec, stepRiscvVec, runRiscvVec, ValidRiscvVec, riscvVecWitnessTrace]; done)
  · (simp_all [initRiscvVec, stepRiscvVec, runRiscvVec, ValidRiscvVec, riscvVecWitnessTrace]; done)
  · (simp_all [initRiscvVec, stepRiscvVec, runRiscvVec, ValidRiscvVec, riscvVecWitnessTrace]; done)
  · (simp_all [initRiscvVec, stepRiscvVec, runRiscvVec, ValidRiscvVec, riscvVecWitnessTrace]; done)
  · (simp_all [initRiscvVec, stepRiscvVec, runRiscvVec, ValidRiscvVec, riscvVecWitnessTrace]; done)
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
