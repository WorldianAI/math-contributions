/-
  AutoPrize (autoprize.org), problem linux-iouring-zcrx-ifq-refill-fsm
  Accepted 2026-12-30, proof id 59485, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ZcrxState) (op : ZcrxOp) (h : ValidZcrx s) : ValidZcrx (stepZcrx s op) := by
  simp only [ValidZcrx] at h
  cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidZcrx]); (repeat' apply And.intro) <;> first | omega | grind [ValidZcrx] | grind (splits := 20) [ValidZcrx, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List ZcrxOp) : ∀ s, ValidZcrx s → ValidZcrx (runZcrx s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n c : Nat) : ValidZcrx (initZcrx n c) := by
  first | (simp [ValidZcrx, initZcrx]; done) | grind [ValidZcrx, initZcrx] | (simp [ValidZcrx, initZcrx]; omega)
theorem reach_ok (n c : Nat) (ops : List ZcrxOp) : ValidZcrx (runZcrx (initZcrx n c) ops) := run_ok ops _ (init_ok n c)
grind_pattern reach_ok => runZcrx (initZcrx n c) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidZcrx, initZcrx]; done) | grind [ValidZcrx, initZcrx] | (simp [ValidZcrx, initZcrx]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runZcrx]; done)
       | cons op t ih =>
         simp only [runZcrx] at *
         apply ih <;> (cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidZcrx, Option.isSome]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZcrx]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initZcrx, stepZcrx, runZcrx, ValidZcrx, zcrxWitnessTrace]; done)
  · (simp_all [initZcrx, stepZcrx, runZcrx, ValidZcrx, zcrxWitnessTrace]; done)
  · (simp_all [initZcrx, stepZcrx, runZcrx, ValidZcrx, zcrxWitnessTrace]; done)
  · (simp_all [initZcrx, stepZcrx, runZcrx, ValidZcrx, zcrxWitnessTrace]; done)
  · (simp_all [initZcrx, stepZcrx, runZcrx, ValidZcrx, zcrxWitnessTrace]; done)
  · grind [ValidZcrx, stepZcrx]
  · grind [ValidZcrx, stepZcrx]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
