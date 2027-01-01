/-
  AutoPrize (autoprize.org), problem linux-drivers-dm-thin-pool-mode-alloc-fsm
  Accepted 2026-12-30, proof id 59616, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : ThinPoolState) (op : ThinPoolOp) (h : ValidThinPool s) : ValidThinPool (stepThinPool s op) := by
  simp only [ValidThinPool] at h
  cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidThinPool]); (repeat' apply And.intro) <;> first | omega | grind [ValidThinPool] | grind (splits := 20) [ValidThinPool, Option.isSome, cases PoolMode] | (simp_all; done) | ((cases hq0 : s.mode) <;> simp_all [Option.isSome] <;> grind [ValidThinPool, cases PoolMode]) | ((cases hq0 : s.mode) <;> grind [ValidThinPool, Option.isSome, cases PoolMode]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidThinPool, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases PoolMode]))
theorem run_ok (ops : List ThinPoolOp) : ∀ s, ValidThinPool s → ValidThinPool (runThinPool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap lwm : Nat) : ValidThinPool (initThinPool cap lwm) := by
  first | (simp [ValidThinPool, initThinPool]; done) | grind [ValidThinPool, initThinPool] | (simp [ValidThinPool, initThinPool]; omega)
theorem reach_ok (cap lwm : Nat) (ops : List ThinPoolOp) : ValidThinPool (runThinPool (initThinPool cap lwm) ops) := run_ok ops _ (init_ok cap lwm)
grind_pattern reach_ok => runThinPool (initThinPool cap lwm) ops

theorem az8s (sz : ThinPoolState) (op : ThinPoolOp) (h : (sz.mode = PoolMode.pmReadOnly)) : (((stepThinPool sz op).mode = PoolMode.pmReadOnly)) ∧ ((stepThinPool sz op).mode = PoolMode.pmReadOnly) := by
  cases op <;> simp only [stepThinPool] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
theorem az8 (opsz : List ThinPoolOp) : ∀ sz : ThinPoolState, ((sz.mode = PoolMode.pmReadOnly)) → (runThinPool sz opsz).mode = PoolMode.pmReadOnly := by
  induction opsz with
  | nil => intro sz h; simp only [runThinPool] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz h
    have h1 := az8s  sz op h
    have h2 := ih (stepThinPool sz op) h1.1
    have h3 := h1.2
    simp only [runThinPool] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az8s
--nohint az8

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidThinPool, initThinPool]; done) | grind [ValidThinPool, initThinPool] | (simp [ValidThinPool, initThinPool]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepThinPool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runThinPool]
       | cons op t ih =>
         simp only [runThinPool] at *
         have h1 := ih (stepThinPool s op)
         cases op <;> simp only [stepThinPool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidThinPool])
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · (simp_all [initThinPool, stepThinPool, runThinPool, ValidThinPool, thinPoolWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
