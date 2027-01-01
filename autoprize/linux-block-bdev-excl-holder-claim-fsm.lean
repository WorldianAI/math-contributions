/-
  AutoPrize (autoprize.org), problem linux-block-bdev-excl-holder-claim-fsm
  Accepted 2026-12-30, proof id 59601, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : BdevState) (op : BdevOp) (h : ValidBdev s) : ValidBdev (stepBdev s op) := by
  simp only [ValidBdev] at h
  cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBdev]); (repeat' apply And.intro) <;> first | omega | grind [ValidBdev] | grind (splits := 20) [ValidBdev, Option.isSome] | (simp_all; done) | ((cases hq0 : s.holder <;> cases hq1 : s.claiming) <;> simp_all [Option.isSome] <;> grind [ValidBdev]) | ((cases hq0 : s.holder <;> cases hq1 : s.claiming) <;> grind [ValidBdev, Option.isSome]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidBdev, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome]))
theorem run_ok (ops : List BdevOp) : ∀ s, ValidBdev s → ValidBdev (runBdev s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBdev (initBdev ) := by
  first | (simp [ValidBdev, initBdev]; done) | grind [ValidBdev, initBdev] | (simp [ValidBdev, initBdev]; omega)
theorem reach_ok  (ops : List BdevOp) : ValidBdev (runBdev (initBdev ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBdev (initBdev ) ops

theorem az1s (sz : BdevState) (op : BdevOp) (h : (sz.dead = true)) : (((stepBdev sz op).dead = true)) ∧ ((stepBdev sz op).dead = true) := by
  cases op <;> simp only [stepBdev] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
theorem az1 (opsz : List BdevOp) : ∀ sz : BdevState, ((sz.dead = true)) → (runBdev sz opsz).dead = true := by
  induction opsz with
  | nil => intro sz h; simp only [runBdev] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz h
    have h1 := az1s  sz op h
    have h2 := ih (stepBdev sz op) h1.1
    have h3 := h1.2
    simp only [runBdev] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az1s
--nohint az1

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBdev, initBdev]; done) | grind [ValidBdev, initBdev] | (simp [ValidBdev, initBdev]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runBdev]
       | cons op t ih =>
         simp only [runBdev] at *
         have h1 := ih (stepBdev s op)
         cases op <;> simp only [stepBdev] at * <;> (repeat' split at *) <;> first | omega | grind [ValidBdev])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBdev]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
  · (simp_all [initBdev, stepBdev, runBdev, ValidBdev, bdevWitnessTrace]; done)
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
