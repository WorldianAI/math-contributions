/-
  AutoPrize (autoprize.org), problem linux-time-clockevents-broadcast-idle-clamp
  Accepted 2026-12-31, proof id 59927, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ClockEventState) (op : CeOp) (h : ValidCe s) : ValidCe (stepCe s op) := by
  simp only [ValidCe] at h
  cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCe]); (repeat' apply And.intro) <;> first | omega | grind [ValidCe, clampDelta] | grind (splits := 20) [ValidCe, Option.isSome, clampDelta, cases CeState] | (simp_all; done) | ((cases hq0 : s.state <;> cases hq1 : s.nextEventNs <;> cases hq2 : s.lastClampedDelta) <;> simp_all [Option.isSome] <;> grind [ValidCe, clampDelta, cases CeState]) | ((cases hq0 : s.state <;> cases hq1 : s.nextEventNs <;> cases hq2 : s.lastClampedDelta) <;> grind [ValidCe, Option.isSome, clampDelta, cases CeState]) | (simp_all [Option.isSome]; grind [clampDelta]) | grind (splits := 25) (ematch := 10) [ValidCe, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, clampDelta, cases CeState]))
theorem run_ok (ops : List CeOp) : ∀ s, ValidCe s → ValidCe (runCe s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCe, initCe, clampDelta]; done) | grind [ValidCe, initCe, clampDelta] | (simp [ValidCe, initCe, clampDelta]; omega))
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · grind [ValidCe, stepCe, clampDelta]
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (simp_all [clampDelta, initCe, stepCe, runCe, ValidCe, ceWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clampDelta])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | rfl | grind [clampDelta]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clampDelta])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | rfl | grind [clampDelta]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clampDelta])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | rfl | grind [clampDelta]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [clampDelta])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCe]) <;> (repeat' split) <;> first | rfl | grind [clampDelta]))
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
