/-
  AutoPrize (autoprize.org), problem linux-sched-fair-cfs-bw-burst-throttle-refill
  Accepted 2026-12-31, proof id 60079, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto
theorem bwz (ops : List CfsBwOp) : ∀ s : CfsBwState, s.buffer ≤ s.burst → s.runtime + s.slice ≤ s.quota + s.burst → (runCfsBw s ops).buffer ≤ (runCfsBw s ops).burst ∧ (runCfsBw s ops).runtime + (runCfsBw s ops).slice ≤ (runCfsBw s ops).quota + (runCfsBw s ops).burst := by
  induction ops with
  | nil => intro s h1 h2; exact ⟨h1, h2⟩
  | cons o r ih => intro s h1 h2; have q : (stepCfsBw s o).buffer ≤ (stepCfsBw s o).burst ∧ (stepCfsBw s o).runtime + (stepCfsBw s o).slice ≤ (stepCfsBw s o).quota + (stepCfsBw s o).burst := by
                     cases o <;> simp only [stepCfsBw, calcBuffer] <;> (repeat' split) <;> simp_all <;> omega
                   exact ih _ q.1 q.2
--nohint bwz

theorem step_ok (s : CfsBwState) (op : CfsBwOp) (h : ValidCfsBw s) : ValidCfsBw (stepCfsBw s op) := by
  simp only [ValidCfsBw] at h
  cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCfsBw]); (repeat' apply And.intro) <;> first | omega | grind [ValidCfsBw, calcBuffer] | grind (splits := 20) [ValidCfsBw, Option.isSome, calcBuffer] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidCfsBw, calcBuffer]) | ((skip) <;> grind [ValidCfsBw, Option.isSome, calcBuffer]) | (simp_all [Option.isSome]; grind [calcBuffer]) | grind (splits := 25) (ematch := 10) [ValidCfsBw, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, calcBuffer]))
theorem run_ok (ops : List CfsBwOp) : ∀ s, ValidCfsBw s → ValidCfsBw (runCfsBw s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCfsBw, initCfsBw, calcBuffer]; done) | grind [ValidCfsBw, initCfsBw, calcBuffer] | (simp [ValidCfsBw, initCfsBw, calcBuffer]; omega))
  · rename_i q p b ops h1 h2
    exact (bwz ops _ (by simp [initCfsBw]) (by simp [initCfsBw])).1
  · rename_i q p b ops h1 h2
    exact (bwz ops _ (by simp [initCfsBw]) (by simp [initCfsBw])).2
  · (simp_all [initCfsBw, calcBuffer, stepCfsBw, runCfsBw, ValidCfsBw, cfsBwWitnessTrace]; done)
  · (simp_all [initCfsBw, calcBuffer, stepCfsBw, runCfsBw, ValidCfsBw, cfsBwWitnessTrace]; done)
  · (simp_all [initCfsBw, calcBuffer, stepCfsBw, runCfsBw, ValidCfsBw, cfsBwWitnessTrace]; done)
  · (simp_all [initCfsBw, calcBuffer, stepCfsBw, runCfsBw, ValidCfsBw, cfsBwWitnessTrace]; done)
  · grind [ValidCfsBw, stepCfsBw, calcBuffer]
  · grind [ValidCfsBw, stepCfsBw, calcBuffer]
  · grind [ValidCfsBw, stepCfsBw, calcBuffer]
  · rfl
  · rfl
  · (simp_all [initCfsBw, calcBuffer, stepCfsBw, runCfsBw, ValidCfsBw, cfsBwWitnessTrace]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcBuffer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [calcBuffer]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcBuffer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [calcBuffer]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcBuffer])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [calcBuffer]))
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
