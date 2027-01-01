/-
  AutoPrize (autoprize.org), problem linux-arch-x86-cet-shstk-call-ret-cp-fsm
  Accepted 2026-12-30, proof id 59591, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : CetState) (op : CetOp) (h : ValidCet s) : ValidCet (stepCet s op) := by
  simp only [ValidCet] at h
  cases op <;> (try simp only [stepCet]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCet]); (repeat' apply And.intro) <;> first | omega | grind [ValidCet] | grind (splits := 20) [ValidCet, Option.isSome] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List CetOp) : ∀ s, ValidCet s → ValidCet (runCet s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCet, initCet]; done) | grind [ValidCet, initCet] | (simp [ValidCet, initCet]; omega))
  · grind [ValidCet, stepCet]
  · grind [ValidCet, stepCet]
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · grind [ValidCet, stepCet]
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · (simp_all [initCet, stepCet, runCet, ValidCet, cetWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
