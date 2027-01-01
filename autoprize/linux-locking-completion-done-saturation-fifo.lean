/-
  AutoPrize (autoprize.org), problem linux-locking-completion-done-saturation-fifo
  Accepted 2026-12-30, proof id 59461, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> grind [NoDupNat]
theorem step_ok (s : CompState) (op : CompOp) (h : ValidCompletion s) : ValidCompletion (stepComp s op) := by
  simp only [ValidCompletion] at h
  cases op <;> (try simp only [stepComp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCompletion]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidCompletion, NoDupNat, COMPLETION_ALL, NoDupNat_append] | grind (splits := 20) [ValidCompletion, Option.isSome, NoDupNat, COMPLETION_ALL, NoDupNat_append]))
theorem run_ok (ops : List CompOp) : ∀ s, ValidCompletion s → ValidCompletion (runComp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCompletion, initComp, NoDupNat, COMPLETION_ALL, NoDupNat_append]; done) | grind [ValidCompletion, initComp, NoDupNat, COMPLETION_ALL, NoDupNat_append] | (simp [ValidCompletion, initComp, NoDupNat, COMPLETION_ALL, NoDupNat_append]; omega))
  · rfl
  · rfl
  · rfl
  · rfl
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · (simp_all [NoDupNat, COMPLETION_ALL, initComp, stepComp, runComp, ValidCompletion, compWitnessTrace, NoDupNat_append]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
