/-
  AutoPrize (autoprize.org), problem linux-rseq-ip-range-abort-commit-atomicity
  Accepted 2026-12-30, proof id 59570, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RseqState) (op : RseqOp) (h : ValidRseq s) : ValidRseq (stepRseq s op) := by
  simp only [ValidRseq] at h
  cases op <;> (try simp only [stepRseq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRseq]); (repeat' apply And.intro) <;> first | omega | grind [ValidRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs] | grind (splits := 20) [ValidRseq, Option.isSome, inCsRange, validCsDesc, demoValidCs, demoBadCs, cases RseqEvent] | (simp_all; done) | (simp_all [Option.isSome]; grind [inCsRange, validCsDesc, demoValidCs, demoBadCs])))
theorem run_ok (ops : List RseqOp) : ∀ s, ValidRseq s → ValidRseq (runRseq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRseq (initRseq ) := by
  first | (simp [ValidRseq, initRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]; done) | grind [ValidRseq, initRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs] | (simp [ValidRseq, initRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]; omega)
theorem reach_ok  (ops : List RseqOp) : ValidRseq (runRseq (initRseq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRseq (initRseq ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRseq, initRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]; done) | grind [ValidRseq, initRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs] | (simp [ValidRseq, initRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]; omega))
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · ((try simp only [stepRseq]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidRseq, stepRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs])
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · grind [ValidRseq, stepRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]
  · grind [ValidRseq, stepRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]
  · grind [ValidRseq, stepRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · (simp_all [inCsRange, validCsDesc, initRseq, stepRseq, runRseq, ValidRseq, demoValidCs, demoBadCs, rseqWitnessTrace]; done)
  · grind [ValidRseq, stepRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]
  · grind [ValidRseq, stepRseq, inCsRange, validCsDesc, demoValidCs, demoBadCs]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
