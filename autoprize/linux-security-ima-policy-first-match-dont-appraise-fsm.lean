/-
  AutoPrize (autoprize.org), problem linux-security-ima-policy-first-match-dont-appraise-fsm
  Accepted 2026-12-30, proof id 59580, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : ImaPolicyState) (op : ImaPolicyOp) (h : ValidImaPolicy s) : ValidImaPolicy (stepImaPolicy s op) := by
  simp only [ValidImaPolicy] at h
  cases op <;> (try simp only [stepImaPolicy]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidImaPolicy]); (repeat' apply And.intro) <;> first | omega | grind [ValidImaPolicy, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit] | grind (splits := 20) [ValidImaPolicy, Option.isSome, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, cases ImaAction, cases ImaHook] | (simp_all; done) | (simp_all [Option.isSome]; grind [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit])))
theorem run_ok (ops : List ImaPolicyOp) : ∀ s, ValidImaPolicy s → ValidImaPolicy (runImaPolicy s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initRules : List ImaRule) : ValidImaPolicy (initImaPolicy initRules) := by
  first | (simp [ValidImaPolicy, initImaPolicy, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit]; done) | grind [ValidImaPolicy, initImaPolicy, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit] | (simp [ValidImaPolicy, initImaPolicy, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit]; omega)
theorem reach_ok (initRules : List ImaRule) (ops : List ImaPolicyOp) : ValidImaPolicy (runImaPolicy (initImaPolicy initRules) ops) := run_ok ops _ (init_ok initRules)
grind_pattern reach_ok => runImaPolicy (initImaPolicy initRules) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidImaPolicy, initImaPolicy, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit]; done) | grind [ValidImaPolicy, initImaPolicy, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit] | (simp [ValidImaPolicy, initImaPolicy, optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit]; omega))
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · (simp_all [optMatch, ruleMatches, evalMeasure, evalAppraise, evalAudit, initImaPolicy, stepImaPolicy, runImaPolicy, ValidImaPolicy, imaBaseRules, imaWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
