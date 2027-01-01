/-
  AutoPrize (autoprize.org), problem linux-drivers-spi-pump-cs-buslock-wordsplit-fsm
  Accepted 2026-12-30, proof id 59573, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumQueueBytes_append (l m : List SpiMsg) : sumQueueBytes (l ++ m) = sumQueueBytes l + sumQueueBytes m := by
  induction l <;> first | grind [sumQueueBytes] | grind (splits := 20) [sumQueueBytes, Option.isSome]
theorem sumQueueBytes_app_add  (l m : List SpiMsg) : sumQueueBytes  (l ++ m) = sumQueueBytes  l + sumQueueBytes  m := by
  induction l <;> first | grind [sumQueueBytes] | grind (splits := 20) [sumQueueBytes, Option.isSome]
theorem step_ok (s : SpiCtrlState) (op : SpiOp) (h : ValidSpiCtrl s) : ValidSpiCtrl (stepSpi s op) := by
  simp only [ValidSpiCtrl] at h
  cases op <;> (try simp only [stepSpi]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSpiCtrl]); (repeat' apply And.intro) <;> first | omega | grind [ValidSpiCtrl, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add] | grind (splits := 20) [ValidSpiCtrl, Option.isSome, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add])))
theorem run_ok (ops : List SpiOp) : ∀ s, ValidSpiCtrl s → ValidSpiCtrl (runSpi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSpiCtrl (initSpi ) := by
  first | (simp [ValidSpiCtrl, initSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]; done) | grind [ValidSpiCtrl, initSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add] | (simp [ValidSpiCtrl, initSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]; omega)
theorem reach_ok  (ops : List SpiOp) : ValidSpiCtrl (runSpi (initSpi ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSpi (initSpi ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSpiCtrl, initSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]; done) | grind [ValidSpiCtrl, initSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add] | (simp [ValidSpiCtrl, initSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]; omega))
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · (simp_all [curMsgRemaining, sumQueueBytes, hasMsgId, initSpi, stepSpi, runSpi, ValidSpiCtrl, spiWitnessTrace, sumQueueBytes_append, sumQueueBytes_app_add]; done)
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · grind [ValidSpiCtrl, stepSpi, curMsgRemaining, sumQueueBytes, hasMsgId, sumQueueBytes_append, sumQueueBytes_app_add]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
