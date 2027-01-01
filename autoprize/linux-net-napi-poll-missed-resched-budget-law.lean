/-
  AutoPrize (autoprize.org), problem linux-net-napi-poll-missed-resched-budget-law
  Accepted 2026-12-30, proof id 59592, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : NapiState) (op : NapiOp) (h : ValidNapi s) : ValidNapi (stepNapi s op) := by
  simp only [ValidNapi] at h
  cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNapi]); (repeat' apply And.intro) <;> first | omega | grind [ValidNapi, NAPI_POLL_WEIGHT] | grind (splits := 20) [ValidNapi, Option.isSome, NAPI_POLL_WEIGHT] | (simp_all; done) | (simp_all [Option.isSome]; grind [NAPI_POLL_WEIGHT])))
theorem run_ok (ops : List NapiOp) : ∀ s, ValidNapi s → ValidNapi (runNapi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; done) | grind [ValidNapi, initNapi, NAPI_POLL_WEIGHT] | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; omega))
  · grind [ValidNapi, stepNapi, NAPI_POLL_WEIGHT]
  · grind [ValidNapi, stepNapi, NAPI_POLL_WEIGHT]
  · grind [ValidNapi, stepNapi, NAPI_POLL_WEIGHT]
  · (simp_all [NAPI_POLL_WEIGHT, initNapi, stepNapi, runNapi, ValidNapi, wNapiOps]; done)
  · (simp_all [NAPI_POLL_WEIGHT, initNapi, stepNapi, runNapi, ValidNapi, wNapiOps]; done)
  · (simp_all [NAPI_POLL_WEIGHT, initNapi, stepNapi, runNapi, ValidNapi, wNapiOps]; done)
  · (simp_all [NAPI_POLL_WEIGHT, initNapi, stepNapi, runNapi, ValidNapi, wNapiOps]; done)
  · (simp_all [NAPI_POLL_WEIGHT, initNapi, stepNapi, runNapi, ValidNapi, wNapiOps]; done)
  · (simp_all [NAPI_POLL_WEIGHT, initNapi, stepNapi, runNapi, ValidNapi, wNapiOps]; done)
  · (with_reducible apply run_ok; first | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; done) | grind [ValidNapi, initNapi, NAPI_POLL_WEIGHT] | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; done) | grind [ValidNapi, initNapi, NAPI_POLL_WEIGHT] | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; done) | grind [ValidNapi, initNapi, NAPI_POLL_WEIGHT] | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; done) | grind [ValidNapi, initNapi, NAPI_POLL_WEIGHT] | (simp [ValidNapi, initNapi, NAPI_POLL_WEIGHT]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
