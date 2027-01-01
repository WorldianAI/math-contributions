/-
  AutoPrize (autoprize.org), problem linux-net-tcp-early-retransmit-tlp-undo-law
  Accepted 2026-12-30, proof id 59496, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : TcpRecState) (op : TcpRecOp) (h : ValidTcpRec s) : ValidTcpRec (stepTcpRec s op) := by
  simp only [ValidTcpRec] at h
  cases op <;> (try simp only [stepTcpRec]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTcpRec]); (repeat' apply And.intro) <;> first | omega | grind [ValidTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering] | grind (splits := 20) [ValidTcpRec, Option.isSome, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering, cases TcpRecPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering])))
theorem run_ok (ops : List TcpRecOp) : ∀ s, ValidTcpRec s → ValidTcpRec (runTcpRec s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initCwnd : Nat) : ValidTcpRec (initTcpRec initCwnd) := by
  first | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; done) | grind [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering] | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; omega)
theorem reach_ok (initCwnd : Nat) (ops : List TcpRecOp) : ValidTcpRec (runTcpRec (initTcpRec initCwnd) ops) := run_ok ops _ (init_ok initCwnd)
grind_pattern reach_ok => runTcpRec (initTcpRec initCwnd) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; done) | grind [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering] | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; omega))
  · (simp_all [TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering, initTcpRec, stepTcpRec, runTcpRec, ValidTcpRec, wTcpRecOps]; done)
  · grind [ValidTcpRec, stepTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]
  · grind [ValidTcpRec, stepTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]
  · ((try simp only [stepTcpRec]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTcpRec, stepTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering])
  · (have hr := step_ok _ ‹_› ‹_›; grind [ValidTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering])
  · (have hr := step_ok _ ‹_› ‹_›; grind [ValidTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering])
  · (simp_all [TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering, initTcpRec, stepTcpRec, runTcpRec, ValidTcpRec, wTcpRecOps]; done)
  · (simp_all [TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering, initTcpRec, stepTcpRec, runTcpRec, ValidTcpRec, wTcpRecOps]; done)
  · (simp_all [TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering, initTcpRec, stepTcpRec, runTcpRec, ValidTcpRec, wTcpRecOps]; done)
  · (simp_all [TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering, initTcpRec, stepTcpRec, runTcpRec, ValidTcpRec, wTcpRecOps]; done)
  · grind [ValidTcpRec, stepTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]
  · (simp_all [TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering, initTcpRec, stepTcpRec, runTcpRec, ValidTcpRec, wTcpRecOps]; done)
  · (with_reducible apply run_ok; first | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; done) | grind [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering] | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; done) | grind [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering] | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; done) | grind [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering] | (simp [ValidTcpRec, initTcpRec, TCP_FASTRETRANS_THRESH, TCP_MAX_REORDERING, TCP_MIN_CWND, earlyRetransThresh, scaleReordering]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
