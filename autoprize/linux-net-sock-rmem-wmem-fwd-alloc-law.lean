/-
  AutoPrize (autoprize.org), problem linux-net-sock-rmem-wmem-fwd-alloc-law
  Accepted 2026-12-30, proof id 59451, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SockMemState) (op : SockMemOp) (h : ValidSockMem s) : ValidSockMem (stepSockMem s op) := by
  simp only [ValidSockMem] at h
  cases op <;> (try simp only [stepSockMem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSockMem]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidSockMem, SK_MEM_QUANTUM, quantumRaise] | grind (splits := 20) [ValidSockMem, Option.isSome, SK_MEM_QUANTUM, quantumRaise]))
theorem run_ok (ops : List SockMemOp) : ∀ s, ValidSockMem s → ValidSockMem (runSockMem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise]; done) | grind [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise] | (simp [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise]; omega))
  · grind [ValidSockMem, stepSockMem, SK_MEM_QUANTUM, quantumRaise]
  · grind [ValidSockMem, stepSockMem, SK_MEM_QUANTUM, quantumRaise]
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · (simp_all [SK_MEM_QUANTUM, quantumRaise, initSockMem, stepSockMem, runSockMem, ValidSockMem, wSockOps]; done)
  · grind [ValidSockMem, stepSockMem, SK_MEM_QUANTUM, quantumRaise]
  · grind [ValidSockMem, stepSockMem, SK_MEM_QUANTUM, quantumRaise]
  · grind [ValidSockMem, stepSockMem, SK_MEM_QUANTUM, quantumRaise]
  · (with_reducible apply run_ok; first | (simp [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise]; done) | grind [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise] | (simp [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise]; done) | grind [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise] | (simp [ValidSockMem, initSockMem, SK_MEM_QUANTUM, quantumRaise]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
