/-
  AutoPrize (autoprize.org), problem linux-net-netpoll-txring-irq-drain-law
  Accepted 2026-12-30, proof id 59450, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : NetpollState) (op : NetpollOp) (h : ValidNetpoll s) : ValidNetpoll (stepNetpoll s op) := by
  simp only [ValidNetpoll] at h
  cases op <;> (try simp only [stepNetpoll]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNetpoll]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidNetpoll] | grind (splits := 20) [ValidNetpoll, Option.isSome]))
theorem run_ok (ops : List NetpollOp) : ∀ s, ValidNetpoll s → ValidNetpoll (runNetpoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNetpoll, initNetpoll]; done) | grind [ValidNetpoll, initNetpoll] | (simp [ValidNetpoll, initNetpoll]; omega))
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · grind [ValidNetpoll, stepNetpoll]
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · (simp_all [initNetpoll, stepNetpoll, runNetpoll, ValidNetpoll, wNetpollOps]; done)
  · grind [ValidNetpoll, stepNetpoll]
  · (with_reducible apply run_ok; first | (simp [ValidNetpoll, initNetpoll]; done) | grind [ValidNetpoll, initNetpoll] | (simp [ValidNetpoll, initNetpoll]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNetpoll, initNetpoll]; done) | grind [ValidNetpoll, initNetpoll] | (simp [ValidNetpoll, initNetpoll]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
