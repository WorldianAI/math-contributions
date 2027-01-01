/-
  AutoPrize (autoprize.org), problem linux-virtio-balloon-free-page-cmd-id-epoch-fsm
  Accepted 2026-12-30, proof id 59481, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : BalloonState) (op : BalloonOp) (h : ValidBalloon s) : ValidBalloon (stepBalloon s op) := by
  simp only [ValidBalloon] at h
  cases op <;> (try simp only [stepBalloon]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBalloon]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidBalloon, CMD_ID_STOP, CMD_ID_DONE] | grind (splits := 20) [ValidBalloon, Option.isSome, CMD_ID_STOP, CMD_ID_DONE]))
theorem run_ok (ops : List BalloonOp) : ∀ s, ValidBalloon s → ValidBalloon (runBalloon s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBalloon, initBalloon, CMD_ID_STOP, CMD_ID_DONE]; done) | grind [ValidBalloon, initBalloon, CMD_ID_STOP, CMD_ID_DONE] | (simp [ValidBalloon, initBalloon, CMD_ID_STOP, CMD_ID_DONE]; omega))
  · grind [ValidBalloon, stepBalloon, CMD_ID_STOP, CMD_ID_DONE]
  · grind [ValidBalloon, stepBalloon, CMD_ID_STOP, CMD_ID_DONE]
  · grind [ValidBalloon, stepBalloon, CMD_ID_STOP, CMD_ID_DONE]
  · grind [ValidBalloon, stepBalloon, CMD_ID_STOP, CMD_ID_DONE]
  · grind [ValidBalloon, stepBalloon, CMD_ID_STOP, CMD_ID_DONE]
  · (simp_all [CMD_ID_STOP, CMD_ID_DONE, initBalloon, stepBalloon, runBalloon, ValidBalloon, balloonWitnessTrace]; done)
  · grind [ValidBalloon, stepBalloon, CMD_ID_STOP, CMD_ID_DONE]
  · (simp_all [CMD_ID_STOP, CMD_ID_DONE, initBalloon, stepBalloon, runBalloon, ValidBalloon, balloonWitnessTrace]; done)
  · grind [ValidBalloon, stepBalloon, CMD_ID_STOP, CMD_ID_DONE]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
