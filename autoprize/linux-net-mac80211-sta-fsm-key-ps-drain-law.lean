/-
  AutoPrize (autoprize.org), problem linux-net-mac80211-sta-fsm-key-ps-drain-law
  Accepted 2026-12-30, proof id 59476, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : StaInfo) (op : StaOp) (h : ValidSta s) : ValidSta (stepSta s op) := by
  simp only [ValidSta] at h
  cases op <;> (try simp only [stepSta]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSta]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidSta, staRank] | grind (splits := 20) [ValidSta, Option.isSome, staRank]))
theorem run_ok (ops : List StaOp) : ∀ s, ValidSta s → ValidSta (runSta s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSta, initSta, staRank]; done) | grind [ValidSta, initSta, staRank] | (simp [ValidSta, initSta, staRank]; omega))
  · ((try simp only [stepSta]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidSta, stepSta, staRank])
  · (simp_all [staRank, initSta, stepSta, runSta, ValidSta, wStaOps]; done)
  · grind [ValidSta, stepSta, staRank]
  · grind [ValidSta, stepSta, staRank]
  · grind [ValidSta, stepSta, staRank]
  · (simp_all [staRank, initSta, stepSta, runSta, ValidSta, wStaOps]; done)
  · (simp_all [staRank, initSta, stepSta, runSta, ValidSta, wStaOps]; done)
  · (simp_all [staRank, initSta, stepSta, runSta, ValidSta, wStaOps]; done)
  · grind [ValidSta, stepSta, staRank]
  · grind [ValidSta, stepSta, staRank]
  · rfl
  · rfl
  · rfl
  · rfl
  · (with_reducible apply run_ok; first | (simp [ValidSta, initSta, staRank]; done) | grind [ValidSta, initSta, staRank] | (simp [ValidSta, initSta, staRank]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidSta, initSta, staRank]; done) | grind [ValidSta, initSta, staRank] | (simp [ValidSta, initSta, staRank]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidSta, initSta, staRank]; done) | grind [ValidSta, initSta, staRank] | (simp [ValidSta, initSta, staRank]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidSta, initSta, staRank]; done) | grind [ValidSta, initSta, staRank] | (simp [ValidSta, initSta, staRank]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidSta, initSta, staRank]; done) | grind [ValidSta, initSta, staRank] | (simp [ValidSta, initSta, staRank]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
