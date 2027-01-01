/-
  AutoPrize (autoprize.org), problem linux-drivers-dmaengine-cookie-pause-terminate-fsm
  Accepted 2026-12-30, proof id 59510, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : DmaChan) (op : DmaOp) (h : ValidDmaChan s) : ValidDmaChan (stepDma s op) := by
  simp only [ValidDmaChan] at h
  cases op <;> (try simp only [stepDma]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDmaChan]); (repeat' apply And.intro) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus] | grind (splits := 20) [ValidDmaChan, Option.isSome, dmaCookieStatus, cases DmaChanState, cases DmaStatus] | (simp_all; done) | (simp_all [Option.isSome]; grind [dmaCookieStatus])))
theorem run_ok (ops : List DmaOp) : ∀ s, ValidDmaChan s → ValidDmaChan (runDma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDmaChan (initDma ) := by
  first | (simp [ValidDmaChan, initDma, dmaCookieStatus]; done) | grind [ValidDmaChan, initDma, dmaCookieStatus] | (simp [ValidDmaChan, initDma, dmaCookieStatus]; omega)
theorem reach_ok  (ops : List DmaOp) : ValidDmaChan (runDma (initDma ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDma (initDma ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDmaChan, initDma, dmaCookieStatus]; done) | grind [ValidDmaChan, initDma, dmaCookieStatus] | (simp [ValidDmaChan, initDma, dmaCookieStatus]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDma, dmaCookieStatus]
       | cons op t ih =>
         simp only [runDma] at *
         have h1 := ih (stepDma s op)
         cases op <;> simp only [stepDma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDma, dmaCookieStatus]
       | cons op t ih =>
         simp only [runDma] at *
         have h1 := ih (stepDma s op)
         cases op <;> simp only [stepDma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDma, dmaCookieStatus]
       | cons op t ih =>
         simp only [runDma] at *
         have h1 := ih (stepDma s op)
         cases op <;> simp only [stepDma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDma, dmaCookieStatus]
       | cons op t ih =>
         simp only [runDma] at *
         have h1 := ih (stepDma s op)
         cases op <;> simp only [stepDma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDma, dmaCookieStatus]
       | cons op t ih =>
         simp only [runDma] at *
         have h1 := ih (stepDma s op)
         cases op <;> simp only [stepDma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDma, dmaCookieStatus]
       | cons op t ih =>
         simp only [runDma] at *
         have h1 := ih (stepDma s op)
         cases op <;> simp only [stepDma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runDma, dmaCookieStatus]
       | cons op t ih =>
         simp only [runDma] at *
         have h1 := ih (stepDma s op)
         cases op <;> simp only [stepDma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, dmaCookieStatus])
  · (rename_i s ops x h h2; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runDma]; done)
       | cons op t ih =>
         simp only [runDma] at *
         apply ih <;> (cases op <;> (try simp only [stepDma]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidDmaChan, Option.isSome, dmaCookieStatus]))
  · (simp_all [initDma, dmaCookieStatus, stepDma, runDma, ValidDmaChan, dmaWitnessTrace]; done)
  · (simp_all [initDma, dmaCookieStatus, stepDma, runDma, ValidDmaChan, dmaWitnessTrace]; done)
  · (simp_all [initDma, dmaCookieStatus, stepDma, runDma, ValidDmaChan, dmaWitnessTrace]; done)
  · (simp_all [initDma, dmaCookieStatus, stepDma, runDma, ValidDmaChan, dmaWitnessTrace]; done)
  · (simp_all [initDma, dmaCookieStatus, stepDma, runDma, ValidDmaChan, dmaWitnessTrace]; done)
  · (simp_all [initDma, dmaCookieStatus, stepDma, runDma, ValidDmaChan, dmaWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
