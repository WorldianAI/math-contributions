/-
  AutoPrize (autoprize.org), problem linux-net-j1939-tp-rts-cts-reassembly-fsm
  Accepted 2026-12-30, proof id 59556, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : J1939TpState) (op : J1939TpOp) (h : ValidJ1939Tp s) : ValidJ1939Tp (stepJ1939Tp s op) := by
  simp only [ValidJ1939Tp] at h
  cases op <;> (try simp only [stepJ1939Tp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidJ1939Tp]); (repeat' apply And.intro) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts] | grind (splits := 20) [ValidJ1939Tp, Option.isSome, maxTpPkts, cases TpPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [maxTpPkts])))
theorem run_ok (ops : List J1939TpOp) : ∀ s, ValidJ1939Tp s → ValidJ1939Tp (runJ1939Tp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidJ1939Tp (initJ1939Tp ) := by
  first | (simp [ValidJ1939Tp, initJ1939Tp, maxTpPkts]; done) | grind [ValidJ1939Tp, initJ1939Tp, maxTpPkts] | (simp [ValidJ1939Tp, initJ1939Tp, maxTpPkts]; omega)
theorem reach_ok  (ops : List J1939TpOp) : ValidJ1939Tp (runJ1939Tp (initJ1939Tp ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runJ1939Tp (initJ1939Tp ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidJ1939Tp, initJ1939Tp, maxTpPkts]; done) | grind [ValidJ1939Tp, initJ1939Tp, maxTpPkts] | (simp [ValidJ1939Tp, initJ1939Tp, maxTpPkts]; omega))
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · (simp_all [maxTpPkts, initJ1939Tp, stepJ1939Tp, runJ1939Tp, ValidJ1939Tp, j1939WitnessOps]; done)
  · (simp_all [maxTpPkts, initJ1939Tp, stepJ1939Tp, runJ1939Tp, ValidJ1939Tp, j1939WitnessOps]; done)
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · grind [ValidJ1939Tp, stepJ1939Tp, maxTpPkts]
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runJ1939Tp, maxTpPkts]
       | cons op t ih =>
         simp only [runJ1939Tp] at *
         have h1 := ih (stepJ1939Tp s op)
         cases op <;> simp only [stepJ1939Tp] at * <;> (repeat' split at *) <;> first | omega | grind [ValidJ1939Tp, maxTpPkts])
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
