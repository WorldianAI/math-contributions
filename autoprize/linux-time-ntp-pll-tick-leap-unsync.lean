/-
  AutoPrize (autoprize.org), problem linux-time-ntp-pll-tick-leap-unsync
  Accepted 2026-12-30, proof id 59596, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : NtpState) (op : NtpOp) (h : ValidNtp s) : ValidNtp (stepNtp s op) := by
  simp only [ValidNtp] at h
  cases op <;> (try simp only [stepNtp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNtp]); (repeat' apply And.intro) <;> first | omega | grind [ValidNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs] | grind (splits := 20) [ValidNtp, Option.isSome, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, cases NtpTimeState] | (simp_all; done) | ((cases hq0 : s.timeState) <;> simp_all [Option.isSome] <;> grind [ValidNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, cases NtpTimeState]) | ((cases hq0 : s.timeState) <;> grind [ValidNtp, Option.isSome, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, cases NtpTimeState]) | (simp_all [Option.isSome]; grind [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]) | grind (splits := 25) (ematch := 10) [ValidNtp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, cases NtpTimeState]))
theorem run_ok (ops : List NtpOp) : ∀ s, ValidNtp s → ValidNtp (runNtp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (startSec : Nat) (initTai : Int) : ValidNtp (initNtp startSec initTai) := by
  first | (simp [ValidNtp, initNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]; done) | grind [ValidNtp, initNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs] | (simp [ValidNtp, initNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]; omega)
theorem reach_ok (startSec : Nat) (initTai : Int) (ops : List NtpOp) : ValidNtp (runNtp (initNtp startSec initTai) ops) := run_ok ops _ (init_ok startSec initTai)
grind_pattern reach_ok => runNtp (initNtp startSec initTai) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNtp, initNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]; done) | grind [ValidNtp, initNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs] | (simp [ValidNtp, initNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]; omega))
  · grind [ValidNtp, stepNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]
  · grind [ValidNtp, stepNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]
  · grind [ValidNtp, stepNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]
  · grind [ValidNtp, stepNtp, maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs]
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · rfl
  · rfl
  · rfl
  · rfl
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · (simp_all [maxFreqPpm, maxPhaseSlewPpm, baseTickNs, clampInt, calcTickNs, initNtp, stepNtp, runNtp, ValidNtp, ntpWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
