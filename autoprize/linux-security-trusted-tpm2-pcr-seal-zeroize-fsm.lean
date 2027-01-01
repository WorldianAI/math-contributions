/-
  AutoPrize (autoprize.org), problem linux-security-trusted-tpm2-pcr-seal-zeroize-fsm
  Accepted 2026-12-30, proof id 59583, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBlob_mem (k : Nat) (l : List SealedBlob) (e : SealedBlob) (h : findBlob k l = some e) : e ∈ l ∧ e.keyId = k := by
  induction l <;> first | grind [findBlob] | grind (splits := 20) [findBlob, Option.isSome]
theorem findBlob_none (k : Nat) (l : List SealedBlob) (h : findBlob k l = none) : ∀ e ∈ l, e.keyId ≠ k := by
  induction l <;> first | grind [findBlob] | grind (splits := 20) [findBlob, Option.isSome]
theorem findBlob_isNone (k : Nat) (l : List SealedBlob) (h : (findBlob k l).isSome = false) : findBlob k l = none := by
  induction l <;> first | grind [findBlob, Option.isSome] | grind (splits := 20) [findBlob, Option.isSome, Option.isSome]
theorem step_ok (s : Tpm2State) (op : Tpm2Op) (h : ValidTpm2 s) : ValidTpm2 (stepTpm2 s op) := by
  simp only [ValidTpm2] at h
  cases op <;> (try simp only [stepTpm2]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTpm2]); (repeat' apply And.intro) <;> first | omega | grind [ValidTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone] | grind (splits := 20) [ValidTpm2, Option.isSome, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone, cases Tpm2Res] | (simp_all; done) | (simp_all [Option.isSome]; grind [MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone])))
theorem run_ok (ops : List Tpm2Op) : ∀ s, ValidTpm2 s → ValidTpm2 (runTpm2 s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initPcrs : List Nat) : ValidTpm2 (initTpm2 initPcrs) := by
  first | (simp [ValidTpm2, initTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]; done) | grind [ValidTpm2, initTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone] | (simp [ValidTpm2, initTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]; omega)
theorem reach_ok (initPcrs : List Nat) (ops : List Tpm2Op) : ValidTpm2 (runTpm2 (initTpm2 initPcrs) ops) := run_ok ops _ (init_ok initPcrs)
grind_pattern reach_ok => runTpm2 (initTpm2 initPcrs) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTpm2, initTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]; done) | grind [ValidTpm2, initTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone] | (simp [ValidTpm2, initTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]; omega))
  · grind [ValidTpm2, stepTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]
  · (simp_all [MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, initTpm2, stepTpm2, runTpm2, ValidTpm2, tpm2WitnessTrace, findBlob_mem, findBlob_none, findBlob_isNone]; done)
  · (simp_all [MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, initTpm2, stepTpm2, runTpm2, ValidTpm2, tpm2WitnessTrace, findBlob_mem, findBlob_none, findBlob_isNone]; done)
  · (simp_all [MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, initTpm2, stepTpm2, runTpm2, ValidTpm2, tpm2WitnessTrace, findBlob_mem, findBlob_none, findBlob_isNone]; done)
  · (simp_all [MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, initTpm2, stepTpm2, runTpm2, ValidTpm2, tpm2WitnessTrace, findBlob_mem, findBlob_none, findBlob_isNone]; done)
  · (simp_all [MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, initTpm2, stepTpm2, runTpm2, ValidTpm2, tpm2WitnessTrace, findBlob_mem, findBlob_none, findBlob_isNone]; done)
  · grind [ValidTpm2, stepTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]
  · grind [ValidTpm2, stepTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]
  · grind [ValidTpm2, stepTpm2, MIN_KEY_SIZE, MAX_KEY_SIZE, computePcrDigest, extendPcrAt, findBlob, noDupBlobs, findBlob_mem, findBlob_none, findBlob_isNone]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
