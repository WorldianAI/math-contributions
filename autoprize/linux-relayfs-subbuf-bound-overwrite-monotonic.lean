/-
  AutoPrize (autoprize.org), problem linux-relayfs-subbuf-bound-overwrite-monotonic
  Accepted 2026-12-31, proof id 59921, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RelayBufState) (op : RelayOp) (h : ValidRelay s) : ValidRelay (stepRelay s op) := by
  simp only [ValidRelay] at h
  cases op <;> (try simp only [stepRelay]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRelay]); (repeat' apply And.intro) <;> first | omega | grind [ValidRelay, bufFull, readerPos] | grind (splits := 20) [ValidRelay, Option.isSome, bufFull, readerPos] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRelay, bufFull, readerPos]) | ((skip) <;> grind [ValidRelay, Option.isSome, bufFull, readerPos]) | (simp_all [Option.isSome]; grind [bufFull, readerPos]) | grind (splits := 25) (ematch := 10) [ValidRelay, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, bufFull, readerPos]))
theorem run_ok (ops : List RelayOp) : ∀ s, ValidRelay s → ValidRelay (runRelay s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRelay, initRelay, bufFull, readerPos]; done) | grind [ValidRelay, initRelay, bufFull, readerPos] | (simp [ValidRelay, initRelay, bufFull, readerPos]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRelay, bufFull, readerPos]
       | cons op t ih =>
         simp only [runRelay] at *
         have h1 := ih (stepRelay s op)
         cases op <;> simp only [stepRelay] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRelay, bufFull, readerPos])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRelay, bufFull, readerPos]
       | cons op t ih =>
         simp only [runRelay] at *
         have h1 := ih (stepRelay s op)
         cases op <;> simp only [stepRelay] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRelay, bufFull, readerPos])
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
  · ((try simp only [stepRelay]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidRelay, stepRelay, bufFull, readerPos])
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
  · grind [ValidRelay, stepRelay, bufFull, readerPos]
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
