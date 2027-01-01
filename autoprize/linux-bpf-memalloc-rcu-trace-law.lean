/-
  AutoPrize (autoprize.org), problem linux-bpf-memalloc-rcu-trace-law
  Accepted 2026-12-31, proof id 59912, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : BpfMemState) (op : BpfMemOp) (h : ValidBpfMem s) : ValidBpfMem (stepBpfMem s op) := by
  simp only [ValidBpfMem] at h
  cases op <;> (try simp only [stepBpfMem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBpfMem]); (repeat' apply And.intro) <;> first | omega | grind [ValidBpfMem, ValidBpfMemCfg, wMemCfg] | grind (splits := 20) [ValidBpfMem, Option.isSome, ValidBpfMemCfg, wMemCfg] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBpfMem, ValidBpfMemCfg, wMemCfg]) | ((skip) <;> grind [ValidBpfMem, Option.isSome, ValidBpfMemCfg, wMemCfg]) | (simp_all [Option.isSome]; grind [ValidBpfMemCfg, wMemCfg]) | grind (splits := 25) (ematch := 10) [ValidBpfMem, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, ValidBpfMemCfg, wMemCfg]))
theorem run_ok (ops : List BpfMemOp) : ∀ s, ValidBpfMem s → ValidBpfMem (runBpfMem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; done) | grind [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg] | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; omega))
  · grind [ValidBpfMem, stepBpfMem, ValidBpfMemCfg, wMemCfg]
  · grind [ValidBpfMem, stepBpfMem, ValidBpfMemCfg, wMemCfg]
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · grind [ValidBpfMem, stepBpfMem, ValidBpfMemCfg, wMemCfg]
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · (simp_all [initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]; done)
  · rfl
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidBpfMem, stepBpfMem, Option.isSome, initBpfMem, stepBpfMem, runBpfMem, ValidBpfMemCfg, ValidBpfMem, wMemCfg, wMemOps]
  · (with_reducible apply run_ok; first | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; done) | grind [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg] | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; done) | grind [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg] | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; done) | grind [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg] | (simp [ValidBpfMem, initBpfMem, ValidBpfMemCfg, wMemCfg]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
