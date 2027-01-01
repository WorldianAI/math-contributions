/-
  AutoPrize (autoprize.org), problem linux-bpf-trampoline-fentry-image-fsm
  Accepted 2026-12-31, proof id 59684, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem ps (s : TrampState) (op : TrampOp) : (s).curImageGen ≤ (stepTramp s op).curImageGen ∧ (s).imagesAlloc ≤ (stepTramp s op).imagesAlloc ∧ (s).imagesFreed ≤ (stepTramp s op).imagesFreed ∧ (s).ftraceRegCount ≤ (stepTramp s op).ftraceRegCount ∧ (s).ftraceUnregCount ≤ (stepTramp s op).ftraceUnregCount ∧ (s).capRejects ≤ (stepTramp s op).capRejects ∧ (s).policyRejects ≤ (stepTramp s op).policyRejects ∧ (s).stateRejects ≤ (stepTramp s op).stateRejects := by
  cases op with
  | linkProg k => cases k <;> simp only [stepTramp, incHook] <;> (repeat' split) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> (try split) <;> omega
  | unlinkProg k =>
    simp only [stepTramp]; split
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
    · by_cases c : (totalProgs (decHook s k) == 0) = true
      · simp only [c, if_true]; cases k <;> simp only [decHook] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
      · simp only [c, Bool.false_eq_true, if_false]; cases k <;> simp only [decHook] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
  | reclaimRcuImage => simp only [stepTramp]; split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
theorem pr (ops : List TrampOp) : ∀ s : TrampState, (s).curImageGen ≤ (runTramp s ops).curImageGen ∧ (s).imagesAlloc ≤ (runTramp s ops).imagesAlloc ∧ (s).imagesFreed ≤ (runTramp s ops).imagesFreed ∧ (s).ftraceRegCount ≤ (runTramp s ops).ftraceRegCount ∧ (s).ftraceUnregCount ≤ (runTramp s ops).ftraceUnregCount ∧ (s).capRejects ≤ (runTramp s ops).capRejects ∧ (s).policyRejects ≤ (runTramp s ops).policyRejects ∧ (s).stateRejects ≤ (runTramp s ops).stateRejects := by
  induction ops with
  | nil => intro s; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons o t ih =>
    intro s; have a := ps s o; have b := ih (stepTramp s o); simp only [runTramp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
--nohint ps
--nohint pr

theorem step_ok (s : TrampState) (op : TrampOp) (h : ValidTramp s) : ValidTramp (stepTramp s op) := by
  simp only [ValidTramp] at h
  cases op <;> (try simp only [stepTramp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTramp]); (repeat' apply And.intro) <;> first | omega | grind [ValidTramp, totalProgs, incHook, decHook, hookCount] | grind (splits := 20) [ValidTramp, Option.isSome, totalProgs, incHook, decHook, hookCount, cases TrampHookKind] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidTramp, totalProgs, incHook, decHook, hookCount, cases TrampHookKind]) | ((skip) <;> grind [ValidTramp, Option.isSome, totalProgs, incHook, decHook, hookCount, cases TrampHookKind]) | (simp_all [Option.isSome]; grind [totalProgs, incHook, decHook, hookCount]) | grind (splits := 25) (ematch := 10) [ValidTramp, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, totalProgs, incHook, decHook, hookCount, cases TrampHookKind]))
theorem run_ok (ops : List TrampOp) : ∀ s, ValidTramp s → ValidTramp (runTramp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) (allowMod : Bool) : ValidTramp (initTramp cap allowMod) := by
  first | (simp [ValidTramp, initTramp, totalProgs, incHook, decHook, hookCount]; done) | grind [ValidTramp, initTramp, totalProgs, incHook, decHook, hookCount] | (simp [ValidTramp, initTramp, totalProgs, incHook, decHook, hookCount]; omega)
theorem reach_ok (cap : Nat) (allowMod : Bool) (ops : List TrampOp) : ValidTramp (runTramp (initTramp cap allowMod) ops) := run_ok ops _ (init_ok cap allowMod)
grind_pattern reach_ok => runTramp (initTramp cap allowMod) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTramp, initTramp, totalProgs, incHook, decHook, hookCount]; done) | grind [ValidTramp, initTramp, totalProgs, incHook, decHook, hookCount] | (simp [ValidTramp, initTramp, totalProgs, incHook, decHook, hookCount]; omega))
  · (simp_all [totalProgs, initTramp, incHook, decHook, hookCount, stepTramp, runTramp, ValidTramp, trampWitnessOps]; done)
  · (simp_all [totalProgs, initTramp, incHook, decHook, hookCount, stepTramp, runTramp, ValidTramp, trampWitnessOps]; done)
  · (simp_all [totalProgs, initTramp, incHook, decHook, hookCount, stepTramp, runTramp, ValidTramp, trampWitnessOps]; done)
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · ((try simp only [ValidTramp, stepTramp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, totalProgs, incHook, decHook, hookCount, cases TrampHookKind])
  · ((try simp only [ValidTramp, stepTramp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, totalProgs, incHook, decHook, hookCount, cases TrampHookKind])
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · ((try simp only [ValidTramp, stepTramp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, totalProgs, incHook, decHook, hookCount, cases TrampHookKind])
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · ((try simp only [ValidTramp, stepTramp] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, totalProgs, incHook, decHook, hookCount, cases TrampHookKind])
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · grind [ValidTramp, stepTramp, totalProgs, incHook, decHook, hookCount]
  · exact (pr _ _).1
  · exact (pr _ _).2.1
  · exact (pr _ _).2.2.1
  · exact (pr _ _).2.2.2.1
  · exact (pr _ _).2.2.2.2.1
  · exact (pr _ _).2.2.2.2.2.1
  · exact (pr _ _).2.2.2.2.2.2.1
  · exact (pr _ _).2.2.2.2.2.2.2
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
