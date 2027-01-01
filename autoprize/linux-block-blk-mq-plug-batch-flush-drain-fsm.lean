/-
  AutoPrize (autoprize.org), problem linux-block-blk-mq-plug-batch-flush-drain-fsm
  Accepted 2026-12-30, proof id 59625, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasPlugReq_ex_reqId (k : Nat) (l : List PlugReq) : hasPlugReq k l = true ↔ ∃ e ∈ l, e.reqId = k := by
  induction l <;> first | grind [hasPlugReq] | grind (splits := 20) [hasPlugReq, Option.isSome]
theorem hasPlugReq_gx (rid : Nat) (l : List PlugReq) : hasPlugReq rid l = true ↔ ∃ x ∈ l, ((x.reqId == rid)) := by
  induction l <;> first | grind [hasPlugReq] | grind (splits := 20) [hasPlugReq, Option.isSome]
theorem hasPlugReq_app_or (rid : Nat) (l m : List PlugReq) : hasPlugReq rid (l ++ m) = (hasPlugReq rid l || hasPlugReq rid m) := by
  induction l <;> first | grind [hasPlugReq] | grind (splits := 20) [hasPlugReq, Option.isSome]
theorem hq (g : Nat) (l : List PlugReq) (h : hasPlugReq g l = false) : ∀ x ∈ l, x.reqId ≠ g := by
  induction l <;> grind [hasPlugReq]
theorem pa (l : List PlugReq) (r : PlugReq) (h : noDupPlugReqs l) (h2 : hasPlugReq r.reqId l = false) : noDupPlugReqs (l ++ [r]) := by
  have h3 := hq _ _ h2; clear h2
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    refine ⟨fun x hx => ?_, ih h.2 (fun x hx => h3 x (List.mem_cons_of_mem _ hx))⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact h.1 x hx
    · simp at hx; subst hx; exact fun e => h3 a (by simp) e.symm
--nohint hq

theorem step_ok (s : PlugState) (op : PlugOp) (h : ValidPlug s) : ValidPlug (stepPlug s op) := by
  simp only [ValidPlug] at h
  cases op <;> (try simp only [stepPlug]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPlug]); (repeat' apply And.intro) <;> first | omega | grind [ValidPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa] | grind (splits := 20) [ValidPlug, Option.isSome, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]) | ((skip) <;> grind [ValidPlug, Option.isSome, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]) | (simp_all [Option.isSome]; grind [hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]) | grind (splits := 25) (ematch := 10) [ValidPlug, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]))
theorem run_ok (ops : List PlugOp) : ∀ s, ValidPlug s → ValidPlug (runPlug s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxCnt : Nat) : ValidPlug (initPlug maxCnt) := by
  first | (simp [ValidPlug, initPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done) | grind [ValidPlug, initPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa] | (simp [ValidPlug, initPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; omega)
theorem reach_ok (maxCnt : Nat) (ops : List PlugOp) : ValidPlug (runPlug (initPlug maxCnt) ops) := run_ok ops _ (init_ok maxCnt)
grind_pattern reach_ok => runPlug (initPlug maxCnt) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPlug, initPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done) | grind [ValidPlug, initPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa] | (simp [ValidPlug, initPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; omega))
  · grind [ValidPlug, stepPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]
  · grind [ValidPlug, stepPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]
  · grind [ValidPlug, stepPlug, hasPlugReq, noDupPlugReqs, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]
  · (simp_all [hasPlugReq, noDupPlugReqs, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessTrace, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done)
  · (simp_all [hasPlugReq, noDupPlugReqs, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessTrace, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done)
  · (simp_all [hasPlugReq, noDupPlugReqs, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessTrace, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done)
  · (simp_all [hasPlugReq, noDupPlugReqs, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessTrace, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done)
  · (simp_all [hasPlugReq, noDupPlugReqs, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessTrace, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done)
  · (simp_all [hasPlugReq, noDupPlugReqs, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessTrace, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done)
  · (simp_all [hasPlugReq, noDupPlugReqs, initPlug, stepPlug, runPlug, ValidPlug, plugWitnessTrace, hasPlugReq_ex_reqId, hasPlugReq_gx, hasPlugReq_app_or, pa]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
