/-
  AutoPrize (autoprize.org), problem linux-security-smack-lattice-rwxat-fsm
  Accepted 2026-12-31, proof id 59850, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem deleteRule_len_le (sub obj : SmackLabel) (l : List SmackRule) : (deleteRule sub obj l).length ≤ l.length := by
  induction l <;> first | grind [deleteRule] | grind (splits := 20) [deleteRule, Option.isSome]
theorem deleteRule_sub (sub obj : SmackLabel) (l : List SmackRule) (x : SmackRule) (h : x ∈ deleteRule sub obj l) : x ∈ l := by
  induction l <;> first | grind [deleteRule] | grind (splits := 20) [deleteRule, Option.isSome]
theorem noDupRulePairs_deleteRule_p (sub obj : SmackLabel) (l : List SmackRule) (h : noDupRulePairs l) : noDupRulePairs (deleteRule sub obj l) := by
  induction l <;> first | grind [deleteRule, noDupRulePairs, deleteRule_sub] | grind (splits := 20) [deleteRule, noDupRulePairs, deleteRule_sub, Option.isSome]
theorem findRule_gs (sub obj : SmackLabel) (l : List SmackRule) (x : SmackRule) (h : findRule sub obj l = some x) : x ∈ l ∧ (x.sub == sub && x.obj == obj) := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem findRule_gn (sub obj : SmackLabel) (l : List SmackRule) (h : findRule sub obj l = none) : ∀ x ∈ l, ¬(x.sub == sub && x.obj == obj) := by
  induction l <;> first | grind [findRule] | grind (splits := 20) [findRule, Option.isSome]
theorem deleteRule_gm (sub obj : SmackLabel) (l : List SmackRule) (x : SmackRule) (h : x ∈ deleteRule sub obj l) : x ∈ l := by
  induction l <;> first | grind [deleteRule] | grind (splits := 20) [deleteRule, Option.isSome]
theorem deleteRule_gk (sub obj : SmackLabel) (l : List SmackRule) (x : SmackRule) (h : x ∈ l) (hc : ¬(x.sub == sub && x.obj == obj)) : x ∈ deleteRule sub obj l := by
  induction l <;> first | grind [deleteRule] | grind (splits := 20) [deleteRule, Option.isSome]
theorem deleteRule_findRule_gl (sub obj : SmackLabel) (l : List SmackRule) (h : (findRule sub obj l).isSome = true) : (deleteRule sub obj l).length + 1 = l.length := by
  induction l <;> first | grind [deleteRule, findRule, Option.isSome] | grind (splits := 20) [deleteRule, findRule, Option.isSome, Option.isSome]
theorem up_m (a b : SmackLabel) (p : Rwxat) (l : List SmackRule) (x : SmackRule) (h : x ∈ upsertRule a b p l) : x ∈ l ∨ (x.sub = a ∧ x.obj = b) := by
  induction l <;> grind [upsertRule]
theorem up_nd (a b : SmackLabel) (p : Rwxat) (l : List SmackRule) (h : noDupRulePairs l) : noDupRulePairs (upsertRule a b p l) := by
  induction l <;> grind [upsertRule, noDupRulePairs, up_m]

theorem step_ok (s : SmackState) (op : SmackOp) (h : ValidSmack s) : ValidSmack (stepSmack s op) := by
  simp only [ValidSmack] at h
  cases op <;> (try simp only [stepSmack]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSmack]); (repeat' apply And.intro) <;> first | omega | grind [ValidSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd] | grind (splits := 20) [ValidSmack, Option.isSome, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd, cases SmackLabel] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd, cases SmackLabel]) | ((skip) <;> grind [ValidSmack, Option.isSome, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd, cases SmackLabel]) | (simp_all [Option.isSome]; grind [isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]) | grind (splits := 25) (ematch := 10) [ValidSmack, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd, cases SmackLabel]))
theorem run_ok (ops : List SmackOp) : ∀ s, ValidSmack s → ValidSmack (runSmack s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSmack (initSmack ) := by
  first | (simp [ValidSmack, initSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; done) | grind [ValidSmack, initSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd] | (simp [ValidSmack, initSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; omega)
theorem reach_ok  (ops : List SmackOp) : ValidSmack (runSmack (initSmack ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSmack (initSmack ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSmack, initSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; done) | grind [ValidSmack, initSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd] | (simp [ValidSmack, initSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; omega))
  · (simp_all [isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, initSmack, stepSmack, runSmack, ValidSmack, permR, permRW, permRX, permW, smackWitnessTrace, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; done)
  · (simp_all [isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, initSmack, stepSmack, runSmack, ValidSmack, permR, permRW, permRX, permW, smackWitnessTrace, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; done)
  · (simp_all [isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, initSmack, stepSmack, runSmack, ValidSmack, permR, permRW, permRX, permW, smackWitnessTrace, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; done)
  · (simp_all [isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, initSmack, stepSmack, runSmack, ValidSmack, permR, permRW, permRX, permW, smackWitnessTrace, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]; done)
  · grind [ValidSmack, stepSmack, isReadExecOnly, permSubset, findRule, upsertRule, deleteRule, noDupRulePairs, smkAccess, permR, permRW, permRX, permW, deleteRule_len_le, deleteRule_sub, noDupRulePairs_deleteRule_p, findRule_gs, findRule_gn, deleteRule_gm, deleteRule_gk, deleteRule_findRule_gl, up_m, up_nd]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
