/-
  AutoPrize (autoprize.org), problem linux-net-br-vlan-pvid-untagged-fsm
  Accepted 2026-12-31, proof id 59662, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVlan_mem (k : Nat) (l : List VlanEntry) (e : VlanEntry) (h : findVlan k l = some e) : e ∈ l ∧ e.vid = k := by
  induction l <;> first | grind [findVlan] | grind (splits := 20) [findVlan, Option.isSome]
theorem findVlan_none (k : Nat) (l : List VlanEntry) (h : findVlan k l = none) : ∀ e ∈ l, e.vid ≠ k := by
  induction l <;> first | grind [findVlan] | grind (splits := 20) [findVlan, Option.isSome]
theorem findVlan_isNone (k : Nat) (l : List VlanEntry) (h : (findVlan k l).isSome = false) : findVlan k l = none := by
  induction l <;> first | grind [findVlan, Option.isSome] | grind (splits := 20) [findVlan, Option.isSome, Option.isSome]
theorem allValidVid_findVlan (k : Nat) (l : List VlanEntry) (e : VlanEntry) (hl : allValidVid l) (h : findVlan k l = some e) : (1 ≤ e.vid ∧ e.vid ≤ 4094) := by
  induction l <;> first | grind [findVlan, allValidVid] | grind (splits := 20) [findVlan, allValidVid, Option.isSome]
theorem removeVlan_len (k : Nat) (l : List VlanEntry) (e : VlanEntry) (h : findVlan k l = some e) : (removeVlan k l).length + 1 = l.length := by
  induction l <;> first | grind [findVlan, removeVlan] | grind (splits := 20) [findVlan, removeVlan, Option.isSome]
theorem removeVlan_mem (k : Nat) (l : List VlanEntry) (x : VlanEntry) (h : x ∈ removeVlan k l) : x ∈ l := by
  induction l <;> first | grind [removeVlan] | grind (splits := 20) [removeVlan, Option.isSome]
theorem allValidVid_removeVlan (k : Nat) (l : List VlanEntry) (h : allValidVid l) : allValidVid (removeVlan k l) := by
  induction l <;> first | grind [removeVlan, allValidVid] | grind (splits := 20) [removeVlan, allValidVid, Option.isSome]
theorem hasVid_iff (k : Nat) (l : List Nat) : hasVid k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasVid] | grind (splits := 20) [hasVid, Option.isSome]
theorem hasVid_f (k : Nat) (l : List Nat) (h : hasVid k l = false) : k ∉ l := by
  induction l <;> first | grind [hasVid] | grind (splits := 20) [hasVid, Option.isSome]
theorem hasVid_app (k : Nat) (l m : List Nat) : hasVid k (l ++ m) = (hasVid k l || hasVid k m) := by
  induction l <;> first | grind [hasVid] | grind (splits := 20) [hasVid, Option.isSome]
theorem allValidVid_mem (l : List VlanEntry) (e : VlanEntry) (h : allValidVid l) (hm : e ∈ l) : (1 ≤ e.vid ∧ e.vid ≤ 4094) := by
  induction l <;> first | grind [allValidVid] | grind (splits := 20) [allValidVid, Option.isSome]
theorem allValidVid_append (l m : List VlanEntry) : allValidVid (l ++ m) ↔ allValidVid l ∧ allValidVid m := by
  induction l <;> first | grind [allValidVid] | grind (splits := 20) [allValidVid, Option.isSome]
theorem updateVlan_len_le (eNew : VlanEntry) (l : List VlanEntry) : (updateVlan eNew l).length ≤ l.length := by
  induction l <;> first | grind [updateVlan] | grind (splits := 20) [updateVlan, Option.isSome]
theorem updateVlan_len_eq (eNew : VlanEntry) (l : List VlanEntry) : (updateVlan eNew l).length = l.length := by
  induction l <;> first | grind [updateVlan] | grind (splits := 20) [updateVlan, Option.isSome]
theorem allValidVid_updateVlan (eNew : VlanEntry) (l : List VlanEntry) (h : allValidVid l) (ha : (1 ≤ eNew.vid ∧ eNew.vid ≤ 4094)) : allValidVid (updateVlan eNew l) := by
  induction l <;> first | grind [updateVlan, allValidVid] | grind (splits := 20) [updateVlan, allValidVid, Option.isSome]
theorem allValidVid_updateVlan_p (eNew : VlanEntry) (l : List VlanEntry) (h : allValidVid l) : allValidVid (updateVlan eNew l) := by
  induction l <;> first | grind [updateVlan, allValidVid] | grind (splits := 20) [updateVlan, allValidVid, Option.isSome]
theorem allValidVid_cat (l m : List VlanEntry) : allValidVid (l ++ m) ↔ allValidVid l ∧ allValidVid m := by
  induction l <;> first | grind [allValidVid] | grind (splits := 20) [allValidVid, Option.isSome]
theorem noDupVid_cat (l m : List Nat) : noDupVid (l ++ m) ↔ noDupVid l ∧ noDupVid m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupVid, hasVid_iff] | grind (splits := 20) [noDupVid, hasVid_iff, Option.isSome]
theorem hasVid_gx (v : Nat) (l : List Nat) : hasVid v l = true ↔ ∃ x ∈ l, (x == v) := by
  induction l <;> first | grind [hasVid] | grind (splits := 20) [hasVid, Option.isSome]
theorem allValidVid_gp  (l : List VlanEntry) (x : VlanEntry) (h : allValidVid l) (hm : x ∈ l) : ((1 ≤ x.vid ∧ x.vid ≤ 4094)) := by
  induction l <;> first | grind [allValidVid] | grind (splits := 20) [allValidVid, Option.isSome]
theorem findVlan_gs (v : Nat) (l : List VlanEntry) (x : VlanEntry) (h : findVlan v l = some x) : x ∈ l ∧ (x.vid == v) := by
  induction l <;> first | grind [findVlan] | grind (splits := 20) [findVlan, Option.isSome]
theorem findVlan_gn (v : Nat) (l : List VlanEntry) (h : findVlan v l = none) : ∀ x ∈ l, ¬(x.vid == v) := by
  induction l <;> first | grind [findVlan] | grind (splits := 20) [findVlan, Option.isSome]
theorem removeVlan_gm (v : Nat) (l : List VlanEntry) (x : VlanEntry) (h : x ∈ removeVlan v l) : x ∈ l := by
  induction l <;> first | grind [removeVlan] | grind (splits := 20) [removeVlan, Option.isSome]
theorem removeVlan_gk (v : Nat) (l : List VlanEntry) (x : VlanEntry) (h : x ∈ l) (hc : ¬(x.vid == v)) : x ∈ removeVlan v l := by
  induction l <;> first | grind [removeVlan] | grind (splits := 20) [removeVlan, Option.isSome]
theorem removeVlan_findVlan_gl (v : Nat) (l : List VlanEntry) (h : (findVlan v l).isSome = true) : (removeVlan v l).length + 1 = l.length := by
  induction l <;> first | grind [removeVlan, findVlan, Option.isSome] | grind (splits := 20) [removeVlan, findVlan, Option.isSome, Option.isSome]
theorem hasVid_mt (k : Nat) (l : List Nat) : hasVid k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasVid] | grind (splits := 20) [hasVid, Option.isSome]
theorem hasVid_app_or (v : Nat) (l m : List Nat) : hasVid v (l ++ m) = (hasVid v l || hasVid v m) := by
  induction l <;> first | grind [hasVid] | grind (splits := 20) [hasVid, Option.isSome]
theorem hv1 (x : Nat) (l : List Nat) : hasVid x l = false ↔ x ∉ l := by
  induction l <;> grind [hasVid]
theorem fh (v : Nat) (l : List VlanEntry) : findVlan v l = none ↔ hasVid v (entryVids l) = false := by
  induction l <;> grind [findVlan, hasVid, entryVids]
theorem uv (e : VlanEntry) (l : List VlanEntry) : entryVids (updateVlan e l) = entryVids l := by
  induction l <;> grind [updateVlan, entryVids]
theorem fu1 (e x : VlanEntry) (l : List VlanEntry) (h : findVlan e.vid l = some x) : findVlan e.vid (updateVlan e l) = some e := by
  induction l <;> grind [updateVlan, findVlan]
theorem fu2 (v : Nat) (e : VlanEntry) (l : List VlanEntry) (h : v ≠ e.vid) : findVlan v (updateVlan e l) = findVlan v l := by
  induction l <;> grind [updateVlan, findVlan]
theorem rm1 (x v : Nat) (l : List VlanEntry) (h : hasVid x (entryVids l) = false) : hasVid x (entryVids (removeVlan v l)) = false := by
  induction l <;> grind [removeVlan, entryVids, hasVid]
theorem rm2 (v : Nat) (l : List VlanEntry) (h : noDupVid (entryVids l)) : noDupVid (entryVids (removeVlan v l)) := by
  induction l <;> grind [removeVlan, entryVids, noDupVid, rm1]
theorem fr (v w : Nat) (l : List VlanEntry) (h : w ≠ v) : findVlan w (removeVlan v l) = findVlan w l := by
  induction l <;> grind [removeVlan, findVlan]
theorem fv (v : Nat) (l : List VlanEntry) (h : (findVlan v l).isSome = true) (h2 : allValidVid l) : 1 ≤ v ∧ v ≤ 4094 := by
  induction l <;> grind [allValidVid, findVlan]
--nohint hv1
--nohint rm1
--nohint fv

theorem step_ok (s : VlanState) (op : VlanOp) (h : ValidVlan s) : ValidVlan (stepVlan s op) := by
  simp only [ValidVlan] at h
  cases op <;> (try simp only [stepVlan]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidVlan]); (repeat' apply And.intro) <;> first | omega | grind [ValidVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr] | grind (splits := 20) [ValidVlan, Option.isSome, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr] | (simp_all; done) | ((cases hq0 : s.pvid) <;> simp_all [Option.isSome] <;> grind [ValidVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]) | ((cases hq0 : s.pvid) <;> grind [ValidVlan, Option.isSome, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]) | (simp_all [Option.isSome]; grind [validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]) | grind (splits := 25) (ematch := 10) [ValidVlan, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]))
theorem run_ok (ops : List VlanOp) : ∀ s, ValidVlan s → ValidVlan (runVlan s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidVlan (initVlan ) := by
  first | (simp [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]; done) | grind [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr] | (simp [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]; omega)
theorem reach_ok  (ops : List VlanOp) : ValidVlan (runVlan (initVlan ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runVlan (initVlan ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]; done) | grind [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr] | (simp [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]; omega))
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · rename_i s v u h h1 h2
    have hv : validVid v = true := by simp [validVid, h1, h2]
    simp only [stepVlan, hv, classifyEgress, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    split
    · rename_i x e; dsimp only; rw [fu1 { vid := v, untagged := u } x _ e]; rfl
    · dsimp only; simp [findVlan]
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · grind [ValidVlan, stepVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]
  · rename_i s f v h hc
    have q : (findVlan v s.entries).isSome = true := by
      cases f with
      | none => simp only [classifyIngress] at hc; have := h.2.2.1; rw [hc] at this; exact this
      | some w => simp only [classifyIngress] at hc; split at hc <;> simp_all
    exact (fv _ _ q h.1).1
  · rename_i s f v h hc
    have q : (findVlan v s.entries).isSome = true := by
      cases f with
      | none => simp only [classifyIngress] at hc; have := h.2.2.1; rw [hc] at this; exact this
      | some w => simp only [classifyIngress] at hc; split at hc <;> simp_all
    exact (fv _ _ q h.1).2
  · rename_i s f v h hc
    have q : (findVlan v s.entries).isSome = true := by
      cases f with
      | none => simp only [classifyIngress] at hc; have := h.2.2.1; rw [hc] at this; exact this
      | some w => simp only [classifyIngress] at hc; split at hc <;> simp_all
    simp only [classifyEgress, Option.isSome_map]; exact q
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlan]) <;> (repeat' split) <;> first | rfl | grind [validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVlan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVlan]) <;> (repeat' split) <;> first | rfl | grind [validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]))
  · (with_reducible apply run_ok; first | (simp [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]; done) | grind [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr] | (simp [ValidVlan, initVlan, validVid, hasVid, noDupVid, entryVids, allValidVid, findVlan, updateVlan, removeVlan, pvidPresent, classifyIngress, classifyEgress, findVlan_mem, findVlan_none, findVlan_isNone, allValidVid_findVlan, removeVlan_len, removeVlan_mem, allValidVid_removeVlan, hasVid_iff, hasVid_f, hasVid_app, allValidVid_mem, allValidVid_append, updateVlan_len_le, updateVlan_len_eq, allValidVid_updateVlan, allValidVid_updateVlan_p, allValidVid_cat, noDupVid_cat, hasVid_gx, allValidVid_gp, findVlan_gs, findVlan_gn, removeVlan_gm, removeVlan_gk, removeVlan_findVlan_gl, hasVid_mt, hasVid_app_or, fh, uv, fu1, fu2, rm2, fr]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
