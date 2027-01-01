/-
  AutoPrize (autoprize.org), problem linux-security-ima-appraise-verdict-immut-fsm
  Accepted 2026-12-31, proof id 59875, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findInode_mem (k : Nat) (l : List InodeEntry) (e : InodeEntry) (h : findInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_none (k : Nat) (l : List InodeEntry) (h : findInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_isNone (k : Nat) (l : List InodeEntry) (h : (findInode k l).isSome = false) : findInode k l = none := by
  induction l <;> first | grind [findInode, Option.isSome] | grind (splits := 20) [findInode, Option.isSome, Option.isSome]
theorem updateInode_mem (k : Nat) (fn : InodeEntry → InodeEntry) (l : List InodeEntry) (x : InodeEntry) (h : x ∈ updateInode k fn l) : x ∈ l ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updateInode] | grind (splits := 20) [findInode, updateInode, Option.isSome]
theorem updateInode_same (k : Nat) (fn : InodeEntry → InodeEntry) (l : List InodeEntry) (hf : ∀ e, (fn e).ino = e.ino) : findInode k (updateInode k fn l) = (findInode k l).map fn := by
  induction l <;> first | grind [findInode, updateInode] | grind (splits := 20) [findInode, updateInode, Option.isSome]
theorem updateInode_other (k j : Nat) (fn : InodeEntry → InodeEntry) (l : List InodeEntry) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findInode j (updateInode k fn l) = findInode j l := by
  induction l <;> first | grind [findInode, updateInode] | grind (splits := 20) [findInode, updateInode, Option.isSome]
theorem updateInode_length (k : Nat) (fn : InodeEntry → InodeEntry) (l : List InodeEntry) : (updateInode k fn l).length = l.length := by
  induction l <;> first | grind [updateInode] | grind (splits := 20) [updateInode, Option.isSome]
theorem findInode_gs (ino : Nat) (l : List InodeEntry) (x : InodeEntry) (h : findInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (ino : Nat) (l : List InodeEntry) (h : findInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem noDupInodes_n_hh (l : List InodeEntry) : (noDupInodes l) ↔ (l.map (·.ino)).Nodup := by
  induction l with
  | nil => simp [noDupInodes]
  | cons a0 t ih => simp only [noDupInodes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupInodes_ap_id (a : InodeEntry) (l : List InodeEntry) (h : noDupInodes l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : noDupInodes (l ++ [a]) := by
  rw [noDupInodes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateInode_ino_s_hh (ino : Nat) (f : InodeEntry → InodeEntry) (l : List InodeEntry) (hf_f : ∀ x, (f x).ino = x.ino) : ((updateInode ino f l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updateInode]
  | cons a0 t ih =>
    simp only [updateInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupInodes_updateInode_id (ino : Nat) (f : InodeEntry → InodeEntry) (l : List InodeEntry) (hf_f : ∀ x, (f x).ino = x.ino) (h : noDupInodes l) : noDupInodes (updateInode ino f l) := by
  rw [noDupInodes_n_hh] at h ⊢; exact h.sublist (updateInode_ino_s_hh ino f l hf_f)
--auto

theorem step_ok (s : ImaAppraiseState) (op : ImaAppraiseOp) (h : ValidImaAppraise s) : ValidImaAppraise (stepImaAppraise s op) := by
  simp only [ValidImaAppraise] at h
  cases op <;> (try simp only [stepImaAppraise]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidImaAppraise]); (repeat' apply And.intro) <;> first | omega | grind [ValidImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id] | grind (splits := 20) [ValidImaAppraise, Option.isSome, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id, cases ImaMode, cases XattrKind, cases ImaVerdict] | (simp_all; done) | ((cases hq0 : s.mode) <;> simp_all [Option.isSome] <;> grind [ValidImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id, cases ImaMode, cases XattrKind, cases ImaVerdict]) | ((cases hq0 : s.mode) <;> grind [ValidImaAppraise, Option.isSome, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id, cases ImaMode, cases XattrKind, cases ImaVerdict]) | (simp_all [Option.isSome]; grind [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]) | grind (splits := 25) (ematch := 10) [ValidImaAppraise, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id, cases ImaMode, cases XattrKind, cases ImaVerdict]))
theorem run_ok (ops : List ImaAppraiseOp) : ∀ s, ValidImaAppraise s → ValidImaAppraise (runImaAppraise s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (m : ImaMode) : ValidImaAppraise (initImaAppraise m) := by
  first | (simp [ValidImaAppraise, initImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done) | grind [ValidImaAppraise, initImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id] | (simp [ValidImaAppraise, initImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; omega)
theorem reach_ok (m : ImaMode) (ops : List ImaAppraiseOp) : ValidImaAppraise (runImaAppraise (initImaAppraise m) ops) := run_ok ops _ (init_ok m)
grind_pattern reach_ok => runImaAppraise (initImaAppraise m) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidImaAppraise, initImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done) | grind [ValidImaAppraise, initImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id] | (simp [ValidImaAppraise, initImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; omega))
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · grind [ValidImaAppraise, stepImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]
  · grind [ValidImaAppraise, stepImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]
  · grind [ValidImaAppraise, stepImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · (simp_all [appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, initImaAppraise, stepImaAppraise, runImaAppraise, ValidImaAppraise, imaAppraiseWitnessTrace, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]; done)
  · grind [ValidImaAppraise, stepImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]
  · grind [ValidImaAppraise, stepImaAppraise, appraiseInode, isPassVerdict, allowAccess, findInode, updateInode, noDupInodes, findInode_mem, findInode_none, findInode_isNone, updateInode_mem, updateInode_same, updateInode_other, updateInode_length, findInode_gs, findInode_gn, noDupInodes_ap_id, noDupInodes_updateInode_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
