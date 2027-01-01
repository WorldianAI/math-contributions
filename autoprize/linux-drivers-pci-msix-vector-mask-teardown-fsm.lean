/-
  AutoPrize (autoprize.org), problem linux-drivers-pci-msix-vector-mask-teardown-fsm
  Accepted 2026-12-31, proof id 59923, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEntry_mem (k : Nat) (l : List MsixEntry) (e : MsixEntry) (h : findEntry k l = some e) : e ∈ l ∧ e.entryIdx = k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_none (k : Nat) (l : List MsixEntry) (h : findEntry k l = none) : ∀ e ∈ l, e.entryIdx ≠ k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_isNone (k : Nat) (l : List MsixEntry) (h : (findEntry k l).isSome = false) : findEntry k l = none := by
  induction l <;> first | grind [findEntry, Option.isSome] | grind (splits := 20) [findEntry, Option.isSome, Option.isSome]
theorem updateEntry_mem (k : Nat) (fn : MsixEntry → MsixEntry) (l : List MsixEntry) (x : MsixEntry) (h : x ∈ updateEntry k fn l) : x ∈ l ∨ ∃ e, findEntry k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findEntry, updateEntry] | grind (splits := 20) [findEntry, updateEntry, Option.isSome]
theorem updateEntry_same (k : Nat) (fn : MsixEntry → MsixEntry) (l : List MsixEntry) (hf : ∀ e, (fn e).entryIdx = e.entryIdx) : findEntry k (updateEntry k fn l) = (findEntry k l).map fn := by
  induction l <;> first | grind [findEntry, updateEntry] | grind (splits := 20) [findEntry, updateEntry, Option.isSome]
theorem updateEntry_other (k j : Nat) (fn : MsixEntry → MsixEntry) (l : List MsixEntry) (hf : ∀ e, (fn e).entryIdx = e.entryIdx) (h : j ≠ k) : findEntry j (updateEntry k fn l) = findEntry j l := by
  induction l <;> first | grind [findEntry, updateEntry] | grind (splits := 20) [findEntry, updateEntry, Option.isSome]
theorem removeEntry_len (k : Nat) (l : List MsixEntry) (e : MsixEntry) (h : findEntry k l = some e) : (removeEntry k l).length + 1 = l.length := by
  induction l <;> first | grind [findEntry, removeEntry] | grind (splits := 20) [findEntry, removeEntry, Option.isSome]
theorem updateEntry_length (k : Nat) (fn : MsixEntry → MsixEntry) (l : List MsixEntry) : (updateEntry k fn l).length = l.length := by
  induction l <;> first | grind [updateEntry] | grind (splits := 20) [updateEntry, Option.isSome]
theorem removeEntry_mem (k : Nat) (l : List MsixEntry) (x : MsixEntry) (h : x ∈ removeEntry k l) : x ∈ l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem vectorInUse_ex_irqVector (k : Nat) (l : List MsixEntry) : vectorInUse k l = true ↔ ∃ e ∈ l, e.irqVector = k := by
  induction l <;> first | grind [vectorInUse] | grind (splits := 20) [vectorInUse, Option.isSome]
theorem findEntry_gs (idx : Nat) (l : List MsixEntry) (x : MsixEntry) (h : findEntry idx l = some x) : x ∈ l ∧ (x.entryIdx == idx) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_gn (idx : Nat) (l : List MsixEntry) (h : findEntry idx l = none) : ∀ x ∈ l, ¬(x.entryIdx == idx) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem removeEntry_gm (idx : Nat) (l : List MsixEntry) (x : MsixEntry) (h : x ∈ removeEntry idx l) : x ∈ l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem removeEntry_gk (idx : Nat) (l : List MsixEntry) (x : MsixEntry) (h : x ∈ l) (hc : ¬(x.entryIdx == idx)) : x ∈ removeEntry idx l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem removeEntry_findEntry_gl (idx : Nat) (l : List MsixEntry) (h : (findEntry idx l).isSome = true) : (removeEntry idx l).length + 1 = l.length := by
  induction l <;> first | grind [removeEntry, findEntry, Option.isSome] | grind (splits := 20) [removeEntry, findEntry, Option.isSome, Option.isSome]
theorem vectorInUse_gx (vec : Nat) (l : List MsixEntry) : vectorInUse vec l = true ↔ ∃ x ∈ l, (x.irqVector == vec) := by
  induction l <;> first | grind [vectorInUse] | grind (splits := 20) [vectorInUse, Option.isSome]
theorem vectorInUse_app_or (vec : Nat) (l m : List MsixEntry) : vectorInUse vec (l ++ m) = (vectorInUse vec l || vectorInUse vec m) := by
  induction l <;> first | grind [vectorInUse] | grind (splits := 20) [vectorInUse, Option.isSome]
theorem noDupEntryIdx_n_hh (l : List MsixEntry) : (noDupEntryIdx l) ↔ (l.map (·.entryIdx)).Nodup := by
  induction l with
  | nil => simp [noDupEntryIdx]
  | cons a0 t ih => simp only [noDupEntryIdx, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupIrqVec_n_hh (l : List MsixEntry) : (noDupIrqVec l) ↔ (l.map (·.irqVector)).Nodup := by
  induction l with
  | nil => simp [noDupIrqVec]
  | cons a0 t ih => simp only [noDupIrqVec, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupEntryIdx_ap_id (a : MsixEntry) (l : List MsixEntry) (h : noDupEntryIdx l) (h2 : ∀ x ∈ l, x.entryIdx ≠ a.entryIdx) : noDupEntryIdx (l ++ [a]) := by
  rw [noDupEntryIdx_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateEntry_entryIdx_s_hh (idx : Nat) (f : MsixEntry → MsixEntry) (l : List MsixEntry) (hf_f : ∀ x, (f x).entryIdx = x.entryIdx) : ((updateEntry idx f l).map (·.entryIdx)).Sublist (l.map (·.entryIdx)) := by
  induction l with
  | nil => simp [updateEntry]
  | cons a0 t ih =>
    simp only [updateEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupEntryIdx_updateEntry_id (idx : Nat) (f : MsixEntry → MsixEntry) (l : List MsixEntry) (hf_f : ∀ x, (f x).entryIdx = x.entryIdx) (h : noDupEntryIdx l) : noDupEntryIdx (updateEntry idx f l) := by
  rw [noDupEntryIdx_n_hh] at h ⊢; exact h.sublist (updateEntry_entryIdx_s_hh idx f l hf_f)
theorem removeEntry_entryIdx_s_hh (idx : Nat) (l : List MsixEntry) : ((removeEntry idx l).map (·.entryIdx)).Sublist (l.map (·.entryIdx)) := by
  induction l with
  | nil => simp [removeEntry]
  | cons a0 t ih =>
    simp only [removeEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupEntryIdx_removeEntry_id (idx : Nat) (l : List MsixEntry) (h : noDupEntryIdx l) : noDupEntryIdx (removeEntry idx l) := by
  rw [noDupEntryIdx_n_hh] at h ⊢; exact h.sublist (removeEntry_entryIdx_s_hh idx l)
theorem noDupIrqVec_ap_id (a : MsixEntry) (l : List MsixEntry) (h : noDupIrqVec l) (h2 : ∀ x ∈ l, x.irqVector ≠ a.irqVector) : noDupIrqVec (l ++ [a]) := by
  rw [noDupIrqVec_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateEntry_irqVector_s_hh (idx : Nat) (f : MsixEntry → MsixEntry) (l : List MsixEntry) (hf_f : ∀ x, (f x).irqVector = x.irqVector) : ((updateEntry idx f l).map (·.irqVector)).Sublist (l.map (·.irqVector)) := by
  induction l with
  | nil => simp [updateEntry]
  | cons a0 t ih =>
    simp only [updateEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupIrqVec_updateEntry_id (idx : Nat) (f : MsixEntry → MsixEntry) (l : List MsixEntry) (hf_f : ∀ x, (f x).irqVector = x.irqVector) (h : noDupIrqVec l) : noDupIrqVec (updateEntry idx f l) := by
  rw [noDupIrqVec_n_hh] at h ⊢; exact h.sublist (updateEntry_irqVector_s_hh idx f l hf_f)
theorem removeEntry_irqVector_s_hh (idx : Nat) (l : List MsixEntry) : ((removeEntry idx l).map (·.irqVector)).Sublist (l.map (·.irqVector)) := by
  induction l with
  | nil => simp [removeEntry]
  | cons a0 t ih =>
    simp only [removeEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupIrqVec_removeEntry_id (idx : Nat) (l : List MsixEntry) (h : noDupIrqVec l) : noDupIrqVec (removeEntry idx l) := by
  rw [noDupIrqVec_n_hh] at h ⊢; exact h.sublist (removeEntry_irqVector_s_hh idx l)
theorem step_ok (s : MsixState) (op : MsixOp) (h : ValidMsix s) : ValidMsix (stepMsix s op) := by
  simp only [ValidMsix] at h
  cases op <;> (try simp only [stepMsix]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMsix]); (repeat' apply And.intro) <;> first | omega | grind [ValidMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id] | grind (splits := 20) [ValidMsix, Option.isSome, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]) | ((skip) <;> grind [ValidMsix, Option.isSome, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]) | (simp_all [Option.isSome]; grind [msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]) | grind (splits := 25) (ematch := 10) [ValidMsix, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]))
theorem run_ok (ops : List MsixOp) : ∀ s, ValidMsix s → ValidMsix (runMsix s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMsix, initMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]; done) | grind [ValidMsix, initMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id] | (simp [ValidMsix, initMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]; omega))
  · grind [ValidMsix, stepMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]
  · grind [ValidMsix, stepMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]
  · grind [ValidMsix, stepMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]
  · grind [ValidMsix, stepMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]
  · grind [ValidMsix, stepMsix, msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]
  · (simp_all [msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, initMsix, stepMsix, runMsix, ValidMsix, msixWitnessTrace, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]; done)
  · (simp_all [msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, initMsix, stepMsix, runMsix, ValidMsix, msixWitnessTrace, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]; done)
  · (simp_all [msixMaxTableSize, findEntry, updateEntry, removeEntry, vectorInUse, noDupEntryIdx, noDupIrqVec, initMsix, stepMsix, runMsix, ValidMsix, msixWitnessTrace, findEntry_mem, findEntry_none, findEntry_isNone, updateEntry_mem, updateEntry_same, updateEntry_other, removeEntry_len, updateEntry_length, removeEntry_mem, vectorInUse_ex_irqVector, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, vectorInUse_gx, vectorInUse_app_or, noDupEntryIdx_ap_id, noDupEntryIdx_updateEntry_id, noDupEntryIdx_removeEntry_id, noDupIrqVec_ap_id, noDupIrqVec_updateEntry_id, noDupIrqVec_removeEntry_id]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
