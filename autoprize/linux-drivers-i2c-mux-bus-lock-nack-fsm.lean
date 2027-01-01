/-
  AutoPrize (autoprize.org), problem linux-drivers-i2c-mux-bus-lock-nack-fsm
  Accepted 2026-12-31, proof id 59732, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findAdap_mem (k : Nat) (l : List I2cAdapter) (e : I2cAdapter) (h : findAdap k l = some e) : e ∈ l ∧ e.adapId = k := by
  induction l <;> first | grind [findAdap] | grind (splits := 20) [findAdap, Option.isSome]
theorem findAdap_none (k : Nat) (l : List I2cAdapter) (h : findAdap k l = none) : ∀ e ∈ l, e.adapId ≠ k := by
  induction l <;> first | grind [findAdap] | grind (splits := 20) [findAdap, Option.isSome]
theorem findAdap_isNone (k : Nat) (l : List I2cAdapter) (h : (findAdap k l).isSome = false) : findAdap k l = none := by
  induction l <;> first | grind [findAdap, Option.isSome] | grind (splits := 20) [findAdap, Option.isSome, Option.isSome]
theorem updateAdap_mem (k : Nat) (fn : I2cAdapter → I2cAdapter) (l : List I2cAdapter) (x : I2cAdapter) (h : x ∈ updateAdap k fn l) : x ∈ l ∨ ∃ e, findAdap k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findAdap, updateAdap] | grind (splits := 20) [findAdap, updateAdap, Option.isSome]
theorem updateAdap_same (k : Nat) (fn : I2cAdapter → I2cAdapter) (l : List I2cAdapter) (hf : ∀ e, (fn e).adapId = e.adapId) : findAdap k (updateAdap k fn l) = (findAdap k l).map fn := by
  induction l <;> first | grind [findAdap, updateAdap] | grind (splits := 20) [findAdap, updateAdap, Option.isSome]
theorem updateAdap_other (k j : Nat) (fn : I2cAdapter → I2cAdapter) (l : List I2cAdapter) (hf : ∀ e, (fn e).adapId = e.adapId) (h : j ≠ k) : findAdap j (updateAdap k fn l) = findAdap j l := by
  induction l <;> first | grind [findAdap, updateAdap] | grind (splits := 20) [findAdap, updateAdap, Option.isSome]
theorem countLocked_updateAdap (k : Nat) (fn : I2cAdapter → I2cAdapter) (l : List I2cAdapter) (e : I2cAdapter) (h : findAdap k l = some e) : countLocked (updateAdap k fn l) + ((if e.lockOwner.isSome then 1 else 0)) = countLocked l + ((if (fn e).lockOwner.isSome then 1 else 0)) := by
  induction l <;> first | grind [findAdap, updateAdap, countLocked] | grind (splits := 20) [findAdap, updateAdap, countLocked, Option.isSome]
theorem countLocked_findAdap_le (k : Nat) (l : List I2cAdapter) (e : I2cAdapter) (h : findAdap k l = some e) : ((if e.lockOwner.isSome then 1 else 0)) ≤ countLocked l := by
  induction l <;> first | grind [findAdap, countLocked] | grind (splits := 20) [findAdap, countLocked, Option.isSome]
theorem updateAdap_length (k : Nat) (fn : I2cAdapter → I2cAdapter) (l : List I2cAdapter) : (updateAdap k fn l).length = l.length := by
  induction l <;> first | grind [updateAdap] | grind (splits := 20) [updateAdap, Option.isSome]
theorem countLocked_append (l m : List I2cAdapter) : countLocked (l ++ m) = countLocked l + countLocked m := by
  induction l <;> first | grind [countLocked] | grind (splits := 20) [countLocked, Option.isSome]
theorem findAdap_gs (aid : Nat) (l : List I2cAdapter) (x : I2cAdapter) (h : findAdap aid l = some x) : x ∈ l ∧ (x.adapId == aid) := by
  induction l <;> first | grind [findAdap] | grind (splits := 20) [findAdap, Option.isSome]
theorem findAdap_gn (aid : Nat) (l : List I2cAdapter) (h : findAdap aid l = none) : ∀ x ∈ l, ¬(x.adapId == aid) := by
  induction l <;> first | grind [findAdap] | grind (splits := 20) [findAdap, Option.isSome]
theorem countLocked_app_add  (l m : List I2cAdapter) : countLocked  (l ++ m) = countLocked  l + countLocked  m := by
  induction l <;> first | grind [countLocked] | grind (splits := 20) [countLocked, Option.isSome]
theorem noDupAdapters_n_hh (l : List I2cAdapter) : (noDupAdapters l) ↔ (l.map (·.adapId)).Nodup := by
  induction l with
  | nil => simp [noDupAdapters]
  | cons a0 t ih => simp only [noDupAdapters, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupAdapters_ap_id (a : I2cAdapter) (l : List I2cAdapter) (h : noDupAdapters l) (h2 : ∀ x ∈ l, x.adapId ≠ a.adapId) : noDupAdapters (l ++ [a]) := by
  rw [noDupAdapters_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateAdap_adapId_s_hh (aid : Nat) (f : I2cAdapter → I2cAdapter) (l : List I2cAdapter) (hf_f : ∀ x, (f x).adapId = x.adapId) : ((updateAdap aid f l).map (·.adapId)).Sublist (l.map (·.adapId)) := by
  induction l with
  | nil => simp [updateAdap]
  | cons a0 t ih =>
    simp only [updateAdap, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupAdapters_updateAdap_id (aid : Nat) (f : I2cAdapter → I2cAdapter) (l : List I2cAdapter) (hf_f : ∀ x, (f x).adapId = x.adapId) (h : noDupAdapters l) : noDupAdapters (updateAdap aid f l) := by
  rw [noDupAdapters_n_hh] at h ⊢; exact h.sublist (updateAdap_adapId_s_hh aid f l hf_f)
theorem countLocked_findAdap_fle  (k0 : Nat) (l0 : List I2cAdapter) (e0 : I2cAdapter) (h : findAdap k0 l0 = some e0) : (if e0.lockOwner.isSome then 1 else 0) ≤ countLocked l0 := by
  induction l0 with
  | nil => simp [findAdap] at h
  | cons a0 t0 ih =>
    simp only [findAdap] at h; split at h
    · cases h; simp only [countLocked]; omega
    · have := ih h; simp only [countLocked]; omega
theorem step_ok (s : I2cState) (op : I2cOp) (h : ValidI2c s) : ValidI2c (stepI2c s op) := by
  simp only [ValidI2c] at h
  cases op <;> (try simp only [stepI2c]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidI2c]); (repeat' apply And.intro) <;> first | omega | grind [ValidI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle] | grind (splits := 20) [ValidI2c, Option.isSome, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle] | (simp_all; done) | ((cases hq0 : s.activeXfer) <;> simp_all [Option.isSome] <;> grind [ValidI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]) | ((cases hq0 : s.activeXfer) <;> grind [ValidI2c, Option.isSome, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]) | (simp_all [Option.isSome]; grind [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]) | grind (splits := 25) (ematch := 10) [ValidI2c, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]))
theorem run_ok (ops : List I2cOp) : ∀ s, ValidI2c s → ValidI2c (runI2c s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidI2c (initI2c ) := by
  first | (simp [ValidI2c, initI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done) | grind [ValidI2c, initI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle] | (simp [ValidI2c, initI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; omega)
theorem reach_ok  (ops : List I2cOp) : ValidI2c (runI2c (initI2c ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runI2c (initI2c ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidI2c, initI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done) | grind [ValidI2c, initI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle] | (simp [ValidI2c, initI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; omega))
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · grind [ValidI2c, stepI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]
  · grind [ValidI2c, stepI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · grind [ValidI2c, stepI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]
  · grind [ValidI2c, stepI2c, findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · (simp_all [findAdap, updateAdap, noDupAdapters, countLocked, hasLockedChild, initI2c, stepI2c, runI2c, ValidI2c, i2cWitnessTrace, findAdap_mem, findAdap_none, findAdap_isNone, updateAdap_mem, updateAdap_same, updateAdap_other, countLocked_updateAdap, countLocked_findAdap_le, updateAdap_length, countLocked_append, findAdap_gs, findAdap_gn, countLocked_app_add, noDupAdapters_ap_id, noDupAdapters_updateAdap_id, countLocked_findAdap_fle]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
