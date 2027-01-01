/-
  AutoPrize (autoprize.org), problem linux-arch-x86-pkeys-alloc-pkru-fsm
  Accepted 2026-12-31, proof id 59837, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPkeySlot_mem (k : Nat) (l : List PkeySlot) (e : PkeySlot) (h : findPkeySlot k l = some e) : e ∈ l ∧ e.key = k := by
  induction l <;> first | grind [findPkeySlot] | grind (splits := 20) [findPkeySlot, Option.isSome]
theorem findPkeySlot_none (k : Nat) (l : List PkeySlot) (h : findPkeySlot k l = none) : ∀ e ∈ l, e.key ≠ k := by
  induction l <;> first | grind [findPkeySlot] | grind (splits := 20) [findPkeySlot, Option.isSome]
theorem findPkeySlot_isNone (k : Nat) (l : List PkeySlot) (h : (findPkeySlot k l).isSome = false) : findPkeySlot k l = none := by
  induction l <;> first | grind [findPkeySlot, Option.isSome] | grind (splits := 20) [findPkeySlot, Option.isSome, Option.isSome]
theorem findPkeySlot_uniq (l : List PkeySlot) (e : PkeySlot) (hn : NoDupKey l) (h : e ∈ l) : findPkeySlot e.key l = some e := by
  induction l <;> first | grind [findPkeySlot, NoDupKey] | grind (splits := 20) [findPkeySlot, NoDupKey, Option.isSome]
theorem updatePkeySlot_mem (k : Nat) (fn : PkeySlot → PkeySlot) (l : List PkeySlot) (x : PkeySlot) (h : x ∈ updatePkeySlot k fn l) : x ∈ l ∨ ∃ e, findPkeySlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPkeySlot, updatePkeySlot] | grind (splits := 20) [findPkeySlot, updatePkeySlot, Option.isSome]
theorem updatePkeySlot_same (k : Nat) (fn : PkeySlot → PkeySlot) (l : List PkeySlot) (hf : ∀ e, (fn e).key = e.key) : findPkeySlot k (updatePkeySlot k fn l) = (findPkeySlot k l).map fn := by
  induction l <;> first | grind [findPkeySlot, updatePkeySlot] | grind (splits := 20) [findPkeySlot, updatePkeySlot, Option.isSome]
theorem updatePkeySlot_other (k j : Nat) (fn : PkeySlot → PkeySlot) (l : List PkeySlot) (hf : ∀ e, (fn e).key = e.key) (h : j ≠ k) : findPkeySlot j (updatePkeySlot k fn l) = findPkeySlot j l := by
  induction l <;> first | grind [findPkeySlot, updatePkeySlot] | grind (splits := 20) [findPkeySlot, updatePkeySlot, Option.isSome]
theorem updatePkeySlot_memk (k : Nat) (fn : PkeySlot → PkeySlot) (l : List PkeySlot) (x : PkeySlot) (hf : ∀ e, (fn e).key = e.key) (hn : NoDupKey l) (h : x ∈ updatePkeySlot k fn l) : (x ∈ l ∧ x.key ≠ k) ∨ ∃ e, findPkeySlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPkeySlot, updatePkeySlot, NoDupKey, updatePkeySlot_mem, findPkeySlot_mem] | grind (splits := 20) [findPkeySlot, updatePkeySlot, NoDupKey, updatePkeySlot_mem, findPkeySlot_mem, Option.isSome]
theorem countAllocated_updatePkeySlot (k : Nat) (fn : PkeySlot → PkeySlot) (l : List PkeySlot) (e : PkeySlot) (h : findPkeySlot k l = some e) : countAllocated (updatePkeySlot k fn l) + ((if e.allocated then 1 else 0)) = countAllocated l + ((if (fn e).allocated then 1 else 0)) := by
  induction l <;> first | grind [findPkeySlot, updatePkeySlot, countAllocated] | grind (splits := 20) [findPkeySlot, updatePkeySlot, countAllocated, Option.isSome]
theorem countAllocated_findPkeySlot_le (k : Nat) (l : List PkeySlot) (e : PkeySlot) (h : findPkeySlot k l = some e) : ((if e.allocated then 1 else 0)) ≤ countAllocated l := by
  induction l <;> first | grind [findPkeySlot, countAllocated] | grind (splits := 20) [findPkeySlot, countAllocated, Option.isSome]
theorem updatePkeySlot_length (k : Nat) (fn : PkeySlot → PkeySlot) (l : List PkeySlot) : (updatePkeySlot k fn l).length = l.length := by
  induction l <;> first | grind [updatePkeySlot] | grind (splits := 20) [updatePkeySlot, Option.isSome]
theorem NoDupKey_updatePkeySlot (k : Nat) (fn : PkeySlot → PkeySlot) (l : List PkeySlot) (hf : ∀ e, (fn e).key = e.key) (h : NoDupKey l) : NoDupKey (updatePkeySlot k fn l) := by
  induction l <;> first | grind [updatePkeySlot, NoDupKey, findPkeySlot_mem, updatePkeySlot_mem] | grind (splits := 20) [updatePkeySlot, NoDupKey, findPkeySlot_mem, updatePkeySlot_mem, Option.isSome]
theorem countAllocated_append (l m : List PkeySlot) : countAllocated (l ++ m) = countAllocated l + countAllocated m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem NoDupKey_append (l : List PkeySlot) (a : PkeySlot) (h : NoDupKey l) (h2 : ∀ x ∈ l, x.key ≠ a.key) : NoDupKey (l ++ [a]) := by
  induction l <;> first | grind [NoDupKey] | grind (splits := 20) [NoDupKey, Option.isSome]
theorem NoDupKey_cat_key (l m : List PkeySlot) : NoDupKey (l ++ m) ↔ NoDupKey l ∧ NoDupKey m ∧ ∀ x ∈ l, ∀ y ∈ m, x.key ≠ y.key := by
  induction l <;> first | grind [NoDupKey] | grind (splits := 20) [NoDupKey, Option.isSome]
theorem findPkeySlot_gs (key : Nat) (l : List PkeySlot) (x : PkeySlot) (h : findPkeySlot key l = some x) : x ∈ l ∧ (x.key == key) := by
  induction l <;> first | grind [findPkeySlot] | grind (splits := 20) [findPkeySlot, Option.isSome]
theorem findPkeySlot_gn (key : Nat) (l : List PkeySlot) (h : findPkeySlot key l = none) : ∀ x ∈ l, ¬(x.key == key) := by
  induction l <;> first | grind [findPkeySlot] | grind (splits := 20) [findPkeySlot, Option.isSome]
theorem countAllocated_app_add  (l m : List PkeySlot) : countAllocated  (l ++ m) = countAllocated  l + countAllocated  m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem NoDupKey_n_hh (l : List PkeySlot) : (NoDupKey l) ↔ (l.map (·.key)).Nodup := by
  induction l with
  | nil => simp [NoDupKey]
  | cons a0 t ih => simp only [NoDupKey, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupKey_ap_id (a : PkeySlot) (l : List PkeySlot) (h : NoDupKey l) (h2 : ∀ x ∈ l, x.key ≠ a.key) : NoDupKey (l ++ [a]) := by
  rw [NoDupKey_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePkeySlot_key_s_hh (key : Nat) (f : PkeySlot → PkeySlot) (l : List PkeySlot) (hf_f : ∀ x, (f x).key = x.key) : ((updatePkeySlot key f l).map (·.key)).Sublist (l.map (·.key)) := by
  induction l with
  | nil => simp [updatePkeySlot]
  | cons a0 t ih =>
    simp only [updatePkeySlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupKey_updatePkeySlot_id (key : Nat) (f : PkeySlot → PkeySlot) (l : List PkeySlot) (hf_f : ∀ x, (f x).key = x.key) (h : NoDupKey l) : NoDupKey (updatePkeySlot key f l) := by
  rw [NoDupKey_n_hh] at h ⊢; exact h.sublist (updatePkeySlot_key_s_hh key f l hf_f)
theorem countAllocated_findPkeySlot_fle  (k0 : Nat) (l0 : List PkeySlot) (e0 : PkeySlot) (h : findPkeySlot k0 l0 = some e0) : (if e0.allocated then 1 else 0) ≤ countAllocated l0 := by
  induction l0 with
  | nil => simp [findPkeySlot] at h
  | cons a0 t0 ih =>
    simp only [findPkeySlot] at h; split at h
    · cases h; simp only [countAllocated]; omega
    · have := ih h; simp only [countAllocated]; omega
theorem fe (k : Nat) (l : List PkeySlot) (hu : NoDupKey l) (h : findFreeKey l = some k) : ∃ e, findPkeySlot k l = some e ∧ e.allocated = false ∧ e ∈ l ∧ e.key = k := by
  induction l with
  | nil => simp [findFreeKey] at h
  | cons a t ih =>
    simp only [findFreeKey] at h; split at h
    · rename_i c; simp at c h; exact ⟨a, by simp [findPkeySlot, h], c, by simp, h⟩
    · obtain ⟨e, h1, h2, h3, hk⟩ := ih hu.2 h
      have := hu.1 e h3
      refine ⟨e, ?_, h2, by simp [h3], hk⟩
      simp only [findPkeySlot]; rw [if_neg (by simp; omega)]; exact h1
theorem cl (l : List PkeySlot) : countAllocated l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [countAllocated, List.length_cons]; split <;> omega
theorem cf (k : Nat) (l : List PkeySlot) (h : findFreeKey l = some k) : countAllocated l + 1 ≤ l.length := by
  induction l with
  | nil => simp [findFreeKey] at h
  | cons a t ih =>
    simp only [findFreeKey] at h; simp only [countAllocated, List.length_cons]; have := cl t
    cases e : a.allocated <;> simp [e] at h ⊢
    · omega
    · have := ih h; omega
theorem uq (l : List PkeySlot) (x y : PkeySlot) (hu : NoDupKey l) (hx : x ∈ l) (hy : y ∈ l) (h : x.key = y.key) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    have u := hu.1
    rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
    · rw [p, q]
    · exact absurd (p ▸ h) (u y q)
    · exact absurd (q ▸ h.symm) (u x p)
    · exact ih hu.2 p q
theorem uo (j : Nat) (f : PkeySlot → PkeySlot) (l : List PkeySlot) (x : PkeySlot) (hx : x ∈ l) (h : x.key ≠ j) : x ∈ updatePkeySlot j f l := by
  induction l with
  | nil => simp at hx
  | cons a t ih => simp only [updatePkeySlot]; split <;> grind
theorem ck (l : List PkeySlot) (x : PkeySlot) (hx : x ∈ l) (h : x.allocated = true) : 1 ≤ countAllocated l := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [countAllocated]; rcases List.mem_cons.1 hx with rfl | hx
    · simp [h]
    · have := ih hx; omega
--nohint cl

theorem step_ok (s : PkeyState) (op : PkeyOp) (h : ValidPkey s) : ValidPkey (stepPkey s op) := by
  simp only [ValidPkey] at h
  cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPkey]); (repeat' apply And.intro) <;> first | omega | grind [ValidPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck] | ((try have q0 := countAllocated_findPkeySlot_fle (h := by assumption) ..); first | omega | grind [ValidPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]) | grind (splits := 20) [ValidPkey, Option.isSome, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]) | ((skip) <;> grind [ValidPkey, Option.isSome, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]) | (simp_all [Option.isSome]; grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]) | grind (splits := 25) (ematch := 10) [ValidPkey, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
theorem run_ok (ops : List PkeyOp) : ∀ s, ValidPkey s → ValidPkey (runPkey s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPkey (initPkey ) := by
  first | (simp [ValidPkey, initPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done) | grind [ValidPkey, initPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck] | (simp [ValidPkey, initPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; omega)
theorem reach_ok  (ops : List PkeyOp) : ValidPkey (runPkey (initPkey ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPkey (initPkey ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPkey, initPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done) | grind [ValidPkey, initPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck] | (simp [ValidPkey, initPkey, mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPkey]) <;> (repeat' split) <;> first | rfl | grind [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]))
  · rfl
  · rfl
  · rfl
  · rfl
  · (simp_all [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, initPkey, stepPkey, runPkey, ValidPkey, pkeyWitnessTrace, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done)
  · (simp_all [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, initPkey, stepPkey, runPkey, ValidPkey, pkeyWitnessTrace, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done)
  · (simp_all [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, initPkey, stepPkey, runPkey, ValidPkey, pkeyWitnessTrace, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done)
  · (simp_all [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, initPkey, stepPkey, runPkey, ValidPkey, pkeyWitnessTrace, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done)
  · (simp_all [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, initPkey, stepPkey, runPkey, ValidPkey, pkeyWitnessTrace, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done)
  · (simp_all [mkPkeySlots, findFreeKey, findPkeySlot, updatePkeySlot, countAllocated, NoDupKey, initPkey, stepPkey, runPkey, ValidPkey, pkeyWitnessTrace, findPkeySlot_mem, findPkeySlot_none, findPkeySlot_isNone, findPkeySlot_uniq, updatePkeySlot_mem, updatePkeySlot_same, updatePkeySlot_other, updatePkeySlot_memk, countAllocated_updatePkeySlot, countAllocated_findPkeySlot_le, updatePkeySlot_length, NoDupKey_updatePkeySlot, countAllocated_append, NoDupKey_append, NoDupKey_cat_key, findPkeySlot_gs, findPkeySlot_gn, countAllocated_app_add, NoDupKey_ap_id, NoDupKey_updatePkeySlot_id, countAllocated_findPkeySlot_fle, fe, cf, uq, uo, ck]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
