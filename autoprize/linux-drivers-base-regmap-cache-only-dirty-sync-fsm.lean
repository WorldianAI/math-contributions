/-
  AutoPrize (autoprize.org), problem linux-drivers-base-regmap-cache-only-dirty-sync-fsm
  Accepted 2026-12-31, proof id 59764, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findReg_mem (k : Nat) (l : List RegSlot) (e : RegSlot) (h : findReg k l = some e) : e ∈ l ∧ e.addr = k := by
  induction l <;> first | grind [findReg] | grind (splits := 20) [findReg, Option.isSome]
theorem findReg_none (k : Nat) (l : List RegSlot) (h : findReg k l = none) : ∀ e ∈ l, e.addr ≠ k := by
  induction l <;> first | grind [findReg] | grind (splits := 20) [findReg, Option.isSome]
theorem findReg_isNone (k : Nat) (l : List RegSlot) (h : (findReg k l).isSome = false) : findReg k l = none := by
  induction l <;> first | grind [findReg, Option.isSome] | grind (splits := 20) [findReg, Option.isSome, Option.isSome]
theorem updateReg_mem (k : Nat) (fn : RegSlot → RegSlot) (l : List RegSlot) (x : RegSlot) (h : x ∈ updateReg k fn l) : x ∈ l ∨ ∃ e, findReg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findReg, updateReg] | grind (splits := 20) [findReg, updateReg, Option.isSome]
theorem updateReg_same (k : Nat) (fn : RegSlot → RegSlot) (l : List RegSlot) (hf : ∀ e, (fn e).addr = e.addr) : findReg k (updateReg k fn l) = (findReg k l).map fn := by
  induction l <;> first | grind [findReg, updateReg] | grind (splits := 20) [findReg, updateReg, Option.isSome]
theorem updateReg_other (k j : Nat) (fn : RegSlot → RegSlot) (l : List RegSlot) (hf : ∀ e, (fn e).addr = e.addr) (h : j ≠ k) : findReg j (updateReg k fn l) = findReg j l := by
  induction l <;> first | grind [findReg, updateReg] | grind (splits := 20) [findReg, updateReg, Option.isSome]
theorem countDirty_updateReg (k : Nat) (fn : RegSlot → RegSlot) (l : List RegSlot) (e : RegSlot) (h : findReg k l = some e) : countDirty (updateReg k fn l) + ((if e.dirty then 1 else 0)) = countDirty l + ((if (fn e).dirty then 1 else 0)) := by
  induction l <;> first | grind [findReg, updateReg, countDirty] | grind (splits := 20) [findReg, updateReg, countDirty, Option.isSome]
theorem countDirty_findReg_le (k : Nat) (l : List RegSlot) (e : RegSlot) (h : findReg k l = some e) : ((if e.dirty then 1 else 0)) ≤ countDirty l := by
  induction l <;> first | grind [findReg, countDirty] | grind (splits := 20) [findReg, countDirty, Option.isSome]
theorem updateReg_length (k : Nat) (fn : RegSlot → RegSlot) (l : List RegSlot) : (updateReg k fn l).length = l.length := by
  induction l <;> first | grind [updateReg] | grind (splits := 20) [updateReg, Option.isSome]
theorem countDirty_append (l m : List RegSlot) : countDirty (l ++ m) = countDirty l + countDirty m := by
  induction l <;> first | grind [countDirty] | grind (splits := 20) [countDirty, Option.isSome]
theorem flushDirtyRegs_len_le  (l : List RegSlot) : (flushDirtyRegs  l).length ≤ l.length := by
  induction l <;> first | grind [flushDirtyRegs] | grind (splits := 20) [flushDirtyRegs, Option.isSome]
theorem flushDirtyRegs_len_eq  (l : List RegSlot) : (flushDirtyRegs  l).length = l.length := by
  induction l <;> first | grind [flushDirtyRegs] | grind (splits := 20) [flushDirtyRegs, Option.isSome]
theorem countDirty_flushDirtyRegs_le  (l : List RegSlot) : countDirty (flushDirtyRegs  l) ≤ countDirty l := by
  induction l <;> first | grind [flushDirtyRegs, countDirty] | grind (splits := 20) [flushDirtyRegs, countDirty, Option.isSome]
theorem findReg_gs (addr : Nat) (l : List RegSlot) (x : RegSlot) (h : findReg addr l = some x) : x ∈ l ∧ (x.addr == addr) := by
  induction l <;> first | grind [findReg] | grind (splits := 20) [findReg, Option.isSome]
theorem findReg_gn (addr : Nat) (l : List RegSlot) (h : findReg addr l = none) : ∀ x ∈ l, ¬(x.addr == addr) := by
  induction l <;> first | grind [findReg] | grind (splits := 20) [findReg, Option.isSome]
theorem countDirty_app_add  (l m : List RegSlot) : countDirty  (l ++ m) = countDirty  l + countDirty  m := by
  induction l <;> first | grind [countDirty] | grind (splits := 20) [countDirty, Option.isSome]
theorem noDupRegs_n_hh (l : List RegSlot) : (noDupRegs l) ↔ (l.map (·.addr)).Nodup := by
  induction l with
  | nil => simp [noDupRegs]
  | cons a0 t ih => simp only [noDupRegs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupRegs_ap_id (a : RegSlot) (l : List RegSlot) (h : noDupRegs l) (h2 : ∀ x ∈ l, x.addr ≠ a.addr) : noDupRegs (l ++ [a]) := by
  rw [noDupRegs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateReg_addr_s_hh (addr : Nat) (f : RegSlot → RegSlot) (l : List RegSlot) (hf_f : ∀ x, (f x).addr = x.addr) : ((updateReg addr f l).map (·.addr)).Sublist (l.map (·.addr)) := by
  induction l with
  | nil => simp [updateReg]
  | cons a0 t ih =>
    simp only [updateReg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupRegs_updateReg_id (addr : Nat) (f : RegSlot → RegSlot) (l : List RegSlot) (hf_f : ∀ x, (f x).addr = x.addr) (h : noDupRegs l) : noDupRegs (updateReg addr f l) := by
  rw [noDupRegs_n_hh] at h ⊢; exact h.sublist (updateReg_addr_s_hh addr f l hf_f)
theorem flushDirtyRegs_addr_s_hh  (l : List RegSlot) : ((flushDirtyRegs l).map (·.addr)).Sublist (l.map (·.addr)) := by
  induction l with
  | nil => simp [flushDirtyRegs]
  | cons a0 t ih =>
    simp only [flushDirtyRegs, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupRegs_flushDirtyRegs_id  (l : List RegSlot) (h : noDupRegs l) : noDupRegs (flushDirtyRegs l) := by
  rw [noDupRegs_n_hh] at h ⊢; exact h.sublist (flushDirtyRegs_addr_s_hh  l)
theorem countDirty_findReg_fle  (k0 : Nat) (l0 : List RegSlot) (e0 : RegSlot) (h : findReg k0 l0 = some e0) : (if e0.dirty then 1 else 0) ≤ countDirty l0 := by
  induction l0 with
  | nil => simp [findReg] at h
  | cons a0 t0 ih =>
    simp only [findReg] at h; split at h
    · cases h; simp only [countDirty]; omega
    · have := ih h; simp only [countDirty]; omega
--w104
theorem um (k : Nat) (f : RegSlot → RegSlot) (l : List RegSlot) (hf : ∀ x, (f x).addr = x.addr) : ∀ x ∈ updateReg k f l, ∃ y ∈ l, x.addr = y.addr ∧ (x = y ∨ x = f y) := by
  induction l with
  | nil => simp [updateReg]
  | cons a t ih => intro x hx; simp only [updateReg] at hx; split at hx <;> rcases List.mem_cons.1 hx with q | q
                   · exact ⟨a, by simp, by rw [q, hf], Or.inr q⟩
                   · exact ⟨x, by simp [q], rfl, Or.inl rfl⟩
                   · exact ⟨a, by simp, by rw [q], Or.inl q⟩
                   · obtain ⟨y, h1, h2⟩ := ih x q; exact ⟨y, by simp [h1], h2⟩
theorem un (k : Nat) (f : RegSlot → RegSlot) (l : List RegSlot) (hf : ∀ x, (f x).addr = x.addr) (h : noDupRegs l) : noDupRegs (updateReg k f l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [updateReg]; split
                   · exact ⟨fun x hx => by rw [hf]; exact h.1 x hx, h.2⟩
                   · refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2, _⟩ := um _ _ _ hf x hx; rw [h2]; exact h.1 y h1
theorem fl (l : List RegSlot) : ∀ x ∈ flushDirtyRegs l, ∃ y ∈ l, x.addr = y.addr ∧ ((y.dirty = false ∧ x = y) ∨ (y.dirty = true ∧ x = { y with hwVal := y.cacheVal, dirty := false })) := by
  induction l with
  | nil => simp [flushDirtyRegs]
  | cons a t ih => intro x hx; simp only [flushDirtyRegs] at hx; rcases List.mem_cons.1 hx with q | q
                   · refine ⟨a, by simp, ?_⟩; rw [q]; cases c : a.dirty <;> simp
                   · obtain ⟨y, h1, h2⟩ := ih x q; exact ⟨y, by simp [h1], h2⟩
theorem fn (l : List RegSlot) (h : noDupRegs l) : noDupRegs (flushDirtyRegs l) := by
  induction l with
  | nil => exact h
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2, _⟩ := fl _ x hx; have := h.1 y h1; rw [h2]; split <;> exact this
--nohint um
--nohint un
--stepalt refine un _ _ _ ?_ h.1; intro x; rfl


theorem step_ok (s : RegmapState) (op : RegmapOp) (h : ValidRegmap s) : ValidRegmap (stepRegmap s op) := by
  simp only [ValidRegmap] at h
  cases op <;> (try simp only [stepRegmap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRegmap]); (repeat' apply And.intro) <;> first | omega | (refine un _ _ _ ?_ h.1; intro x; rfl) | grind [ValidRegmap, mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn] | ((try have q0 := countDirty_findReg_fle (h := by assumption) ..); first | omega | grind [ValidRegmap, mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]) | grind (splits := 20) [ValidRegmap, Option.isSome, mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn, cases CacheType] | (simp_all; done) | ((cases hq0 : s.cacheType) <;> simp_all [Option.isSome] <;> grind [ValidRegmap, mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn, cases CacheType]) | ((cases hq0 : s.cacheType) <;> grind [ValidRegmap, Option.isSome, mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn, cases CacheType]) | (simp_all [Option.isSome]; grind [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]) | grind (splits := 25) (ematch := 10) [ValidRegmap, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn, cases CacheType]))
theorem run_ok (ops : List RegmapOp) : ∀ s, ValidRegmap s → ValidRegmap (runRegmap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem mk (n : Nat) : noDupRegs (mkRegSlots n) ∧ ∀ x ∈ mkRegSlots n, x.addr < n ∧ x.cached = false ∧ x.dirty = false := by
  induction n with
  | zero => exact ⟨trivial, by simp [mkRegSlots]⟩
  | succ n ih => refine ⟨⟨fun x hx => ?_, ih.1⟩, fun x hx => ?_⟩
                 · have := (ih.2 x hx).1; simp only [ne_eq]; omega
                 · simp only [mkRegSlots] at hx; rcases List.mem_cons.1 hx with e | e
                   · rw [e]; exact ⟨Nat.lt_succ_self _, rfl, rfl⟩
                   · have := ih.2 x e; exact ⟨by omega, this.2⟩
theorem inv (c : CacheType) (n : Nat) : ValidRegmap (initRegmap c n) := by
  have q := mk n; refine ⟨q.1, fun x hx h => ?_, fun x hx h => ?_, Nat.le_refl _⟩ <;> have := q.2 x hx <;> simp_all
theorem cd (l : List RegSlot) : countDirty (flushDirtyRegs l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [flushDirtyRegs, countDirty, ih]; split <;> simp_all
--nohint mk
--nohint inv
--nohint cd

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i c n ops
    exact run_ok ops _ (inv c n)
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · rename_i s hv h
    simp [stepRegmap, h, cd]
  · grind [ValidRegmap, stepRegmap, mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · (simp_all [mkRegSlots, findReg, updateReg, noDupRegs, countDirty, flushDirtyRegs, initRegmap, stepRegmap, runRegmap, ValidRegmap, regmapWitnessTrace, findReg_mem, findReg_none, findReg_isNone, updateReg_mem, updateReg_same, updateReg_other, countDirty_updateReg, countDirty_findReg_le, updateReg_length, countDirty_append, flushDirtyRegs_len_le, flushDirtyRegs_len_eq, countDirty_flushDirtyRegs_le, findReg_gs, findReg_gn, countDirty_app_add, noDupRegs_ap_id, noDupRegs_updateReg_id, noDupRegs_flushDirtyRegs_id, countDirty_findReg_fle, fl, fn]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
