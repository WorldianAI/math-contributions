/-
  AutoPrize (autoprize.org), problem linux-block-iocost-vrate-weight-donate-fsm
  Accepted 2026-12-31, proof id 59728, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCg_mem (k : Nat) (l : List IoCg) (e : IoCg) (h : findCg k l = some e) : e ∈ l ∧ e.cgId = k := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem findCg_none (k : Nat) (l : List IoCg) (h : findCg k l = none) : ∀ e ∈ l, e.cgId ≠ k := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem findCg_isNone (k : Nat) (l : List IoCg) (h : (findCg k l).isSome = false) : findCg k l = none := by
  induction l <;> first | grind [findCg, Option.isSome] | grind (splits := 20) [findCg, Option.isSome, Option.isSome]
theorem updateCg_mem (k : Nat) (fn : IoCg → IoCg) (l : List IoCg) (x : IoCg) (h : x ∈ updateCg k fn l) : x ∈ l ∨ ∃ e, findCg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCg, updateCg] | grind (splits := 20) [findCg, updateCg, Option.isSome]
theorem updateCg_same (k : Nat) (fn : IoCg → IoCg) (l : List IoCg) (hf : ∀ e, (fn e).cgId = e.cgId) : findCg k (updateCg k fn l) = (findCg k l).map fn := by
  induction l <;> first | grind [findCg, updateCg] | grind (splits := 20) [findCg, updateCg, Option.isSome]
theorem updateCg_other (k j : Nat) (fn : IoCg → IoCg) (l : List IoCg) (hf : ∀ e, (fn e).cgId = e.cgId) (h : j ≠ k) : findCg j (updateCg k fn l) = findCg j l := by
  induction l <;> first | grind [findCg, updateCg] | grind (splits := 20) [findCg, updateCg, Option.isSome]
theorem sumActiveWeight_updateCg (k : Nat) (fn : IoCg → IoCg) (l : List IoCg) (e : IoCg) (h : findCg k l = some e) : sumActiveWeight (updateCg k fn l) + ((if e.active then e.weight else 0)) = sumActiveWeight l + ((if (fn e).active then (fn e).weight else 0)) := by
  induction l <;> first | grind [findCg, updateCg, sumActiveWeight] | grind (splits := 20) [findCg, updateCg, sumActiveWeight, Option.isSome]
theorem sumActiveInuse_updateCg (k : Nat) (fn : IoCg → IoCg) (l : List IoCg) (e : IoCg) (h : findCg k l = some e) : sumActiveInuse (updateCg k fn l) + ((if e.active then e.inuse else 0)) = sumActiveInuse l + ((if (fn e).active then (fn e).inuse else 0)) := by
  induction l <;> first | grind [findCg, updateCg, sumActiveInuse] | grind (splits := 20) [findCg, updateCg, sumActiveInuse, Option.isSome]
theorem sumActiveWeight_findCg_le (k : Nat) (l : List IoCg) (e : IoCg) (h : findCg k l = some e) : ((if e.active then e.weight else 0)) ≤ sumActiveWeight l := by
  induction l <;> first | grind [findCg, sumActiveWeight] | grind (splits := 20) [findCg, sumActiveWeight, Option.isSome]
theorem sumActiveInuse_findCg_le (k : Nat) (l : List IoCg) (e : IoCg) (h : findCg k l = some e) : ((if e.active then e.inuse else 0)) ≤ sumActiveInuse l := by
  induction l <;> first | grind [findCg, sumActiveInuse] | grind (splits := 20) [findCg, sumActiveInuse, Option.isSome]
theorem updateCg_length (k : Nat) (fn : IoCg → IoCg) (l : List IoCg) : (updateCg k fn l).length = l.length := by
  induction l <;> first | grind [updateCg] | grind (splits := 20) [updateCg, Option.isSome]
theorem sumActiveWeight_append (l m : List IoCg) : sumActiveWeight (l ++ m) = sumActiveWeight l + sumActiveWeight m := by
  induction l <;> first | grind [sumActiveWeight] | grind (splits := 20) [sumActiveWeight, Option.isSome]
theorem sumActiveInuse_append (l m : List IoCg) : sumActiveInuse (l ++ m) = sumActiveInuse l + sumActiveInuse m := by
  induction l <;> first | grind [sumActiveInuse] | grind (splits := 20) [sumActiveInuse, Option.isSome]
theorem findCg_gs (cid : Nat) (l : List IoCg) (x : IoCg) (h : findCg cid l = some x) : x ∈ l ∧ (x.cgId == cid) := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem findCg_gn (cid : Nat) (l : List IoCg) (h : findCg cid l = none) : ∀ x ∈ l, ¬(x.cgId == cid) := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem sumActiveWeight_app_add  (l m : List IoCg) : sumActiveWeight  (l ++ m) = sumActiveWeight  l + sumActiveWeight  m := by
  induction l <;> first | grind [sumActiveWeight] | grind (splits := 20) [sumActiveWeight, Option.isSome]
theorem sumActiveInuse_app_add  (l m : List IoCg) : sumActiveInuse  (l ++ m) = sumActiveInuse  l + sumActiveInuse  m := by
  induction l <;> first | grind [sumActiveInuse] | grind (splits := 20) [sumActiveInuse, Option.isSome]
theorem noDupCgs_n_hh (l : List IoCg) : (noDupCgs l) ↔ (l.map (·.cgId)).Nodup := by
  induction l with
  | nil => simp [noDupCgs]
  | cons a0 t ih => simp only [noDupCgs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupCgs_ap_id (a : IoCg) (l : List IoCg) (h : noDupCgs l) (h2 : ∀ x ∈ l, x.cgId ≠ a.cgId) : noDupCgs (l ++ [a]) := by
  rw [noDupCgs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateCg_cgId_s_hh (cid : Nat) (f : IoCg → IoCg) (l : List IoCg) (hf_f : ∀ x, (f x).cgId = x.cgId) : ((updateCg cid f l).map (·.cgId)).Sublist (l.map (·.cgId)) := by
  induction l with
  | nil => simp [updateCg]
  | cons a0 t ih =>
    simp only [updateCg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupCgs_updateCg_id (cid : Nat) (f : IoCg → IoCg) (l : List IoCg) (hf_f : ∀ x, (f x).cgId = x.cgId) (h : noDupCgs l) : noDupCgs (updateCg cid f l) := by
  rw [noDupCgs_n_hh] at h ⊢; exact h.sublist (updateCg_cgId_s_hh cid f l hf_f)
theorem sumActiveWeight_findCg_fle  (k0 : Nat) (l0 : List IoCg) (e0 : IoCg) (h : findCg k0 l0 = some e0) : (if e0.active then e0.weight else 0) ≤ sumActiveWeight l0 := by
  induction l0 with
  | nil => simp [findCg] at h
  | cons a0 t0 ih =>
    simp only [findCg] at h; split at h
    · cases h; simp only [sumActiveWeight]; omega
    · have := ih h; simp only [sumActiveWeight]; omega
theorem sumActiveInuse_findCg_fle  (k0 : Nat) (l0 : List IoCg) (e0 : IoCg) (h : findCg k0 l0 = some e0) : (if e0.active then e0.inuse else 0) ≤ sumActiveInuse l0 := by
  induction l0 with
  | nil => simp [findCg] at h
  | cons a0 t0 ih =>
    simp only [findCg] at h; split at h
    · cases h; simp only [sumActiveInuse]; omega
    · have := ih h; simp only [sumActiveInuse]; omega
theorem mn (v : Nat) (l : List IoCg) (h : noDupCgs l) : noDupCgs (l.map (fun c => if c.active then { c with debt := c.vtime - v } else c)) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 hx
    have q := h.1 y h1; rw [← h2]
    have e : ∀ c : IoCg, (if c.active then { c with debt := c.vtime - v } else c).cgId = c.cgId := by intro c; split <;> rfl
    rw [e, e]; exact q
theorem mw (v : Nat) (l : List IoCg) : sumActiveWeight (l.map (fun c => if c.active then { c with debt := c.vtime - v } else c)) = sumActiveWeight l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumActiveWeight, ih]; cases h : a.active <;> simp [h]
theorem mi (v : Nat) (l : List IoCg) : sumActiveInuse (l.map (fun c => if c.active then { c with debt := c.vtime - v } else c)) = sumActiveInuse l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumActiveInuse, ih]; cases h : a.active <;> simp [h]
--stepalt exact mn _ _ h.2.2.1
--stepalt exact h.2.2.2.2.1.trans (mw _ _).symm
--stepalt exact h.2.2.2.2.2.1.trans (mi _ _).symm
--nohint mn
--nohint mw
--nohint mi

theorem step_ok (s : IocostState) (op : IocostOp) (h : ValidIocost s) : ValidIocost (stepIocost s op) := by
  simp only [ValidIocost] at h
  cases op <;> (try simp only [stepIocost]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIocost]); (repeat' apply And.intro) <;> first | omega | (exact mn _ _ h.2.2.1) | (exact h.2.2.2.2.1.trans (mw _ _).symm) | (exact h.2.2.2.2.2.1.trans (mi _ _).symm) | grind [ValidIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle] | grind (splits := 20) [ValidIocost, Option.isSome, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]) | ((skip) <;> grind [ValidIocost, Option.isSome, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]) | (simp_all [Option.isSome]; grind [vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]) | grind (splits := 25) (ematch := 10) [ValidIocost, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]))
theorem run_ok (ops : List IocostOp) : ∀ s, ValidIocost s → ValidIocost (runIocost s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (debtCap : Nat) : ValidIocost (initIocost debtCap) := by
  first | (simp [ValidIocost, initIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]; done) | grind [ValidIocost, initIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle] | (simp [ValidIocost, initIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]; omega)
theorem reach_ok (debtCap : Nat) (ops : List IocostOp) : ValidIocost (runIocost (initIocost debtCap) ops) := run_ok ops _ (init_ok debtCap)
grind_pattern reach_ok => runIocost (initIocost debtCap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIocost, initIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]; done) | grind [ValidIocost, initIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle] | (simp [ValidIocost, initIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]; omega))
  · grind [ValidIocost, stepIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]
  · grind [ValidIocost, stepIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]
  · rfl
  · rfl
  · grind [ValidIocost, stepIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]
  · grind [ValidIocost, stepIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]
  · (simp_all [vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, initIocost, stepIocost, runIocost, ValidIocost, iocostWitnessTrace, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]; done)
  · (simp_all [vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, initIocost, stepIocost, runIocost, ValidIocost, iocostWitnessTrace, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]; done)
  · grind [ValidIocost, stepIocost, vrateMin, vrateMax, vrateInit, minWeight, maxWeight, findCg, updateCg, noDupCgs, sumActiveWeight, sumActiveInuse, findCg_mem, findCg_none, findCg_isNone, updateCg_mem, updateCg_same, updateCg_other, sumActiveWeight_updateCg, sumActiveInuse_updateCg, sumActiveWeight_findCg_le, sumActiveInuse_findCg_le, updateCg_length, sumActiveWeight_append, sumActiveInuse_append, findCg_gs, findCg_gn, sumActiveWeight_app_add, sumActiveInuse_app_add, noDupCgs_ap_id, noDupCgs_updateCg_id, sumActiveWeight_findCg_fle, sumActiveInuse_findCg_fle]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
