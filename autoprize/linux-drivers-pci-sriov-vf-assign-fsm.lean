/-
  AutoPrize (autoprize.org), problem linux-drivers-pci-sriov-vf-assign-fsm
  Accepted 2026-12-31, proof id 59789, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVf_mem (k : Nat) (l : List VfSlot) (e : VfSlot) (h : findVf k l = some e) : e ∈ l ∧ e.vfId = k := by
  induction l <;> first | grind [findVf] | grind (splits := 20) [findVf, Option.isSome]
theorem findVf_none (k : Nat) (l : List VfSlot) (h : findVf k l = none) : ∀ e ∈ l, e.vfId ≠ k := by
  induction l <;> first | grind [findVf] | grind (splits := 20) [findVf, Option.isSome]
theorem findVf_isNone (k : Nat) (l : List VfSlot) (h : (findVf k l).isSome = false) : findVf k l = none := by
  induction l <;> first | grind [findVf, Option.isSome] | grind (splits := 20) [findVf, Option.isSome, Option.isSome]
theorem findVf_uniq (l : List VfSlot) (e : VfSlot) (hn : NoDupVfId l) (h : e ∈ l) : findVf e.vfId l = some e := by
  induction l <;> first | grind [findVf, NoDupVfId] | grind (splits := 20) [findVf, NoDupVfId, Option.isSome]
theorem updateVf_mem (k : Nat) (fn : VfSlot → VfSlot) (l : List VfSlot) (x : VfSlot) (h : x ∈ updateVf k fn l) : x ∈ l ∨ ∃ e, findVf k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVf, updateVf] | grind (splits := 20) [findVf, updateVf, Option.isSome]
theorem updateVf_same (k : Nat) (fn : VfSlot → VfSlot) (l : List VfSlot) (hf : ∀ e, (fn e).vfId = e.vfId) : findVf k (updateVf k fn l) = (findVf k l).map fn := by
  induction l <;> first | grind [findVf, updateVf] | grind (splits := 20) [findVf, updateVf, Option.isSome]
theorem updateVf_other (k j : Nat) (fn : VfSlot → VfSlot) (l : List VfSlot) (hf : ∀ e, (fn e).vfId = e.vfId) (h : j ≠ k) : findVf j (updateVf k fn l) = findVf j l := by
  induction l <;> first | grind [findVf, updateVf] | grind (splits := 20) [findVf, updateVf, Option.isSome]
theorem updateVf_memk (k : Nat) (fn : VfSlot → VfSlot) (l : List VfSlot) (x : VfSlot) (hf : ∀ e, (fn e).vfId = e.vfId) (hn : NoDupVfId l) (h : x ∈ updateVf k fn l) : (x ∈ l ∧ x.vfId ≠ k) ∨ ∃ e, findVf k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVf, updateVf, NoDupVfId, updateVf_mem, findVf_mem] | grind (splits := 20) [findVf, updateVf, NoDupVfId, updateVf_mem, findVf_mem, Option.isSome]
theorem countAssigned_updateVf (k : Nat) (fn : VfSlot → VfSlot) (l : List VfSlot) (e : VfSlot) (h : findVf k l = some e) : countAssigned (updateVf k fn l) + ((if e.assigned then 1 else 0)) = countAssigned l + ((if (fn e).assigned then 1 else 0)) := by
  induction l <;> first | grind [findVf, updateVf, countAssigned] | grind (splits := 20) [findVf, updateVf, countAssigned, Option.isSome]
theorem countAssigned_findVf_le (k : Nat) (l : List VfSlot) (e : VfSlot) (h : findVf k l = some e) : ((if e.assigned then 1 else 0)) ≤ countAssigned l := by
  induction l <;> first | grind [findVf, countAssigned] | grind (splits := 20) [findVf, countAssigned, Option.isSome]
theorem updateVf_length (k : Nat) (fn : VfSlot → VfSlot) (l : List VfSlot) : (updateVf k fn l).length = l.length := by
  induction l <;> first | grind [updateVf] | grind (splits := 20) [updateVf, Option.isSome]
theorem NoDupVfId_updateVf (k : Nat) (fn : VfSlot → VfSlot) (l : List VfSlot) (hf : ∀ e, (fn e).vfId = e.vfId) (h : NoDupVfId l) : NoDupVfId (updateVf k fn l) := by
  induction l <;> first | grind [updateVf, NoDupVfId, findVf_mem, updateVf_mem] | grind (splits := 20) [updateVf, NoDupVfId, findVf_mem, updateVf_mem, Option.isSome]
theorem countAssigned_append (l m : List VfSlot) : countAssigned (l ++ m) = countAssigned l + countAssigned m := by
  induction l <;> first | grind [countAssigned] | grind (splits := 20) [countAssigned, Option.isSome]
theorem NoDupVfId_append (l : List VfSlot) (a : VfSlot) (h : NoDupVfId l) (h2 : ∀ x ∈ l, x.vfId ≠ a.vfId) : NoDupVfId (l ++ [a]) := by
  induction l <;> first | grind [NoDupVfId] | grind (splits := 20) [NoDupVfId, Option.isSome]
theorem NoDupVfId_cat_vfId (l m : List VfSlot) : NoDupVfId (l ++ m) ↔ NoDupVfId l ∧ NoDupVfId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.vfId ≠ y.vfId := by
  induction l <;> first | grind [NoDupVfId] | grind (splits := 20) [NoDupVfId, Option.isSome]
theorem findVf_gs (vid : Nat) (l : List VfSlot) (x : VfSlot) (h : findVf vid l = some x) : x ∈ l ∧ (x.vfId == vid) := by
  induction l <;> first | grind [findVf] | grind (splits := 20) [findVf, Option.isSome]
theorem findVf_gn (vid : Nat) (l : List VfSlot) (h : findVf vid l = none) : ∀ x ∈ l, ¬(x.vfId == vid) := by
  induction l <;> first | grind [findVf] | grind (splits := 20) [findVf, Option.isSome]
theorem countAssigned_app_add  (l m : List VfSlot) : countAssigned  (l ++ m) = countAssigned  l + countAssigned  m := by
  induction l <;> first | grind [countAssigned] | grind (splits := 20) [countAssigned, Option.isSome]
theorem NoDupVfId_n_hh (l : List VfSlot) : (NoDupVfId l) ↔ (l.map (·.vfId)).Nodup := by
  induction l with
  | nil => simp [NoDupVfId]
  | cons a0 t ih => simp only [NoDupVfId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupVfId_ap_id (a : VfSlot) (l : List VfSlot) (h : NoDupVfId l) (h2 : ∀ x ∈ l, x.vfId ≠ a.vfId) : NoDupVfId (l ++ [a]) := by
  rw [NoDupVfId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateVf_vfId_s_hh (vid : Nat) (f : VfSlot → VfSlot) (l : List VfSlot) (hf_f : ∀ x, (f x).vfId = x.vfId) : ((updateVf vid f l).map (·.vfId)).Sublist (l.map (·.vfId)) := by
  induction l with
  | nil => simp [updateVf]
  | cons a0 t ih =>
    simp only [updateVf, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupVfId_updateVf_id (vid : Nat) (f : VfSlot → VfSlot) (l : List VfSlot) (hf_f : ∀ x, (f x).vfId = x.vfId) (h : NoDupVfId l) : NoDupVfId (updateVf vid f l) := by
  rw [NoDupVfId_n_hh] at h ⊢; exact h.sublist (updateVf_vfId_s_hh vid f l hf_f)
theorem countAssigned_findVf_fle  (k0 : Nat) (l0 : List VfSlot) (e0 : VfSlot) (h : findVf k0 l0 = some e0) : (if e0.assigned then 1 else 0) ≤ countAssigned l0 := by
  induction l0 with
  | nil => simp [findVf] at h
  | cons a0 t0 ih =>
    simp only [findVf] at h; split at h
    · cases h; simp only [countAssigned]; omega
    · have := ih h; simp only [countAssigned]; omega
--w95
theorem mv (n : Nat) : (mkVfs n).length = n ∧ (∀ v ∈ mkVfs n, v.vfId < n ∧ v.assigned = false ∧ v.boundHost = false) := by
  induction n with
  | zero => simp [mkVfs]
  | succ n ih => refine ⟨by simp [mkVfs, ih.1], fun v hv => ?_⟩; simp only [mkVfs, List.mem_append, List.mem_singleton] at hv; rcases hv with q | q
                 · have := ih.2 v q; exact ⟨by omega, this.2⟩
                 · subst q; simp
theorem ap (l : List VfSlot) (x : VfSlot) (h : NoDupVfId l) (hx : ∀ y ∈ l, y.vfId ≠ x.vfId) : NoDupVfId (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih => refine ⟨fun y hy => ?_, ih h.2 (fun y hy => hx y (by simp [hy]))⟩; rcases List.mem_append.1 hy with q | q
                   · exact h.1 y q
                   · simp at q; subst q; exact hx a (by simp)
theorem md (n : Nat) : NoDupVfId (mkVfs n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ap _ _ ih (fun y hy => by have := ((mv n).2 y hy).1; simp; omega)
theorem ca (l : List VfSlot) (h : ∀ v ∈ l, v.assigned = false) : countAssigned l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => have := ih (fun v hv => h v (by simp [hv])); have := h a (by simp); simp_all [countAssigned]
theorem cm (n : Nat) : countAssigned (mkVfs n) = 0 := ca _ (fun v hv => ((mv n).2 v hv).2.1)
--nohint ap
--nohint ca

theorem cl (l : List VfSlot) : countAssigned l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih => simp only [countAssigned, List.length_cons]; split <;> omega
theorem cf (k : Nat) (v : VfSlot) (l : List VfSlot) (h : findVf k l = some v) (h1 : v.assigned = false) : countAssigned l + 1 ≤ l.length := by
  induction l with
  | nil => simp [findVf] at h
  | cons a t ih => simp only [findVf] at h; split at h
                   · cases h; have := cl t; simp only [countAssigned, List.length_cons, h1]; simp; omega
                   · have := ih h; simp only [countAssigned, List.length_cons]; split <;> omega
theorem cg (s : SriovState) (k : Nat) (v : VfSlot) (h : ValidSriov s) (e : findVf k s.vfs = some v) (c : (!v.assigned && !v.boundHost) = true) : s.assignedCount + 1 ≤ s.numVfs := by
  simp at c; have := cf k v _ e c.1; have := h.2.2.1; have := h.2.2.2.2.2.1; omega
--nohint cl
--nohint cf
--nohint cg
--stepalt exact cg s _ _ hv0 (by assumption) (by assumption)

theorem step_ok (s : SriovState) (op : SriovOp) (h : ValidSriov s) : ValidSriov (stepSriov s op) := by
  have hv0 := h
  simp only [ValidSriov] at h
  cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSriov]); (repeat' apply And.intro) <;> first | omega | (exact cg s _ _ hv0 (by assumption) (by assumption)) | grind [ValidSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm] | ((try have q0 := countAssigned_findVf_fle (h := by assumption) ..); first | omega | grind [ValidSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]) | grind (splits := 20) [ValidSriov, Option.isSome, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]) | ((skip) <;> grind [ValidSriov, Option.isSome, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]) | (simp_all [Option.isSome]; grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]) | grind (splits := 25) (ematch := 10) [ValidSriov, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]))
theorem run_ok (ops : List SriovOp) : ∀ s, ValidSriov s → ValidSriov (runSriov s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (tVfs : Nat) : ValidSriov (initSriov tVfs) := by
  first | (simp [ValidSriov, initSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; done) | grind [ValidSriov, initSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm] | (simp [ValidSriov, initSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; omega)
theorem reach_ok (tVfs : Nat) (ops : List SriovOp) : ValidSriov (runSriov (initSriov tVfs) ops) := run_ok ops _ (init_ok tVfs)
grind_pattern reach_ok => runSriov (initSriov tVfs) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSriov, initSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; done) | grind [ValidSriov, initSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm] | (simp [ValidSriov, initSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSriov]) <;> (repeat' split) <;> first | rfl | grind [findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]))
  · grind [ValidSriov, stepSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]
  · grind [ValidSriov, stepSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]
  · grind [ValidSriov, stepSriov, findVf, updateVf, countAssigned, mkVfs, NoDupVfId, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]
  · (simp_all [findVf, updateVf, countAssigned, mkVfs, initSriov, stepSriov, runSriov, NoDupVfId, ValidSriov, sriovWitnessTrace, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; done)
  · (simp_all [findVf, updateVf, countAssigned, mkVfs, initSriov, stepSriov, runSriov, NoDupVfId, ValidSriov, sriovWitnessTrace, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; done)
  · (simp_all [findVf, updateVf, countAssigned, mkVfs, initSriov, stepSriov, runSriov, NoDupVfId, ValidSriov, sriovWitnessTrace, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; done)
  · (simp_all [findVf, updateVf, countAssigned, mkVfs, initSriov, stepSriov, runSriov, NoDupVfId, ValidSriov, sriovWitnessTrace, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; done)
  · (simp_all [findVf, updateVf, countAssigned, mkVfs, initSriov, stepSriov, runSriov, NoDupVfId, ValidSriov, sriovWitnessTrace, findVf_mem, findVf_none, findVf_isNone, findVf_uniq, updateVf_mem, updateVf_same, updateVf_other, updateVf_memk, countAssigned_updateVf, countAssigned_findVf_le, updateVf_length, NoDupVfId_updateVf, countAssigned_append, NoDupVfId_append, NoDupVfId_cat_vfId, findVf_gs, findVf_gn, countAssigned_app_add, NoDupVfId_ap_id, NoDupVfId_updateVf_id, countAssigned_findVf_fle, mv, md, cm]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
