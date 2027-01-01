/-
  AutoPrize (autoprize.org), problem linux-drivers-nvme-mpath-ana-failover
  Accepted 2026-12-31, proof id 59819, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPath_mem (k : Nat) (l : List NvmePath) (e : NvmePath) (h : findPath k l = some e) : e ∈ l ∧ e.pathId = k := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findPath_none (k : Nat) (l : List NvmePath) (h : findPath k l = none) : ∀ e ∈ l, e.pathId ≠ k := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findPath_isNone (k : Nat) (l : List NvmePath) (h : (findPath k l).isSome = false) : findPath k l = none := by
  induction l <;> first | grind [findPath, Option.isSome] | grind (splits := 20) [findPath, Option.isSome, Option.isSome]
theorem AllPosPathIds_findPath (k : Nat) (l : List NvmePath) (e : NvmePath) (hl : AllPosPathIds l) (h : findPath k l = some e) : 0 < e.pathId := by
  induction l <;> first | grind [findPath, AllPosPathIds] | grind (splits := 20) [findPath, AllPosPathIds, Option.isSome]
theorem AllPosPathIds_mem (l : List NvmePath) (e : NvmePath) (h : AllPosPathIds l) (hm : e ∈ l) : 0 < e.pathId := by
  induction l <;> first | grind [AllPosPathIds] | grind (splits := 20) [AllPosPathIds, Option.isSome]
theorem AllPosPathIds_append (l m : List NvmePath) : AllPosPathIds (l ++ m) ↔ AllPosPathIds l ∧ AllPosPathIds m := by
  induction l <;> first | grind [AllPosPathIds] | grind (splits := 20) [AllPosPathIds, Option.isSome]
theorem updatePathAna_len_le (pid : Nat) (ana : AnaState) (live : Bool) (l : List NvmePath) : (updatePathAna pid ana live l).length ≤ l.length := by
  induction l <;> first | grind [updatePathAna] | grind (splits := 20) [updatePathAna, Option.isSome]
theorem updatePathAna_len_eq (pid : Nat) (ana : AnaState) (live : Bool) (l : List NvmePath) : (updatePathAna pid ana live l).length = l.length := by
  induction l <;> first | grind [updatePathAna] | grind (splits := 20) [updatePathAna, Option.isSome]
theorem AllPosPathIds_updatePathAna_p (pid : Nat) (ana : AnaState) (live : Bool) (l : List NvmePath) (h : AllPosPathIds l) : AllPosPathIds (updatePathAna pid ana live l) := by
  induction l <;> first | grind [updatePathAna, AllPosPathIds] | grind (splits := 20) [updatePathAna, AllPosPathIds, Option.isSome]
theorem AllPosPathIds_cat (l m : List NvmePath) : AllPosPathIds (l ++ m) ↔ AllPosPathIds l ∧ AllPosPathIds m := by
  induction l <;> first | grind [AllPosPathIds] | grind (splits := 20) [AllPosPathIds, Option.isSome]
theorem findPath_gs (pid : Nat) (l : List NvmePath) (x : NvmePath) (h : findPath pid l = some x) : x ∈ l ∧ (x.pathId == pid) := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findPath_gn (pid : Nat) (l : List NvmePath) (h : findPath pid l = none) : ∀ x ∈ l, ¬(x.pathId == pid) := by
  induction l <;> first | grind [findPath] | grind (splits := 20) [findPath, Option.isSome]
theorem findFirstOpt_gs  (l : List NvmePath) (x : NvmePath) (h : findFirstOpt  l = some x) : x ∈ l ∧ (isOptUsable x) := by
  induction l <;> first | grind [findFirstOpt] | grind (splits := 20) [findFirstOpt, Option.isSome]
theorem findFirstOpt_gn  (l : List NvmePath) (h : findFirstOpt  l = none) : ∀ x ∈ l, ¬(isOptUsable x) := by
  induction l <;> first | grind [findFirstOpt] | grind (splits := 20) [findFirstOpt, Option.isSome]
theorem findFirstUsable_gs  (l : List NvmePath) (x : NvmePath) (h : findFirstUsable  l = some x) : x ∈ l ∧ (isUsable x) := by
  induction l <;> first | grind [findFirstUsable] | grind (splits := 20) [findFirstUsable, Option.isSome]
theorem findFirstUsable_gn  (l : List NvmePath) (h : findFirstUsable  l = none) : ∀ x ∈ l, ¬(isUsable x) := by
  induction l <;> first | grind [findFirstUsable] | grind (splits := 20) [findFirstUsable, Option.isSome]
theorem AllPosPathIds_gp  (l : List NvmePath) (x : NvmePath) (h : AllPosPathIds l) (hm : x ∈ l) : (0 < x.pathId) := by
  induction l <;> first | grind [AllPosPathIds] | grind (splits := 20) [AllPosPathIds, Option.isSome]
theorem findPath_m_hh (k : Nat) (l : List NvmePath) : findPath k l = none ↔ ∀ e ∈ l, e.pathId ≠ k := by
  induction l with
  | nil => simp [findPath]
  | cons a0 t ih => simp only [findPath]; first | grind | (split <;> grind)
theorem UniquePathIds_n_hh (l : List NvmePath) : (UniquePathIds l) ↔ (l.map (·.pathId)).Nodup := by
  induction l with
  | nil => simp [UniquePathIds]
  | cons a0 t ih => simp only [UniquePathIds, List.map_cons, List.nodup_cons, List.mem_map, ih, findPath_m_hh]; first | done | grind
theorem UniquePathIds_ap_id (a : NvmePath) (l : List NvmePath) (h : UniquePathIds l) (h2 : ∀ x ∈ l, x.pathId ≠ a.pathId) : UniquePathIds (l ++ [a]) := by
  rw [UniquePathIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePathAna_pathId_s_hh (pid : Nat) (ana : AnaState) (live : Bool) (l : List NvmePath) : ((updatePathAna pid ana live l).map (·.pathId)).Sublist (l.map (·.pathId)) := by
  induction l with
  | nil => simp [updatePathAna]
  | cons a0 t ih =>
    simp only [updatePathAna, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniquePathIds_updatePathAna_id (pid : Nat) (ana : AnaState) (live : Bool) (l : List NvmePath) (h : UniquePathIds l) : UniquePathIds (updatePathAna pid ana live l) := by
  rw [UniquePathIds_n_hh] at h ⊢; exact h.sublist (updatePathAna_pathId_s_hh pid ana live l)
--w87
theorem fu (i : Nat) (a : AnaState) (b : Bool) (j : Nat) (l : List NvmePath) : findPath j (updatePathAna i a b l) = none ↔ findPath j l = none := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [updatePathAna]; split
    · simp only [findPath]; split <;> simp
    · simp only [findPath]; split
      · simp
      · exact ih
theorem uu (i : Nat) (a : AnaState) (b : Bool) (l : List NvmePath) (h : UniquePathIds l) : UniquePathIds (updatePathAna i a b l) := by
  induction l with
  | nil => exact h
  | cons p t ih =>
    simp only [updatePathAna]; split
    · exact h
    · exact ⟨(fu _ _ _ _ _).2 h.1, ih h.2⟩
theorem rp (s : NvmeMpathState) (l : List NvmePath) : (reconcileRequeue s l).paths = l := by
  simp only [reconcileRequeue]; (repeat' split) <;> rfl
--nohint fu
theorem fo (l : List NvmePath) : (findFirstOpt l = none → ∀ q ∈ l, isOptUsable q ≠ true) ∧ ∀ p, findFirstOpt l = some p → isOptUsable p = true := by
  induction l with
  | nil => simp [findFirstOpt]
  | cons a t ih => simp only [findFirstOpt]; split
                   · rename_i c; exact ⟨by simp, fun p e => by cases e; exact c⟩
                   · rename_i c; exact ⟨fun h q hq => (List.mem_cons.1 hq).elim (fun g => by rw [g]; exact c) (ih.1 h q), ih.2⟩
theorem pn (l : List NvmePath) (h : allPersistentLoss l = true) : findFirstOpt l = none ∧ findFirstUsable l = none ∧ l.isEmpty = false := by
  induction l with
  | nil => simp [allPersistentLoss] at h
  | cons a t ih => simp only [allPersistentLoss, Bool.and_eq_true, beq_iff_eq] at h
                   have : findFirstOpt t = none ∧ findFirstUsable t = none := by cases t with
                     | nil => exact ⟨rfl, rfl⟩
                     | cons b r => have := ih (by simpa using h.2); exact ⟨this.1, this.2.1⟩
                   simp [findFirstOpt, findFirstUsable, isOptUsable, isUsable, h.1, this]

theorem step_ok (s : NvmeMpathState) (op : NvmeMpathOp) (h : ValidNvmeMpath s) : ValidNvmeMpath (stepNvmeMpath s op) := by
  simp only [ValidNvmeMpath] at h
  cases op <;> (try simp only [stepNvmeMpath]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNvmeMpath]); (repeat' apply And.intro) <;> first | omega | grind [ValidNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn] | grind (splits := 20) [ValidNvmeMpath, Option.isSome, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn, cases AnaState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn, cases AnaState]) | ((skip) <;> grind [ValidNvmeMpath, Option.isSome, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn, cases AnaState]) | (simp_all [Option.isSome]; grind [isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]) | grind (splits := 25) (ematch := 10) [ValidNvmeMpath, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn, cases AnaState]))
theorem run_ok (ops : List NvmeMpathOp) : ∀ s, ValidNvmeMpath s → ValidNvmeMpath (runNvmeMpath s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mp : Nat) : ValidNvmeMpath (initNvmeMpath mp) := by
  first | (simp [ValidNvmeMpath, initNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]; done) | grind [ValidNvmeMpath, initNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn] | (simp [ValidNvmeMpath, initNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]; omega)
theorem reach_ok (mp : Nat) (ops : List NvmeMpathOp) : ValidNvmeMpath (runNvmeMpath (initNvmeMpath mp) ops) := run_ok ops _ (init_ok mp)
grind_pattern reach_ok => runNvmeMpath (initNvmeMpath mp) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [ValidNvmeMpath, stepNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]
  · grind [ValidNvmeMpath, stepNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]
  · (with_reducible apply run_ok; first | (simp [ValidNvmeMpath, initNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]; done) | grind [ValidNvmeMpath, initNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn] | (simp [ValidNvmeMpath, initNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]; omega))
  · grind [ValidNvmeMpath, stepNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]
  · grind [ValidNvmeMpath, stepNvmeMpath, isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, reconcileRequeue, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]
  · (simp_all [isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, initNvmeMpath, reconcileRequeue, stepNvmeMpath, runNvmeMpath, ValidNvmeMpath, nvmeMpathWitnessTrace, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]; done)
  · (simp_all [isOptUsable, isUsable, findPath, updatePathAna, findFirstOpt, findFirstUsable, selectPath, allPersistentLoss, UniquePathIds, AllPosPathIds, initNvmeMpath, reconcileRequeue, stepNvmeMpath, runNvmeMpath, ValidNvmeMpath, nvmeMpathWitnessTrace, findPath_mem, findPath_none, findPath_isNone, AllPosPathIds_findPath, AllPosPathIds_mem, AllPosPathIds_append, updatePathAna_len_le, updatePathAna_len_eq, AllPosPathIds_updatePathAna_p, AllPosPathIds_cat, findPath_gs, findPath_gn, findFirstOpt_gs, findFirstOpt_gn, findFirstUsable_gs, findFirstUsable_gn, AllPosPathIds_gp, UniquePathIds_ap_id, UniquePathIds_updatePathAna_id, uu, rp, fo, pn]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
