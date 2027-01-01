/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-pkvm-nvhe-page-ownership-mutex-fsm
  Accepted 2026-12-31, proof id 59973, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPage_mem (k : Nat) (l : List PkvmPage) (e : PkvmPage) (h : findPage k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_none (k : Nat) (l : List PkvmPage) (h : findPage k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_isNone (k : Nat) (l : List PkvmPage) (h : (findPage k l).isSome = false) : findPage k l = none := by
  induction l <;> first | grind [findPage, Option.isSome] | grind (splits := 20) [findPage, Option.isSome, Option.isSome]
theorem updatePage_mem (k : Nat) (fn : PkvmPage → PkvmPage) (l : List PkvmPage) (x : PkvmPage) (h : x ∈ updatePage k fn l) : x ∈ l ∨ ∃ e, findPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPage, updatePage] | grind (splits := 20) [findPage, updatePage, Option.isSome]
theorem updatePage_same (k : Nat) (fn : PkvmPage → PkvmPage) (l : List PkvmPage) (hf : ∀ e, (fn e).pfn = e.pfn) : findPage k (updatePage k fn l) = (findPage k l).map fn := by
  induction l <;> first | grind [findPage, updatePage] | grind (splits := 20) [findPage, updatePage, Option.isSome]
theorem updatePage_other (k j : Nat) (fn : PkvmPage → PkvmPage) (l : List PkvmPage) (hf : ∀ e, (fn e).pfn = e.pfn) (h : j ≠ k) : findPage j (updatePage k fn l) = findPage j l := by
  induction l <;> first | grind [findPage, updatePage] | grind (splits := 20) [findPage, updatePage, Option.isSome]
theorem updatePage_length (k : Nat) (fn : PkvmPage → PkvmPage) (l : List PkvmPage) : (updatePage k fn l).length = l.length := by
  induction l <;> first | grind [updatePage] | grind (splits := 20) [updatePage, Option.isSome]
theorem findPage_gs (pfn : Nat) (l : List PkvmPage) (x : PkvmPage) (h : findPage pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_gn (pfn : Nat) (l : List PkvmPage) (h : findPage pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem noDupPfns_n_hh (l : List PkvmPage) : (noDupPfns l) ↔ (l.map (·.pfn)).Nodup := by
  induction l with
  | nil => simp [noDupPfns]
  | cons a0 t ih => simp only [noDupPfns, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupPfns_ap_id (a : PkvmPage) (l : List PkvmPage) (h : noDupPfns l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : noDupPfns (l ++ [a]) := by
  rw [noDupPfns_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePage_pfn_s_hh (pfn : Nat) (f : PkvmPage → PkvmPage) (l : List PkvmPage) (hf_f : ∀ x, (f x).pfn = x.pfn) : ((updatePage pfn f l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updatePage]
  | cons a0 t ih =>
    simp only [updatePage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupPfns_updatePage_id (pfn : Nat) (f : PkvmPage → PkvmPage) (l : List PkvmPage) (hf_f : ∀ x, (f x).pfn = x.pfn) (h : noDupPfns l) : noDupPfns (updatePage pfn f l) := by
  rw [noDupPfns_n_hh] at h ⊢; exact h.sublist (updatePage_pfn_s_hh pfn f l hf_f)
--auto
theorem mkz : ∀ n, (∀ c ∈ mkPkvmPages n, c.pfn < n ∧ ValidPkvmPage c) ∧ noDupPfns (mkPkvmPages n) := by
  intro n; induction n with
  | zero => exact ⟨by simp [mkPkvmPages], trivial⟩
  | succ n ih => refine ⟨fun c hc => ?_, ⟨fun x hx => Nat.ne_of_lt (ih.1 x hx).1, ih.2⟩⟩
                 rcases List.mem_cons.1 hc with g | g
                 · rw [g]; exact ⟨Nat.lt_succ_self _, by simp [ValidPkvmPage, ownerCount, isOwner]⟩
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
--nohint mkz

theorem step_ok (s : PkvmState) (op : PkvmOp) (h : ValidPkvm s) : ValidPkvm (stepPkvm s op) := by
  simp only [ValidPkvm] at h
  cases op <;> (try simp only [stepPkvm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPkvm]); (repeat' apply And.intro) <;> first | omega | grind [ValidPkvm, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id] | grind (splits := 20) [ValidPkvm, Option.isSome, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id, cases PkvmPageState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPkvm, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id, cases PkvmPageState]) | ((skip) <;> grind [ValidPkvm, Option.isSome, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id, cases PkvmPageState]) | (simp_all [Option.isSome]; grind [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id]) | grind (splits := 25) (ematch := 10) [ValidPkvm, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id, cases PkvmPageState]))
theorem run_ok (ops : List PkvmOp) : ∀ s, ValidPkvm s → ValidPkvm (runPkvm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List PkvmOp) : ∀ s : PkvmState, ValidPkvm s → ValidPkvm (runPkvm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact rz ops _ ⟨(mkz n).2, fun p hp => ((mkz n).1 p hp).2⟩
  · (simp_all [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, initPkvm, tryTrans, stepPkvm, runPkvm, ValidPkvmPage, ValidPkvm, pkvmWitnessTrace, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id]; done)
  · (simp_all [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, initPkvm, tryTrans, stepPkvm, runPkvm, ValidPkvmPage, ValidPkvm, pkvmWitnessTrace, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id]; done)
  · (simp_all [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, initPkvm, tryTrans, stepPkvm, runPkvm, ValidPkvmPage, ValidPkvm, pkvmWitnessTrace, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id]; done)
  · (simp_all [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, initPkvm, tryTrans, stepPkvm, runPkvm, ValidPkvmPage, ValidPkvm, pkvmWitnessTrace, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id]; done)
  · (simp_all [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, initPkvm, tryTrans, stepPkvm, runPkvm, ValidPkvmPage, ValidPkvm, pkvmWitnessTrace, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidPkvm, stepPkvm, Option.isSome, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id] <;> grind [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id])
  · (rename_i s h; (skip) <;> simp_all [ValidPkvm, stepPkvm, Option.isSome, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id] <;> grind [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id])
  · (rename_i s h; (skip) <;> simp_all [ValidPkvm, stepPkvm, Option.isSome, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id] <;> grind [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id])
  · (rename_i s h; (skip) <;> simp_all [ValidPkvm, stepPkvm, Option.isSome, isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id] <;> grind [isOwner, canAccess, ownerCount, mkPkvmPages, findPage, updatePage, noDupPfns, tryTrans, ValidPkvmPage, findPage_mem, findPage_none, findPage_isNone, updatePage_mem, updatePage_same, updatePage_other, updatePage_length, findPage_gs, findPage_gn, noDupPfns_ap_id, noDupPfns_updatePage_id])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
