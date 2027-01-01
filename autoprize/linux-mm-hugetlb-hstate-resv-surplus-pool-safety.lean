/-
  AutoPrize (autoprize.org), problem linux-mm-hugetlb-hstate-resv-surplus-pool-safety
  Accepted 2026-12-31, proof id 59859, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVma_mem (k : Nat) (l : List HugetlbVma) (e : HugetlbVma) (h : findVma k l = some e) : e ∈ l ∧ e.vid = k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_none (k : Nat) (l : List HugetlbVma) (h : findVma k l = none) : ∀ e ∈ l, e.vid ≠ k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_isNone (k : Nat) (l : List HugetlbVma) (h : (findVma k l).isSome = false) : findVma k l = none := by
  induction l <;> first | grind [findVma, Option.isSome] | grind (splits := 20) [findVma, Option.isSome, Option.isSome]
theorem findVma_uniq (l : List HugetlbVma) (e : HugetlbVma) (hn : NoDupVids l) (h : e ∈ l) : findVma e.vid l = some e := by
  induction l <;> first | grind [findVma, NoDupVids] | grind (splits := 20) [findVma, NoDupVids, Option.isSome]
theorem updVma_mem (k : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (x : HugetlbVma) (h : x ∈ updVma k fn l) : x ∈ l ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_same (k : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (hf : ∀ e, (fn e).vid = e.vid) : findVma k (updVma k fn l) = (findVma k l).map fn := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_other (k j : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (hf : ∀ e, (fn e).vid = e.vid) (h : j ≠ k) : findVma j (updVma k fn l) = findVma j l := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_memk (k : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (x : HugetlbVma) (hf : ∀ e, (fn e).vid = e.vid) (hn : NoDupVids l) (h : x ∈ updVma k fn l) : (x ∈ l ∧ x.vid ≠ k) ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma, NoDupVids, updVma_mem, findVma_mem] | grind (splits := 20) [findVma, updVma, NoDupVids, updVma_mem, findVma_mem, Option.isSome]
theorem sumResv_updVma (k : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (e : HugetlbVma) (h : findVma k l = some e) : sumResv (updVma k fn l) + (e.resvPages) = sumResv l + ((fn e).resvPages) := by
  induction l <;> first | grind [findVma, updVma, sumResv] | grind (splits := 20) [findVma, updVma, sumResv, Option.isSome]
theorem sumAlloc_updVma (k : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (e : HugetlbVma) (h : findVma k l = some e) : sumAlloc (updVma k fn l) + (e.allocPages) = sumAlloc l + ((fn e).allocPages) := by
  induction l <;> first | grind [findVma, updVma, sumAlloc] | grind (splits := 20) [findVma, updVma, sumAlloc, Option.isSome]
theorem sumResv_findVma_le (k : Nat) (l : List HugetlbVma) (e : HugetlbVma) (h : findVma k l = some e) : (e.resvPages) ≤ sumResv l := by
  induction l <;> first | grind [findVma, sumResv] | grind (splits := 20) [findVma, sumResv, Option.isSome]
theorem sumAlloc_findVma_le (k : Nat) (l : List HugetlbVma) (e : HugetlbVma) (h : findVma k l = some e) : (e.allocPages) ≤ sumAlloc l := by
  induction l <;> first | grind [findVma, sumAlloc] | grind (splits := 20) [findVma, sumAlloc, Option.isSome]
theorem updVma_length (k : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) : (updVma k fn l).length = l.length := by
  induction l <;> first | grind [updVma] | grind (splits := 20) [updVma, Option.isSome]
theorem NoDupVids_updVma (k : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (hf : ∀ e, (fn e).vid = e.vid) (h : NoDupVids l) : NoDupVids (updVma k fn l) := by
  induction l <;> first | grind [updVma, NoDupVids, findVma_mem, updVma_mem] | grind (splits := 20) [updVma, NoDupVids, findVma_mem, updVma_mem, Option.isSome]
theorem sumResv_append (l m : List HugetlbVma) : sumResv (l ++ m) = sumResv l + sumResv m := by
  induction l <;> first | grind [sumResv] | grind (splits := 20) [sumResv, Option.isSome]
theorem sumAlloc_append (l m : List HugetlbVma) : sumAlloc (l ++ m) = sumAlloc l + sumAlloc m := by
  induction l <;> first | grind [sumAlloc] | grind (splits := 20) [sumAlloc, Option.isSome]
theorem NoDupVids_append (l : List HugetlbVma) (a : HugetlbVma) (h : NoDupVids l) (h2 : ∀ x ∈ l, x.vid ≠ a.vid) : NoDupVids (l ++ [a]) := by
  induction l <;> first | grind [NoDupVids] | grind (splits := 20) [NoDupVids, Option.isSome]
theorem NoDupVids_cat_vid (l m : List HugetlbVma) : NoDupVids (l ++ m) ↔ NoDupVids l ∧ NoDupVids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.vid ≠ y.vid := by
  induction l <;> first | grind [NoDupVids] | grind (splits := 20) [NoDupVids, Option.isSome]
theorem findVma_gs (vid : Nat) (l : List HugetlbVma) (x : HugetlbVma) (h : findVma vid l = some x) : x ∈ l ∧ (x.vid == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_gn (vid : Nat) (l : List HugetlbVma) (h : findVma vid l = none) : ∀ x ∈ l, ¬(x.vid == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem sumResv_app_add  (l m : List HugetlbVma) : sumResv  (l ++ m) = sumResv  l + sumResv  m := by
  induction l <;> first | grind [sumResv] | grind (splits := 20) [sumResv, Option.isSome]
theorem sumAlloc_app_add  (l m : List HugetlbVma) : sumAlloc  (l ++ m) = sumAlloc  l + sumAlloc  m := by
  induction l <;> first | grind [sumAlloc] | grind (splits := 20) [sumAlloc, Option.isSome]
theorem NoDupVids_n_hh (l : List HugetlbVma) : (NoDupVids l) ↔ (l.map (·.vid)).Nodup := by
  induction l with
  | nil => simp [NoDupVids]
  | cons a0 t ih => simp only [NoDupVids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupVids_ap_id (a : HugetlbVma) (l : List HugetlbVma) (h : NoDupVids l) (h2 : ∀ x ∈ l, x.vid ≠ a.vid) : NoDupVids (l ++ [a]) := by
  rw [NoDupVids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updVma_vid_s_hh (vid : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (hf_fn : ∀ x, (fn x).vid = x.vid) : ((updVma vid fn l).map (·.vid)).Sublist (l.map (·.vid)) := by
  induction l with
  | nil => simp [updVma]
  | cons a0 t ih =>
    simp only [updVma, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupVids_updVma_id (vid : Nat) (fn : HugetlbVma → HugetlbVma) (l : List HugetlbVma) (hf_fn : ∀ x, (fn x).vid = x.vid) (h : NoDupVids l) : NoDupVids (updVma vid fn l) := by
  rw [NoDupVids_n_hh] at h ⊢; exact h.sublist (updVma_vid_s_hh vid fn l hf_fn)
theorem sumResv_findVma_fle  (k0 : Nat) (l0 : List HugetlbVma) (e0 : HugetlbVma) (h : findVma k0 l0 = some e0) : e0.resvPages ≤ sumResv l0 := by
  induction l0 with
  | nil => simp [findVma] at h
  | cons a0 t0 ih =>
    simp only [findVma] at h; split at h
    · cases h; simp only [sumResv]; omega
    · have := ih h; simp only [sumResv]; omega
theorem sumAlloc_findVma_fle  (k0 : Nat) (l0 : List HugetlbVma) (e0 : HugetlbVma) (h : findVma k0 l0 = some e0) : e0.allocPages ≤ sumAlloc l0 := by
  induction l0 with
  | nil => simp [findVma] at h
  | cons a0 t0 ih =>
    simp only [findVma] at h; split at h
    · cases h; simp only [sumAlloc]; omega
    · have := ih h; simp only [sumAlloc]; omega
--auto

theorem step_ok (s : Hstate) (op : HugetlbOp) (h : ValidHstate s) : ValidHstate (stepHstate s op) := by
  simp only [ValidHstate] at h
  cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHstate]); (repeat' apply And.intro) <;> first | omega | grind [ValidHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle] | ((try have q0 := sumResv_findVma_fle (h := by assumption) ..); (try have q1 := sumAlloc_findVma_fle (h := by assumption) ..); first | omega | grind [ValidHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]) | grind (splits := 20) [ValidHstate, Option.isSome, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]) | ((skip) <;> grind [ValidHstate, Option.isSome, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]) | (simp_all [Option.isSome]; grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]) | grind (splits := 25) (ematch := 10) [ValidHstate, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]))
theorem run_ok (ops : List HugetlbOp) : ∀ s, ValidHstate s → ValidHstate (runHstate s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHstate (initHstate ) := by
  first | (simp [ValidHstate, initHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done) | grind [ValidHstate, initHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle] | (simp [ValidHstate, initHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; omega)
theorem reach_ok  (ops : List HugetlbOp) : ValidHstate (runHstate (initHstate ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHstate (initHstate ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHstate, initHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done) | grind [ValidHstate, initHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle] | (simp [ValidHstate, initHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; omega))
  · grind [ValidHstate, stepHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]
  · grind [ValidHstate, stepHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]
  · (simp_all [findVma, updVma, sumResv, sumAlloc, initHstate, stepHstate, runHstate, NoDupVids, ValidHstate, hugetlbWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done)
  · (simp_all [findVma, updVma, sumResv, sumAlloc, initHstate, stepHstate, runHstate, NoDupVids, ValidHstate, hugetlbWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done)
  · (simp_all [findVma, updVma, sumResv, sumAlloc, initHstate, stepHstate, runHstate, NoDupVids, ValidHstate, hugetlbWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done)
  · (simp_all [findVma, updVma, sumResv, sumAlloc, initHstate, stepHstate, runHstate, NoDupVids, ValidHstate, hugetlbWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done)
  · (simp_all [findVma, updVma, sumResv, sumAlloc, initHstate, stepHstate, runHstate, NoDupVids, ValidHstate, hugetlbWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done)
  · (simp_all [findVma, updVma, sumResv, sumAlloc, initHstate, stepHstate, runHstate, NoDupVids, ValidHstate, hugetlbWitnessTrace, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]; done)
  · grind [ValidHstate, stepHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]
  · grind [ValidHstate, stepHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]
  · grind [ValidHstate, stepHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]
  · grind [ValidHstate, stepHstate, findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHstate]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, sumResv, sumAlloc, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, sumResv_updVma, sumAlloc_updVma, sumResv_findVma_le, sumAlloc_findVma_le, updVma_length, NoDupVids_updVma, sumResv_append, sumAlloc_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, sumResv_app_add, sumAlloc_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, sumResv_findVma_fle, sumAlloc_findVma_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
