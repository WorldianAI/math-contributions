/-
  AutoPrize (autoprize.org), problem linux-fs-erofs-zdata-pcluster-inplace-decomp-safety
  Accepted 2026-12-31, proof id 59987, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPcluster_mem (k : Nat) (l : List PclusterExtent) (e : PclusterExtent) (h : findPcluster k l = some e) : e ∈ l ∧ e.pclusterId = k := by
  induction l <;> first | grind [findPcluster] | grind (splits := 20) [findPcluster, Option.isSome]
theorem findPcluster_none (k : Nat) (l : List PclusterExtent) (h : findPcluster k l = none) : ∀ e ∈ l, e.pclusterId ≠ k := by
  induction l <;> first | grind [findPcluster] | grind (splits := 20) [findPcluster, Option.isSome]
theorem findPcluster_isNone (k : Nat) (l : List PclusterExtent) (h : (findPcluster k l).isSome = false) : findPcluster k l = none := by
  induction l <;> first | grind [findPcluster, Option.isSome] | grind (splits := 20) [findPcluster, Option.isSome, Option.isSome]
theorem findJob_mem (k : Nat) (l : List InplaceJob) (e : InplaceJob) (h : findJob k l = some e) : e ∈ l ∧ e.jobId = k := by
  induction l <;> first | grind [findJob] | grind (splits := 20) [findJob, Option.isSome]
theorem findJob_none (k : Nat) (l : List InplaceJob) (h : findJob k l = none) : ∀ e ∈ l, e.jobId ≠ k := by
  induction l <;> first | grind [findJob] | grind (splits := 20) [findJob, Option.isSome]
theorem findJob_isNone (k : Nat) (l : List InplaceJob) (h : (findJob k l).isSome = false) : findJob k l = none := by
  induction l <;> first | grind [findJob, Option.isSome] | grind (splits := 20) [findJob, Option.isSome, Option.isSome]
theorem updJob_mem (k : Nat) (fn : InplaceJob → InplaceJob) (l : List InplaceJob) (x : InplaceJob) (h : x ∈ updJob k fn l) : x ∈ l ∨ ∃ e, findJob k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findJob, updJob] | grind (splits := 20) [findJob, updJob, Option.isSome]
theorem updJob_same (k : Nat) (fn : InplaceJob → InplaceJob) (l : List InplaceJob) (hf : ∀ e, (fn e).jobId = e.jobId) : findJob k (updJob k fn l) = (findJob k l).map fn := by
  induction l <;> first | grind [findJob, updJob] | grind (splits := 20) [findJob, updJob, Option.isSome]
theorem updJob_other (k j : Nat) (fn : InplaceJob → InplaceJob) (l : List InplaceJob) (hf : ∀ e, (fn e).jobId = e.jobId) (h : j ≠ k) : findJob j (updJob k fn l) = findJob j l := by
  induction l <;> first | grind [findJob, updJob] | grind (splits := 20) [findJob, updJob, Option.isSome]
theorem findCached_mem (k : Nat) (l : List CachedCluster) (e : CachedCluster) (h : findCached k l = some e) : e ∈ l ∧ e.pclusterId = k := by
  induction l <;> first | grind [findCached] | grind (splits := 20) [findCached, Option.isSome]
theorem findCached_none (k : Nat) (l : List CachedCluster) (h : findCached k l = none) : ∀ e ∈ l, e.pclusterId ≠ k := by
  induction l <;> first | grind [findCached] | grind (splits := 20) [findCached, Option.isSome]
theorem findCached_isNone (k : Nat) (l : List CachedCluster) (h : (findCached k l).isSome = false) : findCached k l = none := by
  induction l <;> first | grind [findCached, Option.isSome] | grind (splits := 20) [findCached, Option.isSome, Option.isSome]
theorem updJob_length (k : Nat) (fn : InplaceJob → InplaceJob) (l : List InplaceJob) : (updJob k fn l).length = l.length := by
  induction l <;> first | grind [updJob] | grind (splits := 20) [updJob, Option.isSome]
theorem findPcluster_gs (pid : Nat) (l : List PclusterExtent) (x : PclusterExtent) (h : findPcluster pid l = some x) : x ∈ l ∧ (x.pclusterId == pid) := by
  induction l <;> first | grind [findPcluster] | grind (splits := 20) [findPcluster, Option.isSome]
theorem findPcluster_gn (pid : Nat) (l : List PclusterExtent) (h : findPcluster pid l = none) : ∀ x ∈ l, ¬(x.pclusterId == pid) := by
  induction l <;> first | grind [findPcluster] | grind (splits := 20) [findPcluster, Option.isSome]
theorem lookupPclusterByOff_gs (off : Nat) (l : List PclusterExtent) (x : PclusterExtent) (h : lookupPclusterByOff off l = some x) : x ∈ l ∧ (x.logStart ≤ off && off < x.logStart + x.logLen) := by
  induction l <;> first | grind [lookupPclusterByOff] | grind (splits := 20) [lookupPclusterByOff, Option.isSome]
theorem lookupPclusterByOff_gn (off : Nat) (l : List PclusterExtent) (h : lookupPclusterByOff off l = none) : ∀ x ∈ l, ¬(x.logStart ≤ off && off < x.logStart + x.logLen) := by
  induction l <;> first | grind [lookupPclusterByOff] | grind (splits := 20) [lookupPclusterByOff, Option.isSome]
theorem findJob_gs (jid : Nat) (l : List InplaceJob) (x : InplaceJob) (h : findJob jid l = some x) : x ∈ l ∧ (x.jobId == jid) := by
  induction l <;> first | grind [findJob] | grind (splits := 20) [findJob, Option.isSome]
theorem findJob_gn (jid : Nat) (l : List InplaceJob) (h : findJob jid l = none) : ∀ x ∈ l, ¬(x.jobId == jid) := by
  induction l <;> first | grind [findJob] | grind (splits := 20) [findJob, Option.isSome]
theorem findCached_gs (pid : Nat) (l : List CachedCluster) (x : CachedCluster) (h : findCached pid l = some x) : x ∈ l ∧ (x.pclusterId == pid) := by
  induction l <;> first | grind [findCached] | grind (splits := 20) [findCached, Option.isSome]
theorem findCached_gn (pid : Nat) (l : List CachedCluster) (h : findCached pid l = none) : ∀ x ∈ l, ¬(x.pclusterId == pid) := by
  induction l <;> first | grind [findCached] | grind (splits := 20) [findCached, Option.isSome]
--auto
theorem exz (s : ErofsState) (op : ErofsOp) : (stepErofs s op).extents = s.extents := by
  cases op <;> simp only [stepErofs] <;> (repeat' split) <;> rfl
theorem exr (ops : List ErofsOp) : ∀ s, (runErofs s ops).extents = s.extents := by
  induction ops with
  | nil => intro s; rfl
  | cons o r ih => intro s; exact (ih _).trans (exz s o)
theorem lkz (k : Nat) (l : List PclusterExtent) (e : PclusterExtent) (h : e ∈ l) (h1 : e.logStart ≤ k) (h2 : k < e.logStart + e.logLen) : ∃ x, lookupPclusterByOff k l = some x ∧ x ∈ l ∧ x.logStart ≤ k ∧ k < x.logStart + x.logLen := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [lookupPclusterByOff]; split
                   · rename_i c; simp at c; exact ⟨a, rfl, by simp, c.1, c.2⟩
                   · rename_i c; rcases List.mem_cons.1 h with g | g
                     · subst g; simp at c; omega
                     · obtain ⟨x, x1, x2, x3⟩ := ih g; exact ⟨x, x1, by simp [x2], x3⟩
--nohint exz
--nohint exr
--nohint lkz

theorem step_ok (s : ErofsState) (op : ErofsOp) (h : ValidErofs s) : ValidErofs (stepErofs s op) := by
  simp only [ValidErofs] at h
  cases op <;> (try simp only [stepErofs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidErofs]); (repeat' apply And.intro) <;> first | omega | grind [ValidErofs, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn] | grind (splits := 20) [ValidErofs, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidErofs, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]) | ((skip) <;> grind [ValidErofs, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]) | (simp_all [Option.isSome]; grind [findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]) | grind (splits := 25) (ematch := 10) [ValidErofs, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]))
theorem run_ok (ops : List ErofsOp) : ∀ s, ValidErofs s → ValidErofs (runErofs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidErofs, initErofs, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]; done) | grind [ValidErofs, initErofs, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn] | (simp [ValidErofs, initErofs, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]; omega))
  · rename_i l ops h
    exact exr ops _
  · rename_i l e k h h1 h2 h3
    obtain ⟨x, x1, x2, x3, x4⟩ := lkz k l e h1 h2 h3
    rw [x1, h.2.1 x e x2 h1 (h.2.2 x e k x2 h1 x3 x4 h2 h3)]
  · grind [ValidErofs, stepErofs, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]
  · grind [ValidErofs, stepErofs, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, ValidErofsImage, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]
  · rfl
  · rfl
  · rfl
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidErofs, stepErofs, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, initErofs, stepErofs, runErofs, ValidErofsImage, ValidErofs, sampleErofsImage, erofsWitnessTrace, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidErofs, stepErofs, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, initErofs, stepErofs, runErofs, ValidErofsImage, ValidErofs, sampleErofsImage, erofsWitnessTrace, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidErofs, stepErofs, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, initErofs, stepErofs, runErofs, ValidErofsImage, ValidErofs, sampleErofsImage, erofsWitnessTrace, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidErofs, stepErofs, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, initErofs, stepErofs, runErofs, ValidErofsImage, ValidErofs, sampleErofsImage, erofsWitnessTrace, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidErofs, stepErofs, Option.isSome, findPcluster, lookupPclusterByOff, findJob, updJob, findCached, initErofs, stepErofs, runErofs, ValidErofsImage, ValidErofs, sampleErofsImage, erofsWitnessTrace, findPcluster_mem, findPcluster_none, findPcluster_isNone, findJob_mem, findJob_none, findJob_isNone, updJob_mem, updJob_same, updJob_other, findCached_mem, findCached_none, findCached_isNone, updJob_length, findPcluster_gs, findPcluster_gn, lookupPclusterByOff_gs, lookupPclusterByOff_gn, findJob_gs, findJob_gn, findCached_gs, findCached_gn]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
