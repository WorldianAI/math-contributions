/-
  AutoPrize (autoprize.org), problem linux-fs-file-table-nr-files-fput-delayed-teardown-safety
  Accepted 2026-12-31, proof id 59667, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFile_mem (k : Nat) (l : List FileEntry) (e : FileEntry) (h : findFile k l = some e) : e ∈ l ∧ e.fid = k := by
  induction l <;> first | grind [findFile] | grind (splits := 20) [findFile, Option.isSome]
theorem findFile_none (k : Nat) (l : List FileEntry) (h : findFile k l = none) : ∀ e ∈ l, e.fid ≠ k := by
  induction l <;> first | grind [findFile] | grind (splits := 20) [findFile, Option.isSome]
theorem findFile_isNone (k : Nat) (l : List FileEntry) (h : (findFile k l).isSome = false) : findFile k l = none := by
  induction l <;> first | grind [findFile, Option.isSome] | grind (splits := 20) [findFile, Option.isSome, Option.isSome]
theorem findFile_uniq (l : List FileEntry) (e : FileEntry) (hn : NoDupFiles l) (h : e ∈ l) : findFile e.fid l = some e := by
  induction l <;> first | grind [findFile, NoDupFiles] | grind (splits := 20) [findFile, NoDupFiles, Option.isSome]
theorem updFile_mem (k : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) (x : FileEntry) (h : x ∈ updFile k fn l) : x ∈ l ∨ ∃ e, findFile k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFile, updFile] | grind (splits := 20) [findFile, updFile, Option.isSome]
theorem updFile_same (k : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) (hf : ∀ e, (fn e).fid = e.fid) : findFile k (updFile k fn l) = (findFile k l).map fn := by
  induction l <;> first | grind [findFile, updFile] | grind (splits := 20) [findFile, updFile, Option.isSome]
theorem updFile_other (k j : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) (hf : ∀ e, (fn e).fid = e.fid) (h : j ≠ k) : findFile j (updFile k fn l) = findFile j l := by
  induction l <;> first | grind [findFile, updFile] | grind (splits := 20) [findFile, updFile, Option.isSome]
theorem updFile_memk (k : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) (x : FileEntry) (hf : ∀ e, (fn e).fid = e.fid) (hn : NoDupFiles l) (h : x ∈ updFile k fn l) : (x ∈ l ∧ x.fid ≠ k) ∨ ∃ e, findFile k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFile, updFile, NoDupFiles, updFile_mem, findFile_mem] | grind (splits := 20) [findFile, updFile, NoDupFiles, updFile_mem, findFile_mem, Option.isSome]
theorem sumFileRefs_updFile (k : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) (e : FileEntry) (h : findFile k l = some e) : sumFileRefs (updFile k fn l) + (e.fCount) = sumFileRefs l + ((fn e).fCount) := by
  induction l <;> first | grind [findFile, updFile, sumFileRefs] | grind (splits := 20) [findFile, updFile, sumFileRefs, Option.isSome]
theorem sumFileRefs_findFile_le (k : Nat) (l : List FileEntry) (e : FileEntry) (h : findFile k l = some e) : (e.fCount) ≤ sumFileRefs l := by
  induction l <;> first | grind [findFile, sumFileRefs] | grind (splits := 20) [findFile, sumFileRefs, Option.isSome]
theorem updFile_length (k : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) : (updFile k fn l).length = l.length := by
  induction l <;> first | grind [updFile] | grind (splits := 20) [updFile, Option.isSome]
theorem NoDupFiles_updFile (k : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) (hf : ∀ e, (fn e).fid = e.fid) (h : NoDupFiles l) : NoDupFiles (updFile k fn l) := by
  induction l <;> first | grind [updFile, NoDupFiles, findFile_mem, updFile_mem] | grind (splits := 20) [updFile, NoDupFiles, findFile_mem, updFile_mem, Option.isSome]
theorem sumFileRefs_append (l m : List FileEntry) : sumFileRefs (l ++ m) = sumFileRefs l + sumFileRefs m := by
  induction l <;> first | grind [sumFileRefs] | grind (splits := 20) [sumFileRefs, Option.isSome]
theorem NoDupFiles_append (l : List FileEntry) (a : FileEntry) (h : NoDupFiles l) (h2 : ∀ x ∈ l, x.fid ≠ a.fid) : NoDupFiles (l ++ [a]) := by
  induction l <;> first | grind [NoDupFiles] | grind (splits := 20) [NoDupFiles, Option.isSome]
theorem NoDupFiles_cat_fid (l m : List FileEntry) : NoDupFiles (l ++ m) ↔ NoDupFiles l ∧ NoDupFiles m ∧ ∀ x ∈ l, ∀ y ∈ m, x.fid ≠ y.fid := by
  induction l <;> first | grind [NoDupFiles] | grind (splits := 20) [NoDupFiles, Option.isSome]
theorem findFile_gs (fid : Nat) (l : List FileEntry) (x : FileEntry) (h : findFile fid l = some x) : x ∈ l ∧ (x.fid == fid) := by
  induction l <;> first | grind [findFile] | grind (splits := 20) [findFile, Option.isSome]
theorem findFile_gn (fid : Nat) (l : List FileEntry) (h : findFile fid l = none) : ∀ x ∈ l, ¬(x.fid == fid) := by
  induction l <;> first | grind [findFile] | grind (splits := 20) [findFile, Option.isSome]
theorem countFilePhase_app_add (ph : FilePhase) (l m : List FileEntry) : countFilePhase ph (l ++ m) = countFilePhase ph l + countFilePhase ph m := by
  induction l <;> first | grind [countFilePhase] | grind (splits := 20) [countFilePhase, Option.isSome]
theorem sumFileRefs_app_add  (l m : List FileEntry) : sumFileRefs  (l ++ m) = sumFileRefs  l + sumFileRefs  m := by
  induction l <;> first | grind [sumFileRefs] | grind (splits := 20) [sumFileRefs, Option.isSome]
theorem countFilePhase_updFile (ph : FilePhase) (k : Nat) (fn : FileEntry → FileEntry) (l : List FileEntry) (e : FileEntry) (h : findFile k l = some e) : countFilePhase ph (updFile k fn l) + ((if e.phase == ph then 1 else 0)) = countFilePhase ph l + ((if (fn e).phase == ph then 1 else 0)) := by
  induction l <;> first | grind [findFile, updFile, countFilePhase] | grind (splits := 20) [findFile, updFile, countFilePhase, Option.isSome]
theorem countFilePhase_findFile_ge (ph : FilePhase) (k : Nat) (l : List FileEntry) (e : FileEntry) (h : findFile k l = some e) : ((if e.phase == ph then 1 else 0)) ≤ countFilePhase ph l := by
  induction l <;> first | grind [findFile, countFilePhase] | grind (splits := 20) [findFile, countFilePhase, Option.isSome]
theorem ff (k j : Nat) (f : FileEntry → FileEntry) (hf : ∀ x, (f x).fid = x.fid) (l : List FileEntry) : findFile k (updFile j f l) = if k = j then (findFile k l).map f else findFile k l := by
  induction l with
  | nil => simp [findFile, updFile]
  | cons a t ih =>
    simp only [findFile, updFile]
    by_cases e : a.fid = j <;> by_cases q : a.fid = k <;> by_cases r : k = j <;> simp_all [findFile]
theorem fm (k : Nat) (l : List FileEntry) (x : FileEntry) (h : findFile k l = some x) : x ∈ l ∧ x.fid = k := by
  induction l with
  | nil => simp [findFile] at h
  | cons a t ih =>
    simp only [findFile] at h; split at h
    · rename_i e; simp at h; subst h; simp_all
    · have := ih h; simp [this]
--nohint ff
--nohint fm
theorem ps (k : Nat) (f : FileEntry) (hp : f.phase = .freed) (s : FileTableState) (op : FileTableOp) (h : findFile k s.files = some f ∧ k < s.nextFid) : findFile k (stepFileTable s op).files = some f ∧ k < (stepFileTable s op).nextFid := by
  cases op with
  | allocFile b =>
    simp only [stepFileTable]; generalize (if b = true then s.maxFiles + s.adminReserve else s.maxFiles) = L; split
    · exact h
    · refine ⟨?_, Nat.lt_succ_of_lt h.2⟩
      simp only [findFile]; split
      · rename_i e; simp at e; omega
      · exact h.1
  | _ n =>
    simp only [stepFileTable]; (repeat' split) <;> first
      | exact h
      | (refine ⟨?_, h.2⟩; dsimp only; rw [ff _ _ _ (by intro x; rfl)]; split
         · rename_i e; subst e; simp_all
         · exact h.1)
theorem pr (k : Nat) (f : FileEntry) (hp : f.phase = .freed) (ops : List FileTableOp) : ∀ s : FileTableState, (findFile k s.files = some f ∧ k < s.nextFid) → findFile k (runFileTable s ops).files = some f := by
  induction ops with
  | nil => intro s h; exact h.1
  | cons o t ih => intro s h; exact ih _ (ps _ _ hp _ _ h)
--nohint ps
--nohint pr

theorem step_ok (s : FileTableState) (op : FileTableOp) (h : ValidFileTable s) : ValidFileTable (stepFileTable s op) := by
  simp only [ValidFileTable] at h
  cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFileTable]); (repeat' apply And.intro) <;> first | omega | grind [ValidFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge] | grind (splits := 20) [ValidFileTable, Option.isSome, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge, cases FilePhase] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge, cases FilePhase]) | ((skip) <;> grind [ValidFileTable, Option.isSome, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge, cases FilePhase]) | (simp_all [Option.isSome]; grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]) | grind (splits := 25) (ematch := 10) [ValidFileTable, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge, cases FilePhase]))
theorem run_ok (ops : List FileTableOp) : ∀ s, ValidFileTable s → ValidFileTable (runFileTable s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFileTable (initFileTable ) := by
  first | (simp [ValidFileTable, initFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done) | grind [ValidFileTable, initFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge] | (simp [ValidFileTable, initFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; omega)
theorem reach_ok  (ops : List FileTableOp) : ValidFileTable (runFileTable (initFileTable ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFileTable (initFileTable ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFileTable, initFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done) | grind [ValidFileTable, initFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge] | (simp [ValidFileTable, initFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; omega))
  · (simp_all [findFile, updFile, countFilePhase, sumFileRefs, initFileTable, stepFileTable, runFileTable, NoDupFiles, ValidFileTable, fileTableWitnessTrace, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done)
  · (simp_all [findFile, updFile, countFilePhase, sumFileRefs, initFileTable, stepFileTable, runFileTable, NoDupFiles, ValidFileTable, fileTableWitnessTrace, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done)
  · grind [ValidFileTable, stepFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]
  · grind [ValidFileTable, stepFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]
  · grind [ValidFileTable, stepFileTable, findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]
  · (simp_all [findFile, updFile, countFilePhase, sumFileRefs, initFileTable, stepFileTable, runFileTable, NoDupFiles, ValidFileTable, fileTableWitnessTrace, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done)
  · (simp_all [findFile, updFile, countFilePhase, sumFileRefs, initFileTable, stepFileTable, runFileTable, NoDupFiles, ValidFileTable, fileTableWitnessTrace, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done)
  · (simp_all [findFile, updFile, countFilePhase, sumFileRefs, initFileTable, stepFileTable, runFileTable, NoDupFiles, ValidFileTable, fileTableWitnessTrace, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done)
  · (simp_all [findFile, updFile, countFilePhase, sumFileRefs, initFileTable, stepFileTable, runFileTable, NoDupFiles, ValidFileTable, fileTableWitnessTrace, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]; done)
  · rename_i s ops k i h h1 h2
    have q := fm _ _ _ h1
    exact pr k i h2 ops s ⟨h1, by have := (h.2.1 i q.1).1; omega⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findFile, updFile, countFilePhase, sumFileRefs, NoDupFiles, findFile_mem, findFile_none, findFile_isNone, findFile_uniq, updFile_mem, updFile_same, updFile_other, updFile_memk, sumFileRefs_updFile, sumFileRefs_findFile_le, updFile_length, NoDupFiles_updFile, sumFileRefs_append, NoDupFiles_append, NoDupFiles_cat_fid, findFile_gs, findFile_gn, countFilePhase_app_add, sumFileRefs_app_add, countFilePhase_updFile, countFilePhase_findFile_ge]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
