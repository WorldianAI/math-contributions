/-
  AutoPrize (autoprize.org), problem linux-fs-inotify-watch-oneshot-overflow-queue-safety
  Accepted 2026-12-30, proof id 59620, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findWatch_mem (k : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatch k l = some e) : e ∈ l ∧ e.wd = k := by
  induction l <;> first | grind [findWatch] | grind (splits := 20) [findWatch, Option.isSome]
theorem findWatch_none (k : Nat) (l : List InotifyWatch) (h : findWatch k l = none) : ∀ e ∈ l, e.wd ≠ k := by
  induction l <;> first | grind [findWatch] | grind (splits := 20) [findWatch, Option.isSome]
theorem findWatch_isNone (k : Nat) (l : List InotifyWatch) (h : (findWatch k l).isSome = false) : findWatch k l = none := by
  induction l <;> first | grind [findWatch, Option.isSome] | grind (splits := 20) [findWatch, Option.isSome, Option.isSome]
theorem findWatch_uniq (l : List InotifyWatch) (e : InotifyWatch) (hn : NoDupWds l) (h : e ∈ l) : findWatch e.wd l = some e := by
  induction l <;> first | grind [findWatch, NoDupWds] | grind (splits := 20) [findWatch, NoDupWds, Option.isSome]
theorem rmWatchList_len (k : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatch k l = some e) : (rmWatchList k l).length + 1 = l.length := by
  induction l <;> first | grind [findWatch, rmWatchList] | grind (splits := 20) [findWatch, rmWatchList, Option.isSome]
theorem rmWatchList_mem (k : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ rmWatchList k l) : x ∈ l := by
  induction l <;> first | grind [rmWatchList] | grind (splits := 20) [rmWatchList, Option.isSome]
theorem NoDupWds_rmWatchList (k : Nat) (l : List InotifyWatch) (h : NoDupWds l) : NoDupWds (rmWatchList k l) := by
  induction l <;> first | grind [rmWatchList, NoDupWds, rmWatchList_mem] | grind (splits := 20) [rmWatchList, NoDupWds, rmWatchList_mem, Option.isSome]
theorem rmWatchList_ne (k : Nat) (l : List InotifyWatch) (x : InotifyWatch) (hn : NoDupWds l) (h : x ∈ rmWatchList k l) : x.wd ≠ k := by
  induction l <;> first | grind [rmWatchList, NoDupWds, rmWatchList_mem] | grind (splits := 20) [rmWatchList, NoDupWds, rmWatchList_mem, Option.isSome]
theorem countNormalEv_append (l m : List InotifyEvent) : countNormalEv (l ++ m) = countNormalEv l + countNormalEv m := by
  induction l <;> first | grind [countNormalEv] | grind (splits := 20) [countNormalEv, Option.isSome]
theorem countOverflowEv_append (l m : List InotifyEvent) : countOverflowEv (l ++ m) = countOverflowEv l + countOverflowEv m := by
  induction l <;> first | grind [countOverflowEv] | grind (splits := 20) [countOverflowEv, Option.isSome]
theorem NoDupWds_append (l : List InotifyWatch) (a : InotifyWatch) (h : NoDupWds l) (h2 : ∀ x ∈ l, x.wd ≠ a.wd) : NoDupWds (l ++ [a]) := by
  induction l <;> first | grind [NoDupWds] | grind (splits := 20) [NoDupWds, Option.isSome]
theorem NoDupWds_cat_wd (l m : List InotifyWatch) : NoDupWds (l ++ m) ↔ NoDupWds l ∧ NoDupWds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.wd ≠ y.wd := by
  induction l <;> first | grind [NoDupWds] | grind (splits := 20) [NoDupWds, Option.isSome]
theorem findWatch_gs (wd : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : findWatch wd l = some x) : x ∈ l ∧ (x.wd == wd) := by
  induction l <;> first | grind [findWatch] | grind (splits := 20) [findWatch, Option.isSome]
theorem findWatch_gn (wd : Nat) (l : List InotifyWatch) (h : findWatch wd l = none) : ∀ x ∈ l, ¬(x.wd == wd) := by
  induction l <;> first | grind [findWatch] | grind (splits := 20) [findWatch, Option.isSome]
theorem rmWatchList_gm (wd : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ rmWatchList wd l) : x ∈ l := by
  induction l <;> first | grind [rmWatchList] | grind (splits := 20) [rmWatchList, Option.isSome]
theorem rmWatchList_gk (wd : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ l) (hc : ¬(x.wd == wd)) : x ∈ rmWatchList wd l := by
  induction l <;> first | grind [rmWatchList] | grind (splits := 20) [rmWatchList, Option.isSome]
theorem rmWatchList_findWatch_gl (wd : Nat) (l : List InotifyWatch) (h : (findWatch wd l).isSome = true) : (rmWatchList wd l).length + 1 = l.length := by
  induction l <;> first | grind [rmWatchList, findWatch, Option.isSome] | grind (splits := 20) [rmWatchList, findWatch, Option.isSome, Option.isSome]
theorem countNormalEv_app_add  (l m : List InotifyEvent) : countNormalEv  (l ++ m) = countNormalEv  l + countNormalEv  m := by
  induction l <;> first | grind [countNormalEv] | grind (splits := 20) [countNormalEv, Option.isSome]
theorem countOverflowEv_app_add  (l m : List InotifyEvent) : countOverflowEv  (l ++ m) = countOverflowEv  l + countOverflowEv  m := by
  induction l <;> first | grind [countOverflowEv] | grind (splits := 20) [countOverflowEv, Option.isSome]
theorem enq_w (s : InotifyState) (e : InotifyEvent) : (enqueueNormalEv s e).watches = s.watches := by
  simp only [enqueueNormalEv]; (repeat' split) <;> rfl
theorem fw_none (wd : Nat) (l : List InotifyWatch) (h : ∀ x ∈ l, wd ≠ x.wd) : findWatch wd l = none := by
  induction l <;> grind [findWatch]
theorem fw_rm (wd : Nat) (l : List InotifyWatch) (h : NoDupWds l) : findWatch wd (rmWatchList wd l) = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [rmWatchList]; split
    · rename_i he; have he : a.wd = wd := by simpa using he
      exact fw_none _ _ (fun x hx => he ▸ h.1 x hx)
    · rename_i he; simp only [findWatch, he]; exact ih h.2
--nohint enq_w
--nohint fw_none
--nohint fw_rm

theorem step_ok (s : InotifyState) (op : InotifyOp) (h : ValidInotify s) : ValidInotify (stepInotify s op) := by
  simp only [ValidInotify] at h
  cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidInotify]); (repeat' apply And.intro) <;> first | omega | grind [ValidInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add] | grind (splits := 20) [ValidInotify, Option.isSome, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add, cases InotifyEvKind] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add, cases InotifyEvKind]) | ((skip) <;> grind [ValidInotify, Option.isSome, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add, cases InotifyEvKind]) | (simp_all [Option.isSome]; grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]) | grind (splits := 25) (ematch := 10) [ValidInotify, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add, cases InotifyEvKind]))
theorem run_ok (ops : List InotifyOp) : ∀ s, ValidInotify s → ValidInotify (runInotify s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidInotify (initInotify ) := by
  first | (simp [ValidInotify, initInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]; done) | grind [ValidInotify, initInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add] | (simp [ValidInotify, initInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]; omega)
theorem reach_ok  (ops : List InotifyOp) : ValidInotify (runInotify (initInotify ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runInotify (initInotify ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidInotify, initInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]; done) | grind [ValidInotify, initInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add] | (simp [ValidInotify, initInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]; omega))
  · grind [ValidInotify, stepInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]
  · grind [ValidInotify, stepInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]
  · rename_i s wd w hv hf ho
    simp only [stepInotify, hf, ho, if_true, enq_w]
    exact fw_rm _ _ hv.2.1
  · grind [ValidInotify, stepInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]
  · rename_i s wd w hv hf
    simp only [stepInotify, hf, enq_w]
    exact fw_rm _ _ hv.2.1
  · grind [ValidInotify, stepInotify, findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]
  · (simp_all [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, initInotify, stepInotify, runInotify, NoDupWds, ValidInotify, inotifyWitnessTrace, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]; done)
  · (simp_all [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, initInotify, stepInotify, runInotify, NoDupWds, ValidInotify, inotifyWitnessTrace, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | rfl | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | rfl | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | rfl | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> first | rfl | grind [findWatch, rmWatchList, countNormalEv, countOverflowEv, enqueueNormalEv, NoDupWds, findWatch_mem, findWatch_none, findWatch_isNone, findWatch_uniq, rmWatchList_len, rmWatchList_mem, NoDupWds_rmWatchList, rmWatchList_ne, countNormalEv_append, countOverflowEv_append, NoDupWds_append, NoDupWds_cat_wd, findWatch_gs, findWatch_gn, rmWatchList_gm, rmWatchList_gk, rmWatchList_findWatch_gl, countNormalEv_app_add, countOverflowEv_app_add]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
