/-
  AutoPrize (autoprize.org), problem linux-arch-x86-pat-memtype-interval-fsm
  Accepted 2026-12-30, proof id 59600, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllNonEmpty_mem (l : List MemRange) (e : MemRange) (h : AllNonEmpty l) (hm : e ∈ l) : e.start < e.endAddr := by
  induction l <;> first | grind [AllNonEmpty] | grind (splits := 20) [AllNonEmpty, Option.isSome]
theorem AllNonEmpty_append (l m : List MemRange) : AllNonEmpty (l ++ m) ↔ AllNonEmpty l ∧ AllNonEmpty m := by
  induction l <;> first | grind [AllNonEmpty] | grind (splits := 20) [AllNonEmpty, Option.isSome]
theorem removeExact_len_le (st en : Nat) (m : CacheMode) (l : List MemRange) : (removeExact st en m l).length ≤ l.length := by
  induction l <;> first | grind [removeExact] | grind (splits := 20) [removeExact, Option.isSome]
theorem removeExact_sub (st en : Nat) (m : CacheMode) (l : List MemRange) (x : MemRange) (h : x ∈ removeExact st en m l) : x ∈ l := by
  induction l <;> first | grind [removeExact] | grind (splits := 20) [removeExact, Option.isSome]
theorem AllNonEmpty_removeExact_p (st en : Nat) (m : CacheMode) (l : List MemRange) (h : AllNonEmpty l) : AllNonEmpty (removeExact st en m l) := by
  induction l <;> first | grind [removeExact, AllNonEmpty, removeExact_sub] | grind (splits := 20) [removeExact, AllNonEmpty, removeExact_sub, Option.isSome]
theorem AllNonEmpty_cat (l m : List MemRange) : AllNonEmpty (l ++ m) ↔ AllNonEmpty l ∧ AllNonEmpty m := by
  induction l <;> first | grind [AllNonEmpty] | grind (splits := 20) [AllNonEmpty, Option.isSome]
theorem hasConflict_gx (r : MemRange) (l : List MemRange) : hasConflict r l = true ↔ ∃ x ∈ l, (overlaps r x && x.mode != r.mode) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem hasExact_gx (st en : Nat) (m : CacheMode) (l : List MemRange) : hasExact st en m l = true ↔ ∃ x ∈ l, (x.start == st && x.endAddr == en && x.mode == m) := by
  induction l <;> first | grind [hasExact] | grind (splits := 20) [hasExact, Option.isSome]
theorem removeExact_gm (st en : Nat) (m : CacheMode) (l : List MemRange) (x : MemRange) (h : x ∈ removeExact st en m l) : x ∈ l := by
  induction l <;> first | grind [removeExact] | grind (splits := 20) [removeExact, Option.isSome]
theorem removeExact_gk (st en : Nat) (m : CacheMode) (l : List MemRange) (x : MemRange) (h : x ∈ l) (hc : ¬(x.start == st && x.endAddr == en && x.mode == m)) : x ∈ removeExact st en m l := by
  induction l <;> first | grind [removeExact] | grind (splits := 20) [removeExact, Option.isSome]
theorem removeExact_hasExact_gl (st en : Nat) (m : CacheMode) (l : List MemRange) (h : hasExact st en m l = true) : (removeExact st en m l).length + 1 = l.length := by
  induction l <;> first | grind [removeExact, hasExact] | grind (splits := 20) [removeExact, hasExact, Option.isSome]
theorem AllNonEmpty_gp  (l : List MemRange) (x : MemRange) (h : AllNonEmpty l) (hm : x ∈ l) : (x.start < x.endAddr) := by
  induction l <;> first | grind [AllNonEmpty] | grind (splits := 20) [AllNonEmpty, Option.isSome]
theorem hasConflict_app_or (r : MemRange) (l m : List MemRange) : hasConflict r (l ++ m) = (hasConflict r l || hasConflict r m) := by
  induction l <;> first | grind [hasConflict] | grind (splits := 20) [hasConflict, Option.isSome]
theorem ov_symm (a b : MemRange) : overlaps a b = overlaps b a := by
  simp only [overlaps]; grind
theorem no_app (l : List MemRange) (r : MemRange) (h : NoAliasConflict l) (hc : hasConflict r l = false) : NoAliasConflict (l ++ [r]) := by
  have key : ∀ x ∈ l, overlaps r x = true → x.mode = r.mode := by
    clear h
    induction l <;> grind [hasConflict, overlaps]
  intro a b ha hb hab
  simp only [List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact h a b ha hb hab
  · subst hb; exact key a ha (by rw [ov_symm]; exact hab)
  · subst ha; exact (key b hb hab).symm
  · subst ha; subst hb; rfl
theorem no_sub (l m : List MemRange) (h : NoAliasConflict l) (hs : ∀ x ∈ m, x ∈ l) : NoAliasConflict m :=
  fun a b ha hb hab => h a b (hs a ha) (hs b hb) hab
theorem has_ov (l : List MemRange) (r e : MemRange) (he : e ∈ l) (ho : overlaps r e = true) (hm : e.mode ≠ r.mode) : hasConflict r l = true := by
  induction l <;> grind [hasConflict, overlaps]
--nohint ov_symm
--nohint no_sub

theorem step_ok (s : PatState) (op : PatOp) (h : ValidPat s) : ValidPat (stepPat s op) := by
  simp only [ValidPat] at h
  cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPat]); (repeat' apply And.intro) <;> first | omega | grind [ValidPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov] | grind (splits := 20) [ValidPat, Option.isSome, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov, cases CacheMode] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov, cases CacheMode]) | ((skip) <;> grind [ValidPat, Option.isSome, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov, cases CacheMode]) | (simp_all [Option.isSome]; grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]) | grind (splits := 25) (ematch := 10) [ValidPat, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov, cases CacheMode]))
theorem run_ok (ops : List PatOp) : ∀ s, ValidPat s → ValidPat (runPat s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPat (initPat ) := by
  first | (simp [ValidPat, initPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]; done) | grind [ValidPat, initPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov] | (simp [ValidPat, initPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]; omega)
theorem reach_ok  (ops : List PatOp) : ValidPat (runPat (initPat ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPat (initPat ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPat, initPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]; done) | grind [ValidPat, initPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov] | (simp [ValidPat, initPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | rfl | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | rfl | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | rfl | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPat]) <;> (repeat' split) <;> first | rfl | grind [overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]))
  · grind [ValidPat, stepPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]
  · grind [ValidPat, stepPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]
  · grind [ValidPat, stepPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]
  · grind [ValidPat, stepPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]
  · grind [ValidPat, stepPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]
  · grind [ValidPat, stepPat, overlaps, hasConflict, hasExact, removeExact, AllNonEmpty, NoAliasConflict, AllNonEmpty_mem, AllNonEmpty_append, removeExact_len_le, removeExact_sub, AllNonEmpty_removeExact_p, AllNonEmpty_cat, hasConflict_gx, hasExact_gx, removeExact_gm, removeExact_gk, removeExact_hasExact_gl, AllNonEmpty_gp, hasConflict_app_or, no_app, has_ov]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
