/-
  AutoPrize (autoprize.org), problem linux-bpf-arena-vma-page-alloc-fsm
  Accepted 2026-12-30, proof id 59603, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem noDup_append (l : List Nat) (a : Nat) (h : noDup l) (h2 : a ∉ l) : noDup (l ++ [a]) := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_app (l : List Nat) (m : List Nat) (h : noDup (l ++ m)) : noDup l := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_cat (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem allInRange_cat (k : Nat) (l m : List Nat) : allInRange k (l ++ m) ↔ allInRange k l ∧ allInRange k m := by
  induction l <;> first | grind [allInRange] | grind (splits := 20) [allInRange, Option.isSome]
theorem allInRange_mono (k j : Nat) (l : List Nat) (h : allInRange k l) (hj : k ≤ j) : allInRange j l := by
  induction l <;> first | grind [allInRange] | grind (splits := 20) [allInRange, Option.isSome]
theorem allInRange_lt (k : Nat) (l : List Nat) (e : Nat) (h : allInRange k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allInRange] | grind (splits := 20) [allInRange, Option.isSome]
theorem allInRange_gp (bound : Nat) (l : List Nat) : allInRange bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allInRange] | grind (splits := 20) [allInRange, Option.isSome]
theorem noDup_nap (l m : List Nat) : noDup (l ++ m) ↔ noDup l ∧ noDup m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDup] | grind (splits := 20) [noDup, Option.isSome]
theorem noDup_nfi (p : Nat → Bool) (l : List Nat) (h : noDup l) : noDup (l.filter p) := by
  induction l <;> first | grind [noDup, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDup, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDup_ner (x : Nat) (l : List Nat) (h : noDup l) : noDup (l.erase x) := by
  induction l <;> first | grind [noDup, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDup, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDup_nfl (k : Nat) (l : List Nat) (h : noDup l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDup, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDup, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem er_nd (x : Nat) (l : List Nat) (h : noDup l) : noDup (l.erase x) := by
  induction l <;> grind [noDup, List.erase_cons, List.mem_of_mem_erase]
theorem er_r (b x : Nat) (l : List Nat) (h : allInRange b l) : allInRange b (l.erase x) := by
  induction l <;> grind [allInRange, List.erase_cons]

theorem step_ok (s : ArenaState) (op : ArenaOp) (h : ValidArena s) : ValidArena (stepArena s op) := by
  simp only [ValidArena] at h
  cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidArena]); (repeat' apply And.intro) <;> first | omega | grind [ValidArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r] | grind (splits := 20) [ValidArena, Option.isSome, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r, cases ArenaPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r, cases ArenaPhase]) | ((cases hq0 : s.phase) <;> grind [ValidArena, Option.isSome, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r, cases ArenaPhase]) | (simp_all [Option.isSome]; grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]) | grind (splits := 25) (ematch := 10) [ValidArena, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r, cases ArenaPhase]))
theorem run_ok (ops : List ArenaOp) : ∀ s, ValidArena s → ValidArena (runArena s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (pages : Nat) : ValidArena (initArena pages) := by
  first | (simp [ValidArena, initArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done) | grind [ValidArena, initArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r] | (simp [ValidArena, initArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; omega)
theorem reach_ok (pages : Nat) (ops : List ArenaOp) : ValidArena (runArena (initArena pages) ops) := run_ok ops _ (init_ok pages)
grind_pattern reach_ok => runArena (initArena pages) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidArena, initArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done) | grind [ValidArena, initArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r] | (simp [ValidArena, initArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
       | cons op t ih =>
         simp only [runArena] at *
         have h1 := ih (stepArena s op)
         cases op <;> simp only [stepArena] at * <;> (repeat' split at *) <;> first | omega | grind [ValidArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
       | cons op t ih =>
         simp only [runArena] at *
         have h1 := ih (stepArena s op)
         cases op <;> simp only [stepArena] at * <;> (repeat' split at *) <;> first | omega | grind [ValidArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
       | cons op t ih =>
         simp only [runArena] at *
         have h1 := ih (stepArena s op)
         cases op <;> simp only [stepArena] at * <;> (repeat' split at *) <;> first | omega | grind [ValidArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
       | cons op t ih =>
         simp only [runArena] at *
         have h1 := ih (stepArena s op)
         cases op <;> simp only [stepArena] at * <;> (repeat' split at *) <;> first | omega | grind [ValidArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
       | cons op t ih =>
         simp only [runArena] at *
         have h1 := ih (stepArena s op)
         cases op <;> simp only [stepArena] at * <;> (repeat' split at *) <;> first | omega | grind [ValidArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · grind [ValidArena, stepArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
  · grind [ValidArena, stepArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · (simp_all [noDup, allInRange, initArena, stepArena, runArena, ValidArena, arenaWitnessOps, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]; done)
  · grind [ValidArena, stepArena, noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | rfl | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | rfl | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | rfl | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | rfl | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | rfl | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | rfl | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> first | rfl | grind [noDup, allInRange, noDup_append, noDup_app, noDup_cat, allInRange_cat, allInRange_mono, allInRange_lt, allInRange_gp, noDup_nap, noDup_nfi, noDup_ner, noDup_nfl, er_nd, er_r]))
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
