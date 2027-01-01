/-
  AutoPrize (autoprize.org), problem linux-arch-x86-mce-monarch-barrier-fsm
  Accepted 2026-12-30, proof id 59501, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasCpu_iff (k : Nat) (l : List Nat) : hasCpu k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasCpu] | grind (splits := 20) [hasCpu, Option.isSome]
theorem removeCpu_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeCpu k l) : x ∈ l := by
  induction l <;> first | grind [removeCpu] | grind (splits := 20) [removeCpu, Option.isSome]
theorem removeCpu_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeCpu k l).length + 1 = l.length := by
  induction l <;> first | grind [removeCpu] | grind (splits := 20) [removeCpu, Option.isSome]
theorem removeCpu_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeCpu k l = l := by
  induction l <;> first | grind [removeCpu] | grind (splits := 20) [removeCpu, Option.isSome]
theorem removeCpu_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeCpu k l := by
  induction l <;> first | grind [removeCpu] | grind (splits := 20) [removeCpu, Option.isSome]
theorem NoDupNat_removeCpu (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeCpu k l) := by
  induction l <;> first | grind [removeCpu, NoDupNat, removeCpu_mem, hasCpu_iff] | grind (splits := 20) [removeCpu, NoDupNat, removeCpu_mem, hasCpu_iff, Option.isSome]
theorem removeCpu_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeCpu k l := by
  induction l <;> first | grind [removeCpu, NoDupNat, removeCpu_mem, hasCpu_iff] | grind (splits := 20) [removeCpu, NoDupNat, removeCpu_mem, hasCpu_iff, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasCpu_iff] | grind (splits := 20) [NoDupNat, hasCpu_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasCpu_iff] | grind (splits := 20) [NoDupNat, hasCpu_iff, Option.isSome]
theorem AllLtNat_cat (k : Nat) (l m : List Nat) : AllLtNat k (l ++ m) ↔ AllLtNat k l ∧ AllLtNat k m := by
  induction l <;> first | grind [AllLtNat] | grind (splits := 20) [AllLtNat, Option.isSome]
theorem AllLtNat_removeCpu_p (k : Nat) (q : Nat) (l : List Nat) (h : AllLtNat k l) : AllLtNat k (removeCpu q l) := by
  induction l <;> first | grind [AllLtNat, removeCpu] | grind (splits := 20) [AllLtNat, removeCpu, Option.isSome]
theorem AllLtNat_mono (k j : Nat) (l : List Nat) (h : AllLtNat k l) (hj : k ≤ j) : AllLtNat j l := by
  induction l <;> first | grind [AllLtNat] | grind (splits := 20) [AllLtNat, Option.isSome]
theorem AllLtNat_lt (k : Nat) (l : List Nat) (e : Nat) (h : AllLtNat k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [AllLtNat] | grind (splits := 20) [AllLtNat, Option.isSome]
theorem hasCpu_app_or (c : Nat) (l m : List Nat) : hasCpu c (l ++ m) = (hasCpu c l || hasCpu c m) := by
  induction l <;> first | grind [hasCpu] | grind (splits := 20) [hasCpu, Option.isSome]
theorem step_ok (s : MceState) (op : MceOp) (h : ValidMce s) : ValidMce (stepMce s op) := by
  simp only [ValidMce] at h
  cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMce]); (repeat' apply And.intro) <;> first | omega | grind [ValidMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or] | grind (splits := 20) [ValidMce, Option.isSome, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or, cases McePhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or])))
theorem run_ok (ops : List MceOp) : ∀ s, ValidMce s → ValidMce (runMce s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidMce (initMce n) := by
  first | (simp [ValidMce, initMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; done) | grind [ValidMce, initMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or] | (simp [ValidMce, initMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; omega)
theorem reach_ok (n : Nat) (ops : List MceOp) : ValidMce (runMce (initMce n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runMce (initMce n) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMce, initMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; done) | grind [ValidMce, initMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or] | (simp [ValidMce, initMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]
       | cons op t ih =>
         simp only [runMce] at *
         have h1 := ih (stepMce s op)
         cases op <;> simp only [stepMce] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]))
  · grind [ValidMce, stepMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]
  · grind [ValidMce, stepMce, hasCpu, removeCpu, NoDupNat, AllLtNat, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]
  · (simp_all [hasCpu, removeCpu, NoDupNat, AllLtNat, initMce, stepMce, runMce, ValidMce, mceWitnessTrace, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; done)
  · (simp_all [hasCpu, removeCpu, NoDupNat, AllLtNat, initMce, stepMce, runMce, ValidMce, mceWitnessTrace, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; done)
  · (simp_all [hasCpu, removeCpu, NoDupNat, AllLtNat, initMce, stepMce, runMce, ValidMce, mceWitnessTrace, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; done)
  · (simp_all [hasCpu, removeCpu, NoDupNat, AllLtNat, initMce, stepMce, runMce, ValidMce, mceWitnessTrace, hasCpu_iff, removeCpu_mem, removeCpu_len, removeCpu_len0, removeCpu_memne, NoDupNat_removeCpu, removeCpu_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, AllLtNat_cat, AllLtNat_removeCpu_p, AllLtNat_mono, AllLtNat_lt, hasCpu_app_or]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
