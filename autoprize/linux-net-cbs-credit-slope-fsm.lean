/-
  AutoPrize (autoprize.org), problem linux-net-cbs-credit-slope-fsm
  Accepted 2026-12-31, proof id 59694, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allPos_mem (l : List Nat) (e : Nat) (h : allPos l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem sumNat_append (l m : List Nat) : sumNat (l ++ m) = sumNat l + sumNat m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
theorem allPos_append (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allPos_cat (l m : List Nat) : allPos (l ++ m) ↔ allPos l ∧ allPos m := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem allPos_gp  (l : List Nat) (x : Nat) (h : allPos l) (hm : x ∈ l) : (1 ≤ x) := by
  induction l <;> first | grind [allPos] | grind (splits := 20) [allPos, Option.isSome]
theorem sumNat_app_add  (l m : List Nat) : sumNat  (l ++ m) = sumNat  l + sumNat  m := by
  induction l <;> first | grind [sumNat] | grind (splits := 20) [sumNat, Option.isSome]
--auto

theorem step_ok (s : CbsState) (op : CbsOp) (h : ValidCbs s) : ValidCbs (stepCbs s op) := by
  simp only [ValidCbs] at h
  cases op <;> (try simp only [stepCbs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCbs]); (repeat' apply And.intro) <;> first | omega | grind [ValidCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add] | grind (splits := 20) [ValidCbs, Option.isSome, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]) | ((skip) <;> grind [ValidCbs, Option.isSome, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]) | (simp_all [Option.isSome]; grind [sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]) | grind (splits := 25) (ematch := 10) [ValidCbs, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]))
theorem run_ok (ops : List CbsOp) : ∀ s, ValidCbs s → ValidCbs (runCbs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (hiIn loIn idleIn sendIn limIn : Nat) : ValidCbs (initCbs hiIn loIn idleIn sendIn limIn) := by
  first | (simp [ValidCbs, initCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; done) | grind [ValidCbs, initCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add] | (simp [ValidCbs, initCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; omega)
theorem reach_ok (hiIn loIn idleIn sendIn limIn : Nat) (ops : List CbsOp) : ValidCbs (runCbs (initCbs hiIn loIn idleIn sendIn limIn) ops) := run_ok ops _ (init_ok hiIn loIn idleIn sendIn limIn)
grind_pattern reach_ok => runCbs (initCbs hiIn loIn idleIn sendIn limIn) ops

theorem az14s (sz : CbsState) (op : CbsOp) (hv : ValidCbs sz) (h : True) : (True) ∧ (sz.enqueued ≤ (stepCbs sz op).enqueued) := by
  cases op <;> simp only [stepCbs, ValidCbs] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps] | (rename_i xx _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done)
theorem az14 (opsz : List CbsOp) : ∀ sz : CbsState, ValidCbs sz → (True) → sz.enqueued ≤ (runCbs sz opsz).enqueued := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCbs, ValidCbs] at * <;> first | (simp_all; done) | omega | grind | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az14s  sz op hv h
    have h2 := ih (stepCbs sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCbs] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az14s
--nohint az14
theorem az15s (sz : CbsState) (op : CbsOp) (hv : ValidCbs sz) (h : True) : (True) ∧ (sz.sent ≤ (stepCbs sz op).sent) := by
  cases op <;> simp only [stepCbs, ValidCbs] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps] | (rename_i xx _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done)
theorem az15 (opsz : List CbsOp) : ∀ sz : CbsState, ValidCbs sz → (True) → sz.sent ≤ (runCbs sz opsz).sent := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCbs, ValidCbs] at * <;> first | (simp_all; done) | omega | grind | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az15s  sz op hv h
    have h2 := ih (stepCbs sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCbs] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az15s
--nohint az15
theorem az16s (sz : CbsState) (op : CbsOp) (hv : ValidCbs sz) (h : True) : (True) ∧ (sz.dropped ≤ (stepCbs sz op).dropped) := by
  cases op <;> simp only [stepCbs, ValidCbs] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps] | (rename_i xx _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done)
theorem az16 (opsz : List CbsOp) : ∀ sz : CbsState, ValidCbs sz → (True) → sz.dropped ≤ (runCbs sz opsz).dropped := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCbs, ValidCbs] at * <;> first | (simp_all; done) | omega | grind | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az16s  sz op hv h
    have h2 := ih (stepCbs sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCbs] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az16s
--nohint az16
theorem az17s (sz : CbsState) (op : CbsOp) (hv : ValidCbs sz) (h : True) : (True) ∧ (sz.creditStalls ≤ (stepCbs sz op).creditStalls) := by
  cases op <;> simp only [stepCbs, ValidCbs] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps] | (rename_i xx _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]; done)
theorem az17 (opsz : List CbsOp) : ∀ sz : CbsState, ValidCbs sz → (True) → sz.creditStalls ≤ (runCbs sz opsz).creditStalls := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCbs, ValidCbs] at * <;> first | (simp_all; done) | omega | grind | grind [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps]
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az17s  sz op hv h
    have h2 := ih (stepCbs sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCbs] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az17s
--nohint az17

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCbs, initCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; done) | grind [ValidCbs, initCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add] | (simp [ValidCbs, initCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; omega))
  · (simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; done)
  · (simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; done)
  · (simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; done)
  · (simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; done)
  · (simp_all [sumNat, allPos, initCbs, stepCbs, runCbs, ValidCbs, cbsWitnessOps, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]; done)
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · grind [ValidCbs, stepCbs, sumNat, allPos, allPos_mem, sumNat_append, allPos_append, allPos_cat, allPos_gp, sumNat_app_add]
  · apply az14 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az15 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az16 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az17 <;> first | assumption | trivial | (simp_all; done) | grind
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
  · decide +kernel
  · decide +kernel
