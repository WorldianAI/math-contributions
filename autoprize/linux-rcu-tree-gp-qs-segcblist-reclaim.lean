/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-gp-qs-segcblist-reclaim
  Accepted 2026-12-31, proof id 59703, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--auto

theorem step_ok (s : RcuState) (op : RcuOp) (h : ValidRcu s) : ValidRcu (stepRcu s op) := by
  simp only [ValidRcu] at h
  cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcu]); (repeat' apply And.intro) <;> first | omega | grind [ValidRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | grind (splits := 20) [ValidRcu, Option.isSome, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, cases CpuId] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, cases CpuId]) | ((skip) <;> grind [ValidRcu, Option.isSome, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, cases CpuId]) | (simp_all [Option.isSome]; grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]) | grind (splits := 25) (ematch := 10) [ValidRcu, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, cases CpuId]))
theorem run_ok (ops : List RcuOp) : ∀ s, ValidRcu s → ValidRcu (runRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRcu (initRcu ) := by
  first | (simp [ValidRcu, initRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidRcu, initRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidRcu, initRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok  (ops : List RcuOp) : ValidRcu (runRcu (initRcu ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRcu (initRcu ) ops

theorem az10s (sz : RcuState) (op : RcuOp) (h : True) : (True) ∧ (sz.gpSeq ≤ (stepRcu sz op).gpSeq) := by
  cases op <;> simp only [stepRcu] at * <;> (repeat' split) <;> first | (simp_all; done) | ((repeat' cases ‹CpuId›) <;> simp_all [setCpu, getCpu] <;> omega) | (simp_all; done) | (simp_all; omega) | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done)
theorem az10 (opsz : List RcuOp) : ∀ sz : RcuState, (True) → sz.gpSeq ≤ (runRcu sz opsz).gpSeq := by
  induction opsz with
  | nil => intro sz h; simp only [runRcu] at * <;> first | (simp_all; done) | omega | grind | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az10s  sz op h
    have h2 := ih (stepRcu sz op) h1.1
    have h3 := h1.2
    simp only [runRcu] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az10s
--nohint az10
theorem az11s (sz : RcuState) (op : RcuOp) (h : True) : (True) ∧ (sz.enqTotal ≤ (stepRcu sz op).enqTotal) := by
  cases op <;> simp only [stepRcu] at * <;> (repeat' split) <;> first | (simp_all; done) | ((repeat' cases ‹CpuId›) <;> simp_all [setCpu, getCpu] <;> omega) | (simp_all; done) | (simp_all; omega) | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done)
theorem az11 (opsz : List RcuOp) : ∀ sz : RcuState, (True) → sz.enqTotal ≤ (runRcu sz opsz).enqTotal := by
  induction opsz with
  | nil => intro sz h; simp only [runRcu] at * <;> first | (simp_all; done) | omega | grind | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az11s  sz op h
    have h2 := ih (stepRcu sz op) h1.1
    have h3 := h1.2
    simp only [runRcu] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az11s
--nohint az11
theorem az12s (sz : RcuState) (op : RcuOp) (h : True) : (True) ∧ (sz.invokedTotal ≤ (stepRcu sz op).invokedTotal) := by
  cases op <;> simp only [stepRcu] at * <;> (repeat' split) <;> first | (simp_all; done) | ((repeat' cases ‹CpuId›) <;> simp_all [setCpu, getCpu] <;> omega) | (simp_all; done) | (simp_all; omega) | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done)
theorem az12 (opsz : List RcuOp) : ∀ sz : RcuState, (True) → sz.invokedTotal ≤ (runRcu sz opsz).invokedTotal := by
  induction opsz with
  | nil => intro sz h; simp only [runRcu] at * <;> first | (simp_all; done) | omega | grind | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az12s  sz op h
    have h2 := ih (stepRcu sz op) h1.1
    have h3 := h1.2
    simp only [runRcu] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az12s
--nohint az12
theorem az13s (sz : RcuState) (op : RcuOp) (h : True) : (True) ∧ (sz.gpCompletedTotal ≤ (stepRcu sz op).gpCompletedTotal) := by
  cases op <;> simp only [stepRcu] at * <;> (repeat' split) <;> first | (simp_all; done) | ((repeat' cases ‹CpuId›) <;> simp_all [setCpu, getCpu] <;> omega) | (simp_all; done) | (simp_all; omega) | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done)
theorem az13 (opsz : List RcuOp) : ∀ sz : RcuState, (True) → sz.gpCompletedTotal ≤ (runRcu sz opsz).gpCompletedTotal := by
  induction opsz with
  | nil => intro sz h; simp only [runRcu] at * <;> first | (simp_all; done) | omega | grind | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az13s  sz op h
    have h2 := ih (stepRcu sz op) h1.1
    have h3 := h1.2
    simp only [runRcu] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az13s
--nohint az13
theorem az14s (sz : RcuState) (op : RcuOp) (h : True) : (True) ∧ (sz.qsBlockedTotal ≤ (stepRcu sz op).qsBlockedTotal) := by
  cases op <;> simp only [stepRcu] at * <;> (repeat' split) <;> first | (simp_all; done) | ((repeat' cases ‹CpuId›) <;> simp_all [setCpu, getCpu] <;> omega) | (simp_all; done) | (simp_all; omega) | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]; done)
theorem az14 (opsz : List RcuOp) : ∀ sz : RcuState, (True) → sz.qsBlockedTotal ≤ (runRcu sz opsz).qsBlockedTotal := by
  induction opsz with
  | nil => intro sz h; simp only [runRcu] at * <;> first | (simp_all; done) | omega | grind | grind [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az14s  sz op h
    have h2 := ih (stepRcu sz op) h1.1
    have h3 := h1.2
    simp only [runRcu] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az14s
--nohint az14

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcu, initRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidRcu, initRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidRcu, initRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · (simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · grind [ValidRcu, stepRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRcu, stepRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRcu, stepRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRcu, stepRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRcu, stepRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRcu, stepRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidRcu, stepRcu, NoDupNat, getCpu, setCpu, clearAllQs, allQsReported, allCbIds, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · apply az10 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az11 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az12 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az13 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az14 <;> first | assumption | trivial | (simp_all; done) | grind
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
