/-
  AutoPrize (autoprize.org), problem linux-iouring-kbuf-pbuf-ring-inc-fsm
  Accepted 2026-12-30, proof id 59630, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumRemLen_append (l m : List PbufEntry) : sumRemLen (l ++ m) = sumRemLen l + sumRemLen m := by
  induction l <;> first | grind [sumRemLen] | grind (splits := 20) [sumRemLen, Option.isSome]
theorem sumRemLen_app_add  (l m : List PbufEntry) : sumRemLen  (l ++ m) = sumRemLen  l + sumRemLen  m := by
  induction l <;> first | grind [sumRemLen] | grind (splits := 20) [sumRemLen, Option.isSome]
--auto

theorem step_ok (s : PbufRingState) (op : PbufRingOp) (h : ValidPbufRing s) : ValidPbufRing (stepPbufRing s op) := by
  simp only [ValidPbufRing] at h
  cases op <;> (try simp only [stepPbufRing]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPbufRing]); (repeat' apply And.intro) <;> first | omega | grind [ValidPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add] | grind (splits := 20) [ValidPbufRing, Option.isSome, sumRemLen, sumRemLen_append, sumRemLen_app_add] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]) | ((skip) <;> grind [ValidPbufRing, Option.isSome, sumRemLen, sumRemLen_append, sumRemLen_app_add]) | (simp_all [Option.isSome]; grind [sumRemLen, sumRemLen_append, sumRemLen_app_add]) | grind (splits := 25) (ematch := 10) [ValidPbufRing, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumRemLen, sumRemLen_append, sumRemLen_app_add]))
theorem run_ok (ops : List PbufRingOp) : ∀ s, ValidPbufRing s → ValidPbufRing (runPbufRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) (inc : Bool) : ValidPbufRing (initPbufRing cap inc) := by
  first | (simp [ValidPbufRing, initPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]; done) | grind [ValidPbufRing, initPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add] | (simp [ValidPbufRing, initPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]; omega)
theorem reach_ok (cap : Nat) (inc : Bool) (ops : List PbufRingOp) : ValidPbufRing (runPbufRing (initPbufRing cap inc) ops) := run_ok ops _ (init_ok cap inc)
grind_pattern reach_ok => runPbufRing (initPbufRing cap inc) ops

theorem az1s (sz : PbufRingState) (op : PbufRingOp) (hv : ValidPbufRing sz) (h : True) : (True) ∧ (sz.head ≤ (stepPbufRing sz op).head) := by
  cases op <;> simp only [stepPbufRing, ValidPbufRing] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace]; done)
theorem az1 (opsz : List PbufRingOp) : ∀ sz : PbufRingState, ValidPbufRing sz → (True) → sz.head ≤ (runPbufRing sz opsz).head := by
  induction opsz with
  | nil => intro sz hv h; simp only [runPbufRing, ValidPbufRing] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az1s  sz op hv h
    have h2 := ih (stepPbufRing sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runPbufRing] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az1s
--nohint az1
theorem az2s (sz : PbufRingState) (op : PbufRingOp) (hv : ValidPbufRing sz) (h : True) : (True) ∧ (sz.tail ≤ (stepPbufRing sz op).tail) := by
  cases op <;> simp only [stepPbufRing, ValidPbufRing] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace]; done)
theorem az2 (opsz : List PbufRingOp) : ∀ sz : PbufRingState, ValidPbufRing sz → (True) → sz.tail ≤ (runPbufRing sz opsz).tail := by
  induction opsz with
  | nil => intro sz hv h; simp only [runPbufRing, ValidPbufRing] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az2s  sz op hv h
    have h2 := ih (stepPbufRing sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runPbufRing] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az2s
--nohint az2

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPbufRing, initPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]; done) | grind [ValidPbufRing, initPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add] | (simp [ValidPbufRing, initPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]; omega))
  · apply az1 <;> first | assumption | trivial | (simp_all; done) | grind
  · apply az2 <;> first | assumption | trivial | (simp_all; done) | grind
  · grind [ValidPbufRing, stepPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]
  · grind [ValidPbufRing, stepPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]
  · grind [ValidPbufRing, stepPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]
  · (simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace, sumRemLen_append, sumRemLen_app_add]; done)
  · (simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace, sumRemLen_append, sumRemLen_app_add]; done)
  · (simp_all [sumRemLen, initPbufRing, stepPbufRing, runPbufRing, ValidPbufRing, pbufWitnessTrace, sumRemLen_append, sumRemLen_app_add]; done)
  · grind [ValidPbufRing, stepPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]
  · grind [ValidPbufRing, stepPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]
  · grind [ValidPbufRing, stepPbufRing, sumRemLen, sumRemLen_append, sumRemLen_app_add]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
