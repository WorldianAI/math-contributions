/-
  AutoPrize (autoprize.org), problem linux-percpu-refcount-atomic-kill-reinit-conserve
  Accepted 2026-12-31, proof id 59842, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem al (i : Nat) (d : Int) (l : List Int) : (addAt i d l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> simp [addAt]
  | cons a t ih => cases i <;> simp [addAt, ih]
theorem as (i : Nat) (d : Int) (l : List Int) (h : i < l.length) : sumInts (addAt i d l) = sumInts l + d := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp only [addAt, sumInts]; omega
    | succ i => simp only [addAt, sumInts]; rw [ih i (by simpa using h)]; omega
theorem sr (n : Nat) : sumInts (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, sumInts, ih]; rfl
theorem za (l : List Int) (h : ∀ x ∈ l, x = 0) : sumInts l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumInts, ih (fun x hx => h x (by simp [hx])), h a (by simp)]; rfl

theorem step_ok (s : PercpuRefState) (op : PercpuRefOp) (h : ValidPercpuRef s) : ValidPercpuRef (stepPercpuRef s op) := by
  simp only [ValidPercpuRef] at h
  cases op <;> (try simp only [stepPercpuRef]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPercpuRef]); (repeat' apply And.intro) <;> first | omega | grind [ValidPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za] | grind (splits := 20) [ValidPercpuRef, Option.isSome, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za, cases RefMode] | (simp_all; done) | ((cases hq0 : s.mode) <;> simp_all [Option.isSome] <;> grind [ValidPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za, cases RefMode]) | ((cases hq0 : s.mode) <;> grind [ValidPercpuRef, Option.isSome, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za, cases RefMode]) | (simp_all [Option.isSome]; grind [sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]) | grind (splits := 25) (ematch := 10) [ValidPercpuRef, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za, cases RefMode]))
theorem run_ok (ops : List PercpuRefOp) : ∀ s, ValidPercpuRef s → ValidPercpuRef (runPercpuRef s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (n : Nat) : ValidPercpuRef (initPercpuRef n) := by
  first | (simp [ValidPercpuRef, initPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]; done) | grind [ValidPercpuRef, initPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za] | (simp [ValidPercpuRef, initPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]; omega)
theorem reach_ok (n : Nat) (ops : List PercpuRefOp) : ValidPercpuRef (runPercpuRef (initPercpuRef n) ops) := run_ok ops _ (init_ok n)
grind_pattern reach_ok => runPercpuRef (initPercpuRef n) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPercpuRef, initPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]; done) | grind [ValidPercpuRef, initPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za] | (simp [ValidPercpuRef, initPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]; omega))
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · grind [ValidPercpuRef, stepPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]
  · grind [ValidPercpuRef, stepPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]
  · grind [ValidPercpuRef, stepPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]
  · grind [ValidPercpuRef, stepPercpuRef, sumInts, addAt, userRefs, effectiveCount, al, as, sr, za]
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
  · (simp_all [sumInts, addAt, initPercpuRef, userRefs, effectiveCount, stepPercpuRef, runPercpuRef, ValidPercpuRef, percpuRefWitnessTrace, al, as, sr, za]; done)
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
