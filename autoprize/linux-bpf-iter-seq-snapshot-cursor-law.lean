/-
  AutoPrize (autoprize.org), problem linux-bpf-iter-seq-snapshot-cursor-law
  Accepted 2026-12-30, proof id 59488, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem noDupIdx_append (l : List Nat) (a : Nat) (h : noDupIdx l) (h2 : a ∉ l) : noDupIdx (l ++ [a]) := by
  induction l <;> first | grind [noDupIdx] | grind (splits := 20) [noDupIdx, Option.isSome]
theorem noDupIdx_app (l : List Nat) (m : List Nat) (h : noDupIdx (l ++ m)) : noDupIdx l := by
  induction l <;> first | grind [noDupIdx] | grind (splits := 20) [noDupIdx, Option.isSome]
theorem noDupIdx_cat (l m : List Nat) : noDupIdx (l ++ m) ↔ noDupIdx l ∧ noDupIdx m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupIdx] | grind (splits := 20) [noDupIdx, Option.isSome]
theorem snap_const (ops : List IterOp) : ∀ s, (runIter s ops).snapshot = s.snapshot := by
  induction ops with
  | nil => intro s; rfl
  | cons a t ih => intro s; refine (ih _).trans ?_; cases a <;> simp only [stepIter] <;> (repeat' split) <;> rfl

theorem step_ok (s : BpfIterState) (op : IterOp) (h : ValidIter s) : ValidIter (stepIter s op) := by
  simp only [ValidIter] at h
  cases op <;> (try simp only [stepIter]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIter]); (repeat' apply And.intro) <;> first | omega | grind [ValidIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const] | grind (splits := 20) [ValidIter, Option.isSome, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const] | (simp_all; done) | (simp_all [Option.isSome]; grind [noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const])))
theorem run_ok (ops : List IterOp) : ∀ s, ValidIter s → ValidIter (runIter s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (snapshot : List IterElem) (bufCap : Nat) : ValidIter (initIter snapshot bufCap) := by
  first | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; done) | grind [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const] | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; omega)
theorem reach_ok (snapshot : List IterElem) (bufCap : Nat) (ops : List IterOp) : ValidIter (runIter (initIter snapshot bufCap) ops) := run_ok ops _ (init_ok snapshot bufCap)
grind_pattern reach_ok => runIter (initIter snapshot bufCap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; done) | grind [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const] | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; omega))
  · ((try simp only [stepIter]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidIter, stepIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIter]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIter]) <;> (repeat' split) <;> first | rfl | grind [noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]))
  · grind [ValidIter, stepIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidIter, stepIter, Option.isSome, noDupIdx, initIter, stepIter, runIter, ValidIter, wIterSnap, wIterOps, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]
  · grind [ValidIter, stepIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]
  · grind [ValidIter, stepIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]
  · grind [ValidIter, stepIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]
  · grind [ValidIter, stepIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]
  · grind [ValidIter, stepIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]
  · (simp_all [noDupIdx, initIter, stepIter, runIter, ValidIter, wIterSnap, wIterOps, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; done)
  · (simp_all [noDupIdx, initIter, stepIter, runIter, ValidIter, wIterSnap, wIterOps, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; done)
  · (with_reducible apply run_ok; first | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; done) | grind [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const] | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; done) | grind [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const] | (simp [ValidIter, initIter, noDupIdx, noDupIdx_append, noDupIdx_app, noDupIdx_cat, snap_const]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
