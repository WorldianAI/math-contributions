/-
  AutoPrize (autoprize.org), problem linux-trace-kprobe-filter-ctx-nest-cap
  Accepted 2026-12-31, proof id 61257, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeCtx_len_le (c : TraceCtx) (l : List TraceCtx) : (removeCtx c l).length ≤ l.length := by
  induction l <;> first | grind [removeCtx] | grind (splits := 20) [removeCtx, Option.isSome]
theorem removeCtx_sub (c : TraceCtx) (l : List TraceCtx) (x : TraceCtx) (h : x ∈ removeCtx c l) : x ∈ l := by
  induction l <;> first | grind [removeCtx] | grind (splits := 20) [removeCtx, Option.isSome]
theorem NoDupCtx_removeCtx_p (c : TraceCtx) (l : List TraceCtx) (h : NoDupCtx l) : NoDupCtx (removeCtx c l) := by
  induction l <;> first | grind [removeCtx, NoDupCtx, removeCtx_sub] | grind (splits := 20) [removeCtx, NoDupCtx, removeCtx_sub, Option.isSome]
theorem memCtx_iff (k : TraceCtx) (l : List TraceCtx) : memCtx k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memCtx] | grind (splits := 20) [memCtx, Option.isSome]
theorem memCtx_gx (c : TraceCtx) (l : List TraceCtx) : memCtx c l = true ↔ ∃ x ∈ l, ((x == c)) := by
  induction l <;> first | grind [memCtx] | grind (splits := 20) [memCtx, Option.isSome]
theorem removeCtx_gm (c : TraceCtx) (l : List TraceCtx) (x : TraceCtx) (h : x ∈ removeCtx c l) : x ∈ l := by
  induction l <;> first | grind [removeCtx] | grind (splits := 20) [removeCtx, Option.isSome]
theorem removeCtx_gk (c : TraceCtx) (l : List TraceCtx) (x : TraceCtx) (h : x ∈ l) (hc : ¬(x == c)) : x ∈ removeCtx c l := by
  induction l <;> first | grind [removeCtx] | grind (splits := 20) [removeCtx, Option.isSome]
theorem memCtx_app_or (c : TraceCtx) (l m : List TraceCtx) : memCtx c (l ++ m) = (memCtx c l || memCtx c m) := by
  induction l <;> first | grind [memCtx] | grind (splits := 20) [memCtx, Option.isSome]
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
--auto
theorem bq (a b : TraceCtx) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem en (e : PredExpr) (v : Env) : evalShortCircuit (.pNot e) v = (!(evalShortCircuit e v).1, (evalShortCircuit e v).2) := rfl
theorem ea (l r : PredExpr) (v : Env) : evalShortCircuit (.pAnd l r) v = if !(evalShortCircuit l v).1 then (false, (evalShortCircuit l v).2) else ((evalShortCircuit r v).1, (evalShortCircuit l v).2 + (evalShortCircuit r v).2) := rfl
theorem eo (l r : PredExpr) (v : Env) : evalShortCircuit (.pOr l r) v = if (evalShortCircuit l v).1 then (true, (evalShortCircuit l v).2) else ((evalShortCircuit r v).1, (evalShortCircuit l v).2 + (evalShortCircuit r v).2) := rfl
theorem ev (v : Env) (e : PredExpr) : (evalShortCircuit e v).1 = evalDenot e v ∧ (evalShortCircuit e v).2 ≤ leafCount e := by
  induction e with
  | pTrue => exact ⟨rfl, Nat.le_refl _⟩
  | pFalse => exact ⟨rfl, Nat.le_refl _⟩
  | pEq a b => exact ⟨rfl, Nat.le_refl _⟩
  | pLt a b => exact ⟨rfl, Nat.le_refl _⟩
  | pNot e ih => rw [en]; exact ⟨congrArg _ ih.1, ih.2⟩
  | pAnd l r i1 i2 =>
    obtain ⟨a1, a2⟩ := i1; obtain ⟨b1, b2⟩ := i2; rw [ea]; simp only [evalDenot, leafCount, ← a1, ← b1]
    cases (evalShortCircuit l v).1
    · exact ⟨rfl, Nat.le_trans a2 (Nat.le_add_right _ _)⟩
    · exact ⟨rfl, Nat.add_le_add a2 b2⟩
  | pOr l r i1 i2 =>
    obtain ⟨a1, a2⟩ := i1; obtain ⟨b1, b2⟩ := i2; rw [eo]; simp only [evalDenot, leafCount, ← a1, ← b1]
    cases (evalShortCircuit l v).1
    · exact ⟨rfl, Nat.add_le_add a2 b2⟩
    · exact ⟨rfl, Nat.le_trans a2 (Nat.le_add_right _ _)⟩
theorem me (c : TraceCtx) (l : List TraceCtx) : memCtx c l = true ↔ c ∈ l := by
  induction l with
  | nil => simp [memCtx]
  | cons a t ih => simp only [memCtx, Bool.or_eq_true, bq, decide_eq_true_eq, ih, List.mem_cons]; exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
def b (c : TraceCtx) (l : List TraceCtx) : Nat := if memCtx c l then 1 else 0
theorem b1 (c : TraceCtx) (l : List TraceCtx) : b c l ≤ 1 := by unfold b; split <;> omega
theorem pg (l : List TraceCtx) (h : NoDupCtx l) : l.length ≤ b .normal l + b .softirq l + b .irq l + b .nmi l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have i := ih h.2; have g : memCtx a t = false := Bool.eq_false_iff.2 fun k => h.1 ((me _ _).1 k)
    rw [List.length_cons]; cases a <;> (simp only [b, memCtx, bq] at i ⊢; simp [g] at i ⊢; omega)
theorem l4 (l : List TraceCtx) (h : NoDupCtx l) : l.length ≤ 4 := by
  have := pg l h; have := b1 .normal l; have := b1 .softirq l; have := b1 .irq l; have := b1 .nmi l; omega
theorem rm (c : TraceCtx) (l : List TraceCtx) (h : NoDupCtx l) : NoDupCtx (removeCtx c l) ∧ ∀ x ∈ removeCtx c l, x ∈ l := by
  induction l with
  | nil => exact ⟨trivial, fun x m => m⟩
  | cons a t ih =>
    obtain ⟨i1, i2⟩ := ih h.2; simp only [removeCtx]; split
    · exact ⟨h.2, fun x m => List.mem_cons_of_mem _ m⟩
    · refine ⟨⟨fun m => h.1 (i2 _ m), i1⟩, fun x m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (i2 x m)
theorem ini (f : PredExpr) : ValidKprobeTrace (initKprobeTrace f) := ⟨trivial, Nat.zero_le _, rfl, rfl⟩
theorem step_ok (s : KprobeTraceState) (o : KprobeTraceOp) (h : ValidKprobeTrace s) : ValidKprobeTrace (stepKprobeTrace s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  cases o with
  | exitCtx c => exact ⟨(rm c _ h1).1, l4 _ (rm c _ h1).1, h3, h4⟩
  | fireKprobe c v i =>
    simp only [stepKprobeTrace]; split
    · exact ⟨h1, h2, by (try dsimp only); omega, h4⟩
    · rename_i z; have n : NoDupCtx (c :: s.ctxActive) := ⟨fun m => z ((me _ _).2 m), h1⟩
      generalize evalShortCircuit s.filter v = r; obtain ⟨m, k⟩ := r
      cases m
      · exact ⟨n, l4 _ n, by simp; omega, by simp; exact h4⟩
      · exact ⟨n, l4 _ n, by simp; omega, by simp; exact h4⟩
--nohint bq
--nohint en
--nohint ea
--nohint eo
--nohint ev
--nohint me
--nohint b
--nohint b1
--nohint pg
--nohint l4
--nohint rm
--nohint ini



theorem run_ok (ops : List KprobeTraceOp) : ∀ s, ValidKprobeTrace s → ValidKprobeTrace (runKprobeTrace s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (flt : PredExpr) : ValidKprobeTrace (initKprobeTrace flt) := by
  first | (simp [ValidKprobeTrace, initKprobeTrace, NoDupCtx, Env, lookupField, leafCount, evalDenot, evalShortCircuit, memCtx, removeCtx, sampleFilter, removeCtx_len_le, removeCtx_sub, NoDupCtx_removeCtx_p, memCtx_iff, memCtx_gx, removeCtx_gm, removeCtx_gk, memCtx_app_or]; done) | grind [ValidKprobeTrace, initKprobeTrace, NoDupCtx, Env, lookupField, leafCount, evalDenot, evalShortCircuit, memCtx, removeCtx, sampleFilter, removeCtx_len_le, removeCtx_sub, NoDupCtx_removeCtx_p, memCtx_iff, memCtx_gx, removeCtx_gm, removeCtx_gk, memCtx_app_or] | (simp [ValidKprobeTrace, initKprobeTrace, NoDupCtx, Env, lookupField, leafCount, evalDenot, evalShortCircuit, memCtx, removeCtx, sampleFilter, removeCtx_len_le, removeCtx_sub, NoDupCtx_removeCtx_p, memCtx_iff, memCtx_gx, removeCtx_gm, removeCtx_gk, memCtx_app_or]; omega)
theorem reach_ok (flt : PredExpr) (ops : List KprobeTraceOp) : ValidKprobeTrace (runKprobeTrace (initKprobeTrace flt) ops) := run_ok ops _ (init_ok flt)
grind_pattern reach_ok => runKprobeTrace (initKprobeTrace flt) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact (ev _ _).1
  · exact (ev _ _).2
  · rename_i h; rw [ea, (ev _ _).1, h]; rfl
  · rename_i h; rw [eo, (ev _ _).1, h]; rfl
  · exact run_ok _ _ (ini _)
  · (simp_all [NoDupCtx, Env, lookupField, leafCount, evalDenot, evalShortCircuit, memCtx, removeCtx, initKprobeTrace, stepKprobeTrace, runKprobeTrace, ValidKprobeTrace, sampleFilter, kprobeWitness, removeCtx_len_le, removeCtx_sub, NoDupCtx_removeCtx_p, memCtx_iff, memCtx_gx, removeCtx_gm, removeCtx_gk, memCtx_app_or]; done)
  · (simp_all [NoDupCtx, Env, lookupField, leafCount, evalDenot, evalShortCircuit, memCtx, removeCtx, initKprobeTrace, stepKprobeTrace, runKprobeTrace, ValidKprobeTrace, sampleFilter, kprobeWitness, removeCtx_len_le, removeCtx_sub, NoDupCtx_removeCtx_p, memCtx_iff, memCtx_gx, removeCtx_gm, removeCtx_gk, memCtx_app_or]; done)
  · (simp_all [NoDupCtx, Env, lookupField, leafCount, evalDenot, evalShortCircuit, memCtx, removeCtx, initKprobeTrace, stepKprobeTrace, runKprobeTrace, ValidKprobeTrace, sampleFilter, kprobeWitness, removeCtx_len_le, removeCtx_sub, NoDupCtx_removeCtx_p, memCtx_iff, memCtx_gx, removeCtx_gm, removeCtx_gk, memCtx_app_or]; done)
  · (simp_all [NoDupCtx, Env, lookupField, leafCount, evalDenot, evalShortCircuit, memCtx, removeCtx, initKprobeTrace, stepKprobeTrace, runKprobeTrace, ValidKprobeTrace, sampleFilter, kprobeWitness, removeCtx_len_le, removeCtx_sub, NoDupCtx_removeCtx_p, memCtx_iff, memCtx_gx, removeCtx_gm, removeCtx_gk, memCtx_app_or]; done)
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
