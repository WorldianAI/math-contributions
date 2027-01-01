/-
  AutoPrize (autoprize.org), problem linux-mm-cma-contig-aligned-range-disjoint-release-safety
  Accepted 2026-12-31, proof id 60043, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumExtentPages_append (l m : List CmaExtent) : sumExtentPages (l ++ m) = sumExtentPages l + sumExtentPages m := by
  induction l <;> first | grind [sumExtentPages] | grind (splits := 20) [sumExtentPages, Option.isSome]
theorem removeExtent_len_le (base pages : Nat) (l : List CmaExtent) : (removeExtent base pages l).length ≤ l.length := by
  induction l <;> first | grind [removeExtent] | grind (splits := 20) [removeExtent, Option.isSome]
theorem removeExtent_sub (base pages : Nat) (l : List CmaExtent) (x : CmaExtent) (h : x ∈ removeExtent base pages l) : x ∈ l := by
  induction l <;> first | grind [removeExtent] | grind (splits := 20) [removeExtent, Option.isSome]
theorem sumExtentPages_removeExtent_le (base pages : Nat) (l : List CmaExtent) : sumExtentPages (removeExtent base pages l) ≤ sumExtentPages l := by
  induction l <;> first | grind [removeExtent, sumExtentPages] | grind (splits := 20) [removeExtent, sumExtentPages, Option.isSome]
theorem PairwiseDisjointCma_removeExtent_p (base pages : Nat) (l : List CmaExtent) (h : PairwiseDisjointCma l) : PairwiseDisjointCma (removeExtent base pages l) := by
  induction l <;> first | grind [removeExtent, PairwiseDisjointCma, removeExtent_sub] | grind (splits := 20) [removeExtent, PairwiseDisjointCma, removeExtent_sub, Option.isSome]
theorem disjointFromAll_ga (e : CmaExtent) (l : List CmaExtent) : disjointFromAll e l = true ↔ ∀ x ∈ l, (extentsDisjointBool e x) := by
  induction l <;> first | grind [disjointFromAll] | grind (splits := 20) [disjointFromAll, Option.isSome]
theorem findExtent_gs (base pages : Nat) (l : List CmaExtent) (x : CmaExtent) (h : findExtent base pages l = some x) : x ∈ l ∧ (x.base == base && x.pages == pages) := by
  induction l <;> first | grind [findExtent] | grind (splits := 20) [findExtent, Option.isSome]
theorem findExtent_gn (base pages : Nat) (l : List CmaExtent) (h : findExtent base pages l = none) : ∀ x ∈ l, ¬(x.base == base && x.pages == pages) := by
  induction l <;> first | grind [findExtent] | grind (splits := 20) [findExtent, Option.isSome]
theorem removeExtent_gm (base pages : Nat) (l : List CmaExtent) (x : CmaExtent) (h : x ∈ removeExtent base pages l) : x ∈ l := by
  induction l <;> first | grind [removeExtent] | grind (splits := 20) [removeExtent, Option.isSome]
theorem removeExtent_gk (base pages : Nat) (l : List CmaExtent) (x : CmaExtent) (h : x ∈ l) (hc : ¬(x.base == base && x.pages == pages)) : x ∈ removeExtent base pages l := by
  induction l <;> first | grind [removeExtent] | grind (splits := 20) [removeExtent, Option.isSome]
theorem removeExtent_findExtent_gl (base pages : Nat) (l : List CmaExtent) (h : (findExtent base pages l).isSome = true) : (removeExtent base pages l).length + 1 = l.length := by
  induction l <;> first | grind [removeExtent, findExtent, Option.isSome] | grind (splits := 20) [removeExtent, findExtent, Option.isSome, Option.isSome]
theorem disjointFromAll_app_and (e : CmaExtent) (l m : List CmaExtent) : disjointFromAll e (l ++ m) = (disjointFromAll e l && disjointFromAll e m) := by
  induction l <;> first | grind [disjointFromAll] | grind (splits := 20) [disjointFromAll, Option.isSome]
theorem sumExtentPages_app_add  (l m : List CmaExtent) : sumExtentPages  (l ++ m) = sumExtentPages  l + sumExtentPages  m := by
  induction l <;> first | grind [sumExtentPages] | grind (splits := 20) [sumExtentPages, Option.isSome]
--w152
def Tq (N : Nat) : List CmaExtent → Nat
  | [] => 0
  | x :: r => (min (x.base + x.pages) N - min x.base N) + Tq N r
--nohint Tq
theorem t0 (N : Nat) (l : List CmaExtent) (h : ∀ x ∈ l, ¬ (x.base ≤ N ∧ N < x.base + x.pages)) : Tq (N+1) l = Tq N l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [Tq]; rw [ih (fun x hx => h x (by simp [hx]))]; have := h a (by simp); omega
theorem t1 (N : Nat) (l : List CmaExtent) (h : PairwiseDisjointCma l) : Tq (N+1) l ≤ Tq N l + 1 := by
  induction l with
  | nil => simp [Tq]
  | cons a t ih => have q := ih h.2; simp only [Tq]; by_cases c : a.base ≤ N ∧ N < a.base + a.pages
                   · rw [t0 N t (fun x hx z => by have := h.1 x hx; simp only [ExtentsDisjoint] at this; omega)]; omega
                   · omega
theorem t2 (l : List CmaExtent) (h : PairwiseDisjointCma l) : ∀ N, Tq N l ≤ N := by
  intro N; induction N with
  | zero => have : Tq 0 l = 0 := by
              clear h; induction l with
              | nil => rfl
              | cons a t ih => simp only [Tq, ih]; omega
            omega
  | succ n ih => have := t1 n l h; omega
theorem t3 (N : Nat) (l : List CmaExtent) (h : ∀ x ∈ l, x.base + x.pages ≤ N) : Tq N l = sumExtentPages l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [Tq, sumExtentPages]; rw [ih (fun x hx => h x (by simp [hx]))]; have := h a (by simp); omega
theorem dj (e : CmaExtent) (l : List CmaExtent) (h : disjointFromAll e l = true) : ∀ x ∈ l, ExtentsDisjoint e x := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [disjointFromAll, Bool.and_eq_true, extentsDisjointBool, Bool.or_eq_true, decide_eq_true_eq] at h
                   intro x hx; rcases List.mem_cons.1 hx with g | g
                   · rw [g]; exact h.1
                   · exact ih h.2 x g
theorem rx (b p : Nat) (l : List CmaExtent) : (∀ x ∈ removeExtent b p l, x ∈ l) ∧ (PairwiseDisjointCma l → PairwiseDisjointCma (removeExtent b p l)) ∧ ∀ e, findExtent b p l = some e → sumExtentPages (removeExtent b p l) + e.pages = sumExtentPages l ∧ (removeExtent b p l).length + 1 = l.length := by
  induction l with
  | nil => simp [removeExtent, findExtent]
  | cons a t ih => obtain ⟨i1, i2, i3⟩ := ih; simp only [removeExtent, findExtent]; split
                   · exact ⟨fun x hx => by simp [hx], fun h => h.2, fun e he => by cases he; exact ⟨by simp only [sumExtentPages]; omega, rfl⟩⟩
                   · refine ⟨fun x hx => ?_, fun h => ⟨fun x hx => h.1 x (i1 x hx), i2 h.2⟩, fun e he => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · simp [i1 x g]
                     · have := i3 e he; exact ⟨by simp only [sumExtentPages]; omega, by simp only [List.length_cons]; omega⟩
theorem step_ok (s : CmaState) (op : CmaOp) (h : ValidCma s) : ValidCma (stepCma s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | cmaAlloc b p a =>
    simp only [stepCma]; split
    · exact h0
    · rename_i c; simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, Decidable.not_not] at c; split
      · exact h0
      · rename_i d; have d : disjointFromAll ⟨b, p, a⟩ s.allocs = true := by simpa using d
        have P : PairwiseDisjointCma (⟨b, p, a⟩ :: s.allocs) := ⟨dj _ _ d, h1⟩
        have E : ∀ e ∈ (⟨b, p, a⟩ : CmaExtent) :: s.allocs, 0 < e.pages ∧ 0 < e.align ∧ e.base % e.align = 0 ∧ e.base + e.pages ≤ s.totalPages := by
          intro e he; rcases List.mem_cons.1 he with g | g
          · rw [g]; exact ⟨by simp only; omega, by simp only; omega, c.1.2, by simp only; omega⟩
          · exact h2 e g
        have q := t2 _ P s.totalPages; rw [t3 _ _ (fun x hx => (E x hx).2.2.2)] at q; simp only [sumExtentPages] at q
        exact ⟨P, E, by simp only [sumExtentPages]; omega, by simp only; omega, by simp only [List.length_cons]; omega⟩
  | cmaRelease b p =>
    simp only [stepCma]; split
    · exact h0
    · rename_i e he; obtain ⟨r1, r2, r3⟩ := rx b p s.allocs; have := r3 e he
      exact ⟨r2 h1, fun x hx => h2 x (r1 x hx), by simp only; omega, by simp only; omega, by simp only; omega⟩
--nohint t0
--nohint t1
--nohint t2
--nohint t3
--nohint dj
--nohint rx
--nohint step_ok


theorem run_ok (ops : List CmaOp) : ∀ s, ValidCma s → ValidCma (runCma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCma (initCma ) := by
  first | (simp [ValidCma, initCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]; done) | grind [ValidCma, initCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add] | (simp [ValidCma, initCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]; omega)
theorem reach_ok  (ops : List CmaOp) : ValidCma (runCma (initCma ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCma (initCma ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCma, initCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]; done) | grind [ValidCma, initCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add] | (simp [ValidCma, initCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]; omega))
  · grind [ValidCma, stepCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]
  · grind [ValidCma, stepCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]
  · grind [ValidCma, stepCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]
  · grind [ValidCma, stepCma, extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]
  · (simp_all [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, initCma, stepCma, runCma, ExtentsDisjoint, PairwiseDisjointCma, ValidCma, cmaWitnessTrace, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]; done)
  · (simp_all [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, initCma, stepCma, runCma, ExtentsDisjoint, PairwiseDisjointCma, ValidCma, cmaWitnessTrace, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | rfl | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | rfl | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | rfl | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | rfl | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCma]) <;> (repeat' split) <;> first | rfl | grind [extentsDisjointBool, disjointFromAll, findExtent, removeExtent, sumExtentPages, ExtentsDisjoint, PairwiseDisjointCma, sumExtentPages_append, removeExtent_len_le, removeExtent_sub, sumExtentPages_removeExtent_le, PairwiseDisjointCma_removeExtent_p, disjointFromAll_ga, findExtent_gs, findExtent_gn, removeExtent_gm, removeExtent_gk, removeExtent_findExtent_gl, disjointFromAll_app_and, sumExtentPages_app_add]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
