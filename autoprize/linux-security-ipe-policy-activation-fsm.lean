/-
  AutoPrize (autoprize.org), problem linux-security-ipe-policy-activation-fsm
  Accepted 2026-12-31, proof id 59700, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPolicy_mem (k : Nat) (l : List IpePolicy) (e : IpePolicy) (h : findPolicy k l = some e) : e ∈ l ∧ e.polId = k := by
  induction l <;> first | grind [findPolicy] | grind (splits := 20) [findPolicy, Option.isSome]
theorem findPolicy_none (k : Nat) (l : List IpePolicy) (h : findPolicy k l = none) : ∀ e ∈ l, e.polId ≠ k := by
  induction l <;> first | grind [findPolicy] | grind (splits := 20) [findPolicy, Option.isSome]
theorem findPolicy_isNone (k : Nat) (l : List IpePolicy) (h : (findPolicy k l).isSome = false) : findPolicy k l = none := by
  induction l <;> first | grind [findPolicy, Option.isSome] | grind (splits := 20) [findPolicy, Option.isSome, Option.isSome]
theorem findPolicy_uniq (l : List IpePolicy) (e : IpePolicy) (hn : NoDupPolicyId l) (h : e ∈ l) : findPolicy e.polId l = some e := by
  induction l <;> first | grind [findPolicy, NoDupPolicyId] | grind (splits := 20) [findPolicy, NoDupPolicyId, Option.isSome]
theorem AllValidPolicy_findPolicy (k : Nat) (l : List IpePolicy) (e : IpePolicy) (hl : AllValidPolicy l) (h : findPolicy k l = some e) : (0 < e.polId ∧ 0 < e.ver) := by
  induction l <;> first | grind [findPolicy, AllValidPolicy] | grind (splits := 20) [findPolicy, AllValidPolicy, Option.isSome]
theorem removePolicy_len (k : Nat) (l : List IpePolicy) (e : IpePolicy) (h : findPolicy k l = some e) : (removePolicy k l).length + 1 = l.length := by
  induction l <;> first | grind [findPolicy, removePolicy] | grind (splits := 20) [findPolicy, removePolicy, Option.isSome]
theorem removePolicy_mem (k : Nat) (l : List IpePolicy) (x : IpePolicy) (h : x ∈ removePolicy k l) : x ∈ l := by
  induction l <;> first | grind [removePolicy] | grind (splits := 20) [removePolicy, Option.isSome]
theorem NoDupPolicyId_removePolicy (k : Nat) (l : List IpePolicy) (h : NoDupPolicyId l) : NoDupPolicyId (removePolicy k l) := by
  induction l <;> first | grind [removePolicy, NoDupPolicyId, removePolicy_mem] | grind (splits := 20) [removePolicy, NoDupPolicyId, removePolicy_mem, Option.isSome]
theorem removePolicy_ne (k : Nat) (l : List IpePolicy) (x : IpePolicy) (hn : NoDupPolicyId l) (h : x ∈ removePolicy k l) : x.polId ≠ k := by
  induction l <;> first | grind [removePolicy, NoDupPolicyId, removePolicy_mem] | grind (splits := 20) [removePolicy, NoDupPolicyId, removePolicy_mem, Option.isSome]
theorem AllValidPolicy_removePolicy (k : Nat) (l : List IpePolicy) (h : AllValidPolicy l) : AllValidPolicy (removePolicy k l) := by
  induction l <;> first | grind [removePolicy, AllValidPolicy] | grind (splits := 20) [removePolicy, AllValidPolicy, Option.isSome]
theorem AllValidPolicy_mem (l : List IpePolicy) (e : IpePolicy) (h : AllValidPolicy l) (hm : e ∈ l) : (0 < e.polId ∧ 0 < e.ver) := by
  induction l <;> first | grind [AllValidPolicy] | grind (splits := 20) [AllValidPolicy, Option.isSome]
theorem AllValidPolicy_append (l m : List IpePolicy) : AllValidPolicy (l ++ m) ↔ AllValidPolicy l ∧ AllValidPolicy m := by
  induction l <;> first | grind [AllValidPolicy] | grind (splits := 20) [AllValidPolicy, Option.isSome]
theorem NoDupPolicyId_append (l : List IpePolicy) (a : IpePolicy) (h : NoDupPolicyId l) (h2 : ∀ x ∈ l, x.polId ≠ a.polId) : NoDupPolicyId (l ++ [a]) := by
  induction l <;> first | grind [NoDupPolicyId] | grind (splits := 20) [NoDupPolicyId, Option.isSome]
theorem AllValidPolicy_cat (l m : List IpePolicy) : AllValidPolicy (l ++ m) ↔ AllValidPolicy l ∧ AllValidPolicy m := by
  induction l <;> first | grind [AllValidPolicy] | grind (splits := 20) [AllValidPolicy, Option.isSome]
theorem NoDupPolicyId_cat_polId (l m : List IpePolicy) : NoDupPolicyId (l ++ m) ↔ NoDupPolicyId l ∧ NoDupPolicyId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.polId ≠ y.polId := by
  induction l <;> first | grind [NoDupPolicyId] | grind (splits := 20) [NoDupPolicyId, Option.isSome]
theorem findPolicy_gs (id : Nat) (l : List IpePolicy) (x : IpePolicy) (h : findPolicy id l = some x) : x ∈ l ∧ (x.polId == id) := by
  induction l <;> first | grind [findPolicy] | grind (splits := 20) [findPolicy, Option.isSome]
theorem findPolicy_gn (id : Nat) (l : List IpePolicy) (h : findPolicy id l = none) : ∀ x ∈ l, ¬(x.polId == id) := by
  induction l <;> first | grind [findPolicy] | grind (splits := 20) [findPolicy, Option.isSome]
theorem removePolicy_gm (id : Nat) (l : List IpePolicy) (x : IpePolicy) (h : x ∈ removePolicy id l) : x ∈ l := by
  induction l <;> first | grind [removePolicy] | grind (splits := 20) [removePolicy, Option.isSome]
theorem removePolicy_gk (id : Nat) (l : List IpePolicy) (x : IpePolicy) (h : x ∈ l) (hc : ¬(x.polId == id)) : x ∈ removePolicy id l := by
  induction l <;> first | grind [removePolicy] | grind (splits := 20) [removePolicy, Option.isSome]
theorem removePolicy_findPolicy_gl (id : Nat) (l : List IpePolicy) (h : (findPolicy id l).isSome = true) : (removePolicy id l).length + 1 = l.length := by
  induction l <;> first | grind [removePolicy, findPolicy, Option.isSome] | grind (splits := 20) [removePolicy, findPolicy, Option.isSome, Option.isSome]
theorem AllValidPolicy_gp  (l : List IpePolicy) (x : IpePolicy) (h : AllValidPolicy l) (hm : x ∈ l) : ((0 < x.polId ∧ 0 < x.ver)) := by
  induction l <;> first | grind [AllValidPolicy] | grind (splits := 20) [AllValidPolicy, Option.isSome]
theorem av (l : List IpePolicy) (p : IpePolicy) (h : AllValidPolicy l) (hp : p ∈ l) : 0 < p.polId ∧ 0 < p.ver := by
  induction l <;> grind [AllValidPolicy]
theorem rmk (id : Nat) (l : List IpePolicy) (w : IpePolicy) (h : w ∈ l) (hne : w.polId ≠ id) : w ∈ removePolicy id l := by
  induction l <;> grind [removePolicy]
theorem fv (id : Nat) (l : List IpePolicy) (p : IpePolicy) (h : AllValidPolicy l) (hp : findPolicy id l = some p) : 1 ≤ p.ver := by
  induction l <;> grind [AllValidPolicy, findPolicy]
theorem fnn (id : Nat) (l : List IpePolicy) (h : (findPolicy id l).isNone = true) : ∀ x ∈ l, x.polId ≠ id := by
  induction l <;> grind [findPolicy]
theorem ndapp (l : List IpePolicy) (p : IpePolicy) (h : NoDupPolicyId l) (h2 : ∀ x ∈ l, x.polId ≠ p.polId) : NoDupPolicyId (l ++ [p]) := by
  induction l <;> grind [NoDupPolicyId]
theorem step_ok (s : IpeState) (op : IpeOp) (h : ValidIpe s) : ValidIpe (stepIpe s op) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | activatePolicy id =>
    simp only [stepIpe]; (repeat' split) <;> try exact ⟨h1, h2, h3, h4, h5⟩
    rename_i p hp _
    have := fv _ _ _ h2 hp
    have hm := findPolicy_mem _ _ _ hp
    refine ⟨h1, h2, ?_, ?_, h5⟩
    · intro i hi; simp at hi; subst hi; exact ⟨p, hm.1, hm.2, rfl⟩
    · simp; omega
  | deletePolicy id =>
    simp only [stepIpe]; split
    · rename_i hc; simp only [ValidIpe]; simp at hc
      (repeat' apply And.intro) <;> grind [rmk, findPolicy_mem, NoDupPolicyId_removePolicy, AllValidPolicy_removePolicy, removePolicy_len, Option.isSome_iff_exists]
    · exact ⟨h1, h2, h3, h4, h5⟩
  | _ => simp only [stepIpe]; (repeat' split) <;> simp only [ValidIpe] <;> (repeat' apply And.intro) <;> grind [AllValidPolicy, fnn, ndapp, AllValidPolicy_append, findPolicy_none]


theorem run_ok (ops : List IpeOp) : ∀ s, ValidIpe s → ValidIpe (runIpe s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIpe (initIpe ) := by
  first | (simp [ValidIpe, initIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]; done) | grind [ValidIpe, initIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp] | (simp [ValidIpe, initIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]; omega)
theorem reach_ok  (ops : List IpeOp) : ValidIpe (runIpe (initIpe ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIpe (initIpe ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIpe, initIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]; done) | grind [ValidIpe, initIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp] | (simp [ValidIpe, initIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runIpe]; done)
       | cons op t ih =>
         simp only [runIpe] at *
         apply ih <;> (cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidIpe, Option.isSome, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIpe]) <;> (repeat' split) <;> first | rfl | grind [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]))
  · (simp_all [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, initIpe, stepIpe, runIpe, ValidIpe, ipeWitnessTrace, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]; done)
  · (simp_all [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, initIpe, stepIpe, runIpe, ValidIpe, ipeWitnessTrace, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]; done)
  · (simp_all [findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, initIpe, stepIpe, runIpe, ValidIpe, ipeWitnessTrace, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]; done)
  · grind [ValidIpe, stepIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]
  · grind [ValidIpe, stepIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]
  · grind [ValidIpe, stepIpe, findPolicy, removePolicy, NoDupPolicyId, AllValidPolicy, findPolicy_mem, findPolicy_none, findPolicy_isNone, findPolicy_uniq, AllValidPolicy_findPolicy, removePolicy_len, removePolicy_mem, NoDupPolicyId_removePolicy, removePolicy_ne, AllValidPolicy_removePolicy, AllValidPolicy_mem, AllValidPolicy_append, NoDupPolicyId_append, AllValidPolicy_cat, NoDupPolicyId_cat_polId, findPolicy_gs, findPolicy_gn, removePolicy_gm, removePolicy_gk, removePolicy_findPolicy_gl, AllValidPolicy_gp, av, rmk, fv, fnn, ndapp]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
