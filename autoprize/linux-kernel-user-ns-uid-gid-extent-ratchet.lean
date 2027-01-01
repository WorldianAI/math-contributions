/-
  AutoPrize (autoprize.org), problem linux-kernel-user-ns-uid-gid-extent-ratchet
  Accepted 2026-12-31, proof id 59649, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem disjointFromAll_ga (e : IdExtent) (l : List IdExtent) : disjointFromAll e l = true ↔ ∀ x ∈ l, (extentsDisjoint e x) := by
  induction l <;> first | grind [disjointFromAll] | grind (splits := 20) [disjointFromAll, Option.isSome]
theorem disjointFromAll_app_and (e : IdExtent) (l m : List IdExtent) : disjointFromAll e (l ++ m) = (disjointFromAll e l && disjointFromAll e m) := by
  induction l <;> first | grind [disjointFromAll] | grind (splits := 20) [disjointFromAll, Option.isSome]
theorem dfa (e : IdExtent) (l : List IdExtent) (h : disjointFromAll e l = true) : ∀ x ∈ l, extentsDisjoint e x = true := by
  induction l <;> grind [disjointFromAll]
theorem pdj (l : List IdExtent) (h : pairwiseDisjointB l = true) : PairwiseDisjointP l := by
  induction l <;> grind [pairwiseDisjointB, PairwiseDisjointP, dfa]
theorem vb (l : List IdExtent) (h : validExtentListB l = true) : 0 < l.length ∧ l.length ≤ maxExtents ∧ PairwiseDisjointP l := by
  simp only [validExtentListB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1.2, pdj _ h.2⟩
  cases l <;> simp at *
--nohint dfa
--nohint pdj
theorem up1 (l : List IdExtent) (x y : Nat) (h : PairwiseDisjointP l) : mapIdUp l x = some y ↔ ∃ e ∈ l, e.first ≤ x ∧ x < e.first + e.count ∧ y = e.lowerFirst + (x - e.first) := by
  induction l <;> grind [mapIdUp, inRange, PairwiseDisjointP, extentsDisjoint, rangesDisjoint, dfa]
theorem dn1 (l : List IdExtent) (x y : Nat) (h : PairwiseDisjointP l) : mapIdDown l y = some x ↔ ∃ e ∈ l, e.first ≤ x ∧ x < e.first + e.count ∧ y = e.lowerFirst + (x - e.first) := by
  induction l <;> grind [mapIdDown, inRange, PairwiseDisjointP, extentsDisjoint, rangesDisjoint, dfa]
theorem ud (m : IdMap) (h : ValidIdMap m) (x y : Nat) : mapIdUp m.extents x = some y ↔ mapIdDown m.extents y = some x := by
  have hp : PairwiseDisjointP m.extents := by
    cases hw : m.written with
    | false => rw [h.1 hw]; trivial
    | true => exact (h.2 hw).2.2
  rw [up1 _ _ _ hp, dn1 _ _ _ hp]
--nohint up1
--nohint dn1
--nohint ud

theorem step_ok (s : UserNsState) (op : UserNsOp) (h : ValidUserNs s) : ValidUserNs (stepUserNs s op) := by
  simp only [ValidUserNs] at h
  cases op <;> (try simp only [stepUserNs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidUserNs]); (repeat' apply And.intro) <;> first | omega | grind [ValidUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb] | grind (splits := 20) [ValidUserNs, Option.isSome, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]) | ((skip) <;> grind [ValidUserNs, Option.isSome, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]) | (simp_all [Option.isSome]; grind [maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]) | grind (splits := 25) (ematch := 10) [ValidUserNs, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]))
theorem run_ok (ops : List UserNsOp) : ∀ s, ValidUserNs s → ValidUserNs (runUserNs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidUserNs (initUserNs ) := by
  first | (simp [ValidUserNs, initUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]; done) | grind [ValidUserNs, initUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb] | (simp [ValidUserNs, initUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]; omega)
theorem reach_ok  (ops : List UserNsOp) : ValidUserNs (runUserNs (initUserNs ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runUserNs (initUserNs ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidUserNs, initUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]; done) | grind [ValidUserNs, initUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb] | (simp [ValidUserNs, initUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]; omega))
  · exact ud _ (reach_ok _).1 _ _
  · exact ud _ (reach_ok _).2.1 _ _
  · rename_i ops x1 x2 y h1 h2
    have a := (ud _ (reach_ok ops).1 _ _).1 h1
    have b := (ud _ (reach_ok ops).1 _ _).1 h2
    rw [a] at b; exact Option.some.inj b
  · rename_i ops x1 x2 y h1 h2
    have a := (ud _ (reach_ok ops).1 _ _).2 h1
    have b := (ud _ (reach_ok ops).1 _ _).2 h2
    rw [a] at b; exact Option.some.inj b
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]
       | cons op t ih =>
         simp only [runUserNs] at *
         have h1 := ih (stepUserNs s op)
         cases op <;> simp only [stepUserNs] at * <;> (repeat' split at *) <;> first | omega | grind [ValidUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]
       | cons op t ih =>
         simp only [runUserNs] at *
         have h1 := ih (stepUserNs s op)
         cases op <;> simp only [stepUserNs] at * <;> (repeat' split at *) <;> first | omega | grind [ValidUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]
       | cons op t ih =>
         simp only [runUserNs] at *
         have h1 := ih (stepUserNs s op)
         cases op <;> simp only [stepUserNs] at * <;> (repeat' split at *) <;> first | omega | grind [ValidUserNs, maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUserNs]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUserNs]) <;> (repeat' split) <;> first | rfl | grind [maxExtents, inRange, rangesDisjoint, extentsDisjoint, disjointFromAll, pairwiseDisjointB, validExtentListB, mapIdUp, mapIdDown, PairwiseDisjointP, ValidIdMap, disjointFromAll_ga, disjointFromAll_app_and, vb]))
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
