/-
  AutoPrize (autoprize.org), problem linux-workqueue-cmwq-color-flush-max-active
  Accepted 2026-12-31, proof id 59782, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasWorkId_ex_id (k : Nat) (l : List WorkItem) : hasWorkId k l = true ↔ ∃ e ∈ l, e.id = k := by
  induction l <;> first | grind [hasWorkId] | grind (splits := 20) [hasWorkId, Option.isSome]
theorem hasColor_ex_color (k : Nat) (l : List WorkItem) : hasColor k l = true ↔ ∃ e ∈ l, e.color = k := by
  induction l <;> first | grind [hasColor] | grind (splits := 20) [hasColor, Option.isSome]
theorem hasWorkId_gx (wid : Nat) (l : List WorkItem) : hasWorkId wid l = true ↔ ∃ x ∈ l, ((x.id == wid)) := by
  induction l <;> first | grind [hasWorkId] | grind (splits := 20) [hasWorkId, Option.isSome]
theorem hasColor_gx (c : Nat) (l : List WorkItem) : hasColor c l = true ↔ ∃ x ∈ l, ((x.color == c)) := by
  induction l <;> first | grind [hasColor] | grind (splits := 20) [hasColor, Option.isSome]
theorem hasWorkId_app_or (wid : Nat) (l m : List WorkItem) : hasWorkId wid (l ++ m) = (hasWorkId wid l || hasWorkId wid m) := by
  induction l <;> first | grind [hasWorkId] | grind (splits := 20) [hasWorkId, Option.isSome]
theorem hasColor_app_or (c : Nat) (l m : List WorkItem) : hasColor c (l ++ m) = (hasColor c l || hasColor c m) := by
  induction l <;> first | grind [hasColor] | grind (splits := 20) [hasColor, Option.isSome]
theorem removeWork_pm (k : Nat) (l : List WorkItem) (x : WorkItem) (h : x ∈ (removeWork k l).1) : x ∈ l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem removeWork_pl (k : Nat) (l : List WorkItem) (h : (removeWork k l).2 = true) : (removeWork k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem removeWork_pf (k : Nat) (l : List WorkItem) (h : (removeWork k l).2 = false) : (removeWork k l).1 = l := by
  induction l <;> first | grind [removeWork] | grind (splits := 20) [removeWork, Option.isSome]
theorem hasWorkId_m_hh (k : Nat) (l : List WorkItem) : hasWorkId k l = false ↔ ∀ e ∈ l, e.id ≠ k := by
  induction l with
  | nil => simp [hasWorkId]
  | cons a0 t ih => simp only [hasWorkId]; first | grind | (split <;> grind)
theorem NoDupWorkIds_n_hh (l : List WorkItem) : (NoDupWorkIds l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [NoDupWorkIds]
  | cons a0 t ih => simp only [NoDupWorkIds, List.map_cons, List.nodup_cons, List.mem_map, ih, hasWorkId_m_hh]; first | done | grind
theorem NoDupWorkIds_ap_id (a : WorkItem) (l : List WorkItem) (h : NoDupWorkIds l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupWorkIds (l ++ [a]) := by
  rw [NoDupWorkIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w95
theorem ha (k : Nat) (l : List WorkItem) (x : WorkItem) : hasWorkId k (l ++ [x]) = (hasWorkId k l || (x.id == k)) := by
  induction l with
  | nil => simp [hasWorkId]
  | cons a t ih => simp [hasWorkId, ih, Bool.or_assoc]
theorem na (l : List WorkItem) (x : WorkItem) (h : NoDupWorkIds l) (hx : hasWorkId x.id l = false) : NoDupWorkIds (l ++ [x]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih => simp only [hasWorkId, Bool.or_eq_false_iff] at hx; refine ⟨?_, ih h.2 hx.2⟩; have e := ha a.id t x; rw [h.1] at e; refine e.trans ?_; have := hx.1; simp at this ⊢; omega
theorem nb (l : List WorkItem) (k c : Nat) (h : NoDupWorkIds l) (hx : hasWorkId k l = false) : NoDupWorkIds (l ++ [{ id := k, color := c }]) := na _ _ h hx
theorem rl (k : Nat) (l : List WorkItem) (h : (removeWork k l).2 = true) : l.length = (removeWork k l).1.length + 1 := by
  induction l with
  | nil => simp [removeWork] at h
  | cons a t ih => simp only [removeWork] at h ⊢; split at h
                   · rename_i c; simp only [c, if_true, List.length_cons]
                   · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ← ih h]
theorem rm (k : Nat) (l : List WorkItem) (x : WorkItem) (h : x ∈ (removeWork k l).1) : x ∈ l := by
  induction l with
  | nil => simp [removeWork] at h
  | cons a t ih => simp only [removeWork] at h; split at h
                   · simp [h]
                   · rcases List.mem_cons.1 h with q | q
                     · simp [q]
                     · simp [ih q]
theorem hc (k : Nat) (l : List WorkItem) (h : hasColor k l = false) : ∀ x ∈ l, x.color ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp [hasColor] at h; intro x hx; rcases List.mem_cons.1 hx with q | q
                   · rw [q]; exact h.1
                   · exact ih (by simp [hasColor, h.2]) x q
--nohint na
--nohint ha

theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro) <;> first | omega | grind [ValidWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc] | grind (splits := 20) [ValidWq, Option.isSome, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]) | ((skip) <;> grind [ValidWq, Option.isSome, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]) | (simp_all [Option.isSome]; grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]) | grind (splits := 25) (ematch := 10) [ValidWq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]))
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWq (initWq ) := by
  first | (simp [ValidWq, initWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done) | grind [ValidWq, initWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc] | (simp [ValidWq, initWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; omega)
theorem reach_ok  (ops : List WqOp) : ValidWq (runWq (initWq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWq (initWq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done) | grind [ValidWq, initWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc] | (simp [ValidWq, initWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; omega))
  · (simp_all [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done)
  · (simp_all [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done)
  · (simp_all [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done)
  · (simp_all [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done)
  · grind [ValidWq, stepWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]
  · grind [ValidWq, stepWq, maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]
  · (simp_all [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done)
  · (simp_all [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [maxActive, hasWorkId, NoDupWorkIds, hasColor, removeWork, hasWorkId_ex_id, hasColor_ex_color, hasWorkId_gx, hasColor_gx, hasWorkId_app_or, hasColor_app_or, removeWork_pm, removeWork_pl, removeWork_pf, NoDupWorkIds_ap_id, nb, rl, rm, hc]))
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
