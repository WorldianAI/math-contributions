/-
  AutoPrize (autoprize.org), problem linux-workqueue-cmwq-pending-flush
  Accepted 2026-12-31, proof id 59773, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem hasColorLe_gx (c : Nat) (l : List WorkItem) : hasColorLe c l = true ↔ ∃ x ∈ l, (x.color ≤ c) := by
  induction l <;> first | grind [hasColorLe] | grind (splits := 20) [hasColorLe, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem hasColorLe_app_or (c : Nat) (l m : List WorkItem) : hasColorLe c (l ++ m) = (hasColorLe c l || hasColorLe c m) := by
  induction l <;> first | grind [hasColorLe] | grind (splits := 20) [hasColorLe, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_wid_ap_id (a : WorkItem) (l : List WorkItem) (h : NoDupNat (l.map (·.wid))) (h2 : ∀ x ∈ l, x.wid ≠ a.wid) : NoDupNat ((l ++ [a]).map (·.wid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w104
theorem rk (k : Nat) (l r : List WorkItem) (m : WorkItem) (h : removeWork k l = some (m, r)) : l.length = r.length + 1 ∧ ∀ x ∈ r, x ∈ l := by
  induction l generalizing r m with
  | nil => simp [removeWork] at h
  | cons a t ih => simp only [removeWork] at h; split at h
                   · cases h; exact ⟨rfl, fun x hx => by simp [hx]⟩
                   · rw [Option.map_eq_some_iff] at h; obtain ⟨⟨x, y⟩, h1, h2⟩ := h; cases h2; have q := ih _ _ h1
                     exact ⟨by simp [q.1], fun x hx => by rcases List.mem_cons.1 hx with e | e
                                                          · simp [e]
                                                          · simp [q.2 x e]⟩

theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro) <;> first | omega | grind [ValidWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk] | grind (splits := 20) [ValidWq, Option.isSome, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]) | ((skip) <;> grind [ValidWq, Option.isSome, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]) | (simp_all [Option.isSome]; grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]) | grind (splits := 25) (ematch := 10) [ValidWq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]))
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxActive : Nat) : ValidWq (initWq maxActive) := by
  first | (simp [ValidWq, initWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done) | grind [ValidWq, initWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk] | (simp [ValidWq, initWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; omega)
theorem reach_ok (maxActive : Nat) (ops : List WqOp) : ValidWq (runWq (initWq maxActive) ops) := run_ok ops _ (init_ok maxActive)
grind_pattern reach_ok => runWq (initWq maxActive) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done) | grind [ValidWq, initWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk] | (simp [ValidWq, initWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; omega))
  · (simp_all [NoDupNat, memNat, removeWork, hasColorLe, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done)
  · (simp_all [NoDupNat, memNat, removeWork, hasColorLe, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done)
  · (simp_all [NoDupNat, memNat, removeWork, hasColorLe, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done)
  · (simp_all [NoDupNat, memNat, removeWork, hasColorLe, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done)
  · (simp_all [NoDupNat, memNat, removeWork, hasColorLe, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done)
  · (simp_all [NoDupNat, memNat, removeWork, hasColorLe, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done)
  · (simp_all [NoDupNat, memNat, removeWork, hasColorLe, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]; done)
  · grind [ValidWq, stepWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]
  · grind [ValidWq, stepWq, NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, removeWork, hasColorLe, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasColorLe_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, hasColorLe_app_or, NoDupNat_wid_ap_id, rk]))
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
