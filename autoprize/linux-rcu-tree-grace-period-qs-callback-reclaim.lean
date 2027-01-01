/-
  AutoPrize (autoprize.org), problem linux-rcu-tree-grace-period-qs-callback-reclaim
  Accepted 2026-12-31, proof id 59836, first solver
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
theorem NoDupNat_id_ap_id (a : RcuCb) (l : List RcuCb) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w87
theorem nf (p : RcuCb → Bool) (l : List RcuCb) (h : NoDupNat (l.map (fun c => c.id))) : NoDupNat ((l.filter p).map (fun c => c.id)) := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    rw [List.filter_cons]; split
    · refine ⟨fun q => h.1 ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := List.mem_map.1 q; exact List.mem_map.2 ⟨y, (List.mem_filter.1 h1).1, h2⟩
    · exact ih h.2
theorem lf (n : Nat) (l : List RcuCb) : (l.filter (fun c => decide (c.targetGp ≤ n))).length + (l.filter (fun c => decide (n + 1 ≤ c.targetGp))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons, decide_eq_true_eq]; split <;> split <;> simp only [List.length_cons] <;> omega
theorem lg (n : Nat) (l : List RcuCb) : (l.filter (fun c => decide (c.targetGp ≤ n))).length + (l.filter (fun c => decide (n < c.targetGp))).length = l.length := lf n l
--nohint nf
--stepalt exact nf _ _ h.1
--stepalt have q := lf s.gpSeq s.cbs; have q2 := lg s.gpSeq s.cbs; have := h.2.2.2.2.2.1; omega

theorem step_ok (s : RcuState) (op : RcuOp) (h : ValidRcu s) : ValidRcu (stepRcu s op) := by
  simp only [ValidRcu] at h
  cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcu]); (repeat' apply And.intro) <;> first | omega | (exact nf _ _ h.1) | (have q := lf s.gpSeq s.cbs; have q2 := lg s.gpSeq s.cbs; have := h.2.2.2.2.2.1; omega) | grind [ValidRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id] | grind (splits := 20) [ValidRcu, Option.isSome, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]) | ((skip) <;> grind [ValidRcu, Option.isSome, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]) | (simp_all [Option.isSome]; grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]) | grind (splits := 25) (ematch := 10) [ValidRcu, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]))
theorem run_ok (ops : List RcuOp) : ∀ s, ValidRcu s → ValidRcu (runRcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRcu (initRcu ) := by
  first | (simp [ValidRcu, initRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; done) | grind [ValidRcu, initRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id] | (simp [ValidRcu, initRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; omega)
theorem reach_ok  (ops : List RcuOp) : ValidRcu (runRcu (initRcu ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRcu (initRcu ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcu, initRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; done) | grind [ValidRcu, initRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id] | (simp [ValidRcu, initRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; omega))
  · (simp_all [NoDupNat, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; done)
  · (simp_all [NoDupNat, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; done)
  · (simp_all [NoDupNat, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; done)
  · (simp_all [NoDupNat, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; done)
  · grind [ValidRcu, stepRcu, NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]
  · rfl
  · (simp_all [NoDupNat, initRcu, stepRcu, runRcu, ValidRcu, rcuWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id]))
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
