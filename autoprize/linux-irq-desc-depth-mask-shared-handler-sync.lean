/-
  AutoPrize (autoprize.org), problem linux-irq-desc-depth-mask-shared-handler-sync
  Accepted 2026-12-31, proof id 59992, first solver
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
theorem bumpHandled_len_le  (l : List IrqAction) : (bumpHandled  l).length ≤ l.length := by
  induction l <;> first | grind [bumpHandled] | grind (splits := 20) [bumpHandled, Option.isSome]
theorem bumpHandled_len_eq  (l : List IrqAction) : (bumpHandled  l).length = l.length := by
  induction l <;> first | grind [bumpHandled] | grind (splits := 20) [bumpHandled, Option.isSome]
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
theorem removeAction_pm (k : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ (removeAction k l).1) : x ∈ l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem removeAction_pl (k : Nat) (l : List IrqAction) (h : (removeAction k l).2 = true) : (removeAction k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem removeAction_pf (k : Nat) (l : List IrqAction) (h : (removeAction k l).2 = false) : (removeAction k l).1 = l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_devId_ap_id (a : IrqAction) (l : List IrqAction) (h : NoDupNat (l.map (·.devId))) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : NoDupNat ((l ++ [a]).map (·.devId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem bumpHandled_devId_s_hh  (l : List IrqAction) : ((bumpHandled l).map (·.devId)).Sublist (l.map (·.devId)) := by
  induction l with
  | nil => simp [bumpHandled]
  | cons a0 t ih =>
    simp only [bumpHandled, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_devId_bumpHandled_id  (l : List IrqAction) (h : NoDupNat (l.map (·.devId))) : NoDupNat ((bumpHandled l).map (·.devId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (bumpHandled_devId_s_hh  l)
--w152
theorem nd (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp [NoDupNat, ih]
theorem ra (k : Nat) (l : List IrqAction) : (removeAction k l).1.Sublist l ∧ (((removeAction k l).2 = true ∧ (removeAction k l).1.length + 1 = l.length) ∨ ((removeAction k l).2 = false ∧ (removeAction k l).1 = l)) ∧ ∀ x ∈ l, x.devId ≠ k → x ∈ (removeAction k l).1 := by
  induction l with
  | nil => simp [removeAction]
  | cons a t ih => simp only [removeAction]; split
                   · rename_i c; simp at c; refine ⟨List.sublist_cons_self _ _, Or.inl ⟨rfl, rfl⟩, fun x hx hn => ?_⟩
                     rcases List.mem_cons.1 hx with g | g
                     · rw [g] at hn; exact absurd c hn
                     · exact g
                   · obtain ⟨p, q, r⟩ := ih; refine ⟨p.cons_cons _, ?_, fun x hx hn => ?_⟩
                     · rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
                       · exact Or.inl ⟨q1, by simp only [List.length_cons]; omega⟩
                       · exact Or.inr ⟨q1, by simp only [q2]⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact List.mem_cons_self
                       · exact List.mem_cons_of_mem _ (r x g hn)
theorem bh (l : List IrqAction) : (bumpHandled l).map (fun a => a.devId) = l.map (fun a => a.devId) ∧ (bumpHandled l).length = l.length ∧ (∀ x ∈ bumpHandled l, ∃ y ∈ l, x.isShared = y.isShared) ∧ (bumpHandled l = [] ↔ l = []) := by
  induction l with
  | nil => simp [bumpHandled]
  | cons a t ih => obtain ⟨i1, i2, i3, _⟩ := ih; simp only [bumpHandled]; refine ⟨by simp [i1], by simp [i2], fun x hx => ?_, by simp⟩
                   rcases List.mem_cons.1 hx with g | g
                   · exact ⟨a, by simp, by rw [g]⟩
                   · obtain ⟨y, y1, y2⟩ := i3 x g; exact ⟨y, by simp [y1], y2⟩
theorem step_ok (s : IrqState) (op : IrqOp) (h : ValidIrq s) : ValidIrq (stepIrq s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := bh s.actions
  have B : ∀ x ∈ bumpHandled s.actions, x.isShared = s.shared := fun x hx => by obtain ⟨y, y1, y2⟩ := b3 x hx; rw [y2]; exact h4 y y1
  cases op with
  | requestIrq k r =>
    simp only [stepIrq]; split
    · exact h0
    · rename_i c; simp only [List.contains_iff_mem] at c; split
      · rename_i e; rw [List.isEmpty_iff] at e; rw [e] at h7
        exact ⟨by simp [NoDupNat], by simp, by simp, by simp, by simp, fun p => ⟨(h6 p).1, by simp⟩, by simp at h7 ⊢; omega, h8⟩
      · rename_i e; rw [List.isEmpty_iff] at e; split
        · rename_i d; simp only [Bool.and_eq_true] at d
          refine ⟨?_, by simp [h2, e], by simp, ?_, fun _ => d.1, fun p => ⟨(h6 p).1, by simp⟩, by simp only [List.length_append, List.length_singleton]; omega, h8⟩
          · rw [nd] at h1 ⊢; simp only [List.map_append, List.map_cons, List.map_nil]; rw [List.nodup_append]; exact ⟨h1, by simp, fun a ha b hb e => by simp at hb; subst hb; subst e; exact c ha⟩
          · intro x hx; rcases List.mem_append.1 hx with q | q
            · exact h4 x q
            · simp at q; rw [q]; exact d.1.symm
        · exact h0
  | freeIrq k =>
    obtain ⟨r1, r2, _⟩ := ra k s.actions
    simp only [stepIrq]; split
    · exact h0
    · rename_i c; rcases r2 with ⟨_, l⟩ | ⟨l, _⟩
      · split
        · rename_i e; rw [List.isEmpty_iff] at e; rw [e] at l; simp at l
          exact ⟨trivial, by simp, by simp, by simp, by simp, by simp, by simp; omega, h8⟩
        · rename_i e; rw [List.isEmpty_iff] at e
          have ne : s.actions ≠ [] := fun z => by rw [z] at l; simp at l
          exact ⟨(nd _).2 (((nd _).1 h1).sublist (r1.map _)), by simp [h2, e, ne], fun z => absurd z e, fun x hx => h4 x (r1.subset hx), fun z => h5 (by simp only at z; omega), fun p => ⟨(h6 p).1, e⟩, by simp only; omega, h8⟩
      · rw [l] at c; simp at c
  | disableIrq => exact ⟨h1, by simp [stepIrq], h3, h4, h5, fun p => ⟨Nat.succ_pos _, (h6 p).2⟩, h7, by simp only [stepIrq]; omega⟩
  | enableIrq =>
    simp only [stepIrq]; split
    · exact h0
    · rename_i c; simp only [beq_iff_eq] at c; split
      · rename_i d; simp only [beq_iff_eq] at d; split
        · rename_i e; rw [List.isEmpty_iff] at e; exact ⟨h1, by simp [e], h3, h4, h5, by simp, h7, by simp only; omega⟩
        · rename_i e; rw [List.isEmpty_iff] at e; split
          · exact ⟨by simp only [b1]; exact h1, by simp [b4, e], fun z => absurd (b4.1 z) e, B, fun z => h5 (by simp only [b2] at z; exact z), by simp, by simp only [b2]; exact h7, by simp only; omega⟩
          · rename_i p; exact ⟨h1, by simp [e], h3, h4, h5, fun q => absurd q p, h7, by simp only; omega⟩
      · rename_i d; simp only [beq_iff_eq] at d; exact ⟨h1, by simp; omega, h3, h4, h5, fun p => ⟨by simp only; omega, (h6 p).2⟩, h7, by simp only; omega⟩
  | hwRaise =>
    simp only [stepIrq]; split
    · exact h0
    · rename_i e; rw [List.isEmpty_iff] at e; split
      · rename_i d; simp only [decide_eq_true_eq] at d; exact ⟨h1, h2, h3, h4, h5, fun _ => ⟨d, e⟩, h7, h8⟩
      · exact ⟨by simp only [b1]; exact h1, by simp only [b4]; exact h2, fun z => absurd (b4.1 z) e, B, fun z => h5 (by simp only [b2] at z; exact z), fun p => ⟨(h6 p).1, fun z => e (b4.1 z)⟩, by simp only [b2]; exact h7, h8⟩
--nohint nd
--nohint ra
--nohint bh
--nohint step_ok


theorem run_ok (ops : List IrqOp) : ∀ s, ValidIrq s → ValidIrq (runIrq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIrq (initIrq ) := by
  first | (simp [ValidIrq, initIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]; done) | grind [ValidIrq, initIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id] | (simp [ValidIrq, initIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]; omega)
theorem reach_ok  (ops : List IrqOp) : ValidIrq (runIrq (initIrq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIrq (initIrq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrq, initIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]; done) | grind [ValidIrq, initIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id] | (simp [ValidIrq, initIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]; omega))
  · grind [ValidIrq, stepIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]
  · grind [ValidIrq, stepIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]
  · grind [ValidIrq, stepIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]
  · grind [ValidIrq, stepIrq, NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]
  · (simp_all [NoDupNat, removeAction, bumpHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]; done)
  · (simp_all [NoDupNat, removeAction, bumpHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]; done)
  · (simp_all [NoDupNat, removeAction, bumpHandled, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, removeAction, bumpHandled, NoDupNat_append, bumpHandled_len_le, bumpHandled_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeAction_pm, removeAction_pl, removeAction_pf, NoDupNat_devId_ap_id, NoDupNat_devId_bumpHandled_id]))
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
  · decide +kernel
