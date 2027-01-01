/-
  AutoPrize (autoprize.org), problem linux-workqueue-pwq-max-active-flush
  Accepted 2026-12-31, proof id 59804, first solver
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
--w120
theorem ndi (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => rw [List.nodup_cons, ← ih]; exact Iff.rfl
theorem nds (l m : List Nat) (p : l.Sublist m) (h : NoDupNat m) : NoDupNat l := by rw [ndi] at *; exact h.sublist p
theorem nda (l : List Nat) (x : Nat) (h : NoDupNat l) (hx : x ∉ l) : NoDupNat (l ++ [x]) := by
  rw [ndi] at *; rw [List.nodup_append]; exact ⟨h, by simp, fun a ha b hb e => hx (by simp at hb; rw [← hb, ← e]; exact ha)⟩

theorem rw1 (k : Nat) (l r : List WorkItem) (x : WorkItem) (h : removeWork k l = some (x, r)) : l.length = r.length + 1 ∧ r.Sublist l := by
  induction l generalizing r x with
  | nil => simp [removeWork] at h
  | cons a t ih => simp only [removeWork] at h; split at h
                   · cases h; exact ⟨rfl, List.sublist_cons_self _ _⟩
                   · split at h
                     · cases h
                     · rename_i u v e; cases h; have q := ih _ _ e; exact ⟨by simp [q.1], q.2.cons_cons a⟩
theorem pd (c : Nat) (a d : List WorkItem) (h : a.length ≤ c) : (promoteDelayed c a d).1 ++ (promoteDelayed c a d).2.1 = a ++ d ∧ (promoteDelayed c a d).1.length ≤ c ∧ ((promoteDelayed c a d).2.1 ≠ [] → (promoteDelayed c a d).1.length = c) := by
  unfold promoteDelayed; split
  · refine ⟨by simp only [List.append_assoc, List.take_append_drop], by simp only [List.length_append, List.length_take]; omega, fun q => ?_⟩
    have : 0 < (d.drop (min (c - a.length) d.length)).length := List.length_pos_iff.2 q
    simp only [List.length_append, List.length_take, List.length_drop] at *; omega
  · exact ⟨rfl, h, fun _ => by dsimp only; omega⟩
theorem hw (k : Nat) (l m : List WorkItem) (h : ¬ (hasWork k l || hasWork k m) = true) : k ∉ (l ++ m).map (fun w => w.wid) := by
  intro q; obtain ⟨x, h1, h2⟩ := List.mem_map.1 q; apply h; unfold hasWork; rw [← List.any_append]; exact List.any_eq_true.2 ⟨x, h1, by simp [h2]⟩
theorem v0 (s : PwqState) (c a : Nat) (l : List WorkItem) (n p : Nat) (h : ValidPwq s) (h0 : 0 < c) (h1 : l.Sublist s.active) (h2 : l.length ≤ c) (h3 : l.length + n = s.active.length + s.completedTotal) : ValidPwq { s with maxActive := c, active := (promoteDelayed c l s.delayed).1, delayed := (promoteDelayed c l s.delayed).2.1, completedTotal := n, promotedTotal := p } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; obtain ⟨q1, q2, q3⟩ := pd c l s.delayed h2
  have sb : (l ++ s.delayed).Sublist (s.active ++ s.delayed) := h1.append (List.Sublist.refl _)
  refine ⟨h0, by dsimp only; rw [q1]; exact nds _ _ (sb.map _) b2, q2, q3, b5, by dsimp only; rw [q1]; exact fun w hw => b6 w (sb.subset hw), ?_⟩
  have := congrArg List.length q1; simp only [List.length_append] at *; omega
theorem v1 (s : PwqState) (k : Nat) (x : WorkItem) (r : List WorkItem) (h : ValidPwq s) (h1 : removeWork k s.active = some (x, r)) : ValidPwq { s with active := (promoteDelayed s.maxActive r s.delayed).1, delayed := (promoteDelayed s.maxActive r s.delayed).2.1, completedTotal := s.completedTotal + 1, promotedTotal := s.promotedTotal + (promoteDelayed s.maxActive r s.delayed).2.2 } := by
  have q := rw1 _ _ _ _ h1; exact v0 s s.maxActive 0 r _ _ h h.1 q.2 (by have := h.2.2.1; omega) (by omega)
theorem v2 (s : PwqState) (c : Nat) (h : ValidPwq s) (h1 : ¬ (c == 0 || decide (c < s.active.length)) = true) : ValidPwq { s with maxActive := c, active := (promoteDelayed c s.active s.delayed).1, delayed := (promoteDelayed c s.active s.delayed).2.1, promotedTotal := s.promotedTotal + (promoteDelayed c s.active s.delayed).2.2 } := by
  simp at h1; exact v0 s c 0 s.active _ _ h (by omega) (List.Sublist.refl _) h1.2 rfl
theorem v3 (s : PwqState) (k : Nat) (h : ValidPwq s) (h1 : ¬ (hasWork k s.active || hasWork k s.delayed) = true) (h2 : s.active.length < s.maxActive) : ValidPwq { s with active := s.active ++ [{ wid := k, color := s.workColor }], queuedTotal := s.queuedTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have e : s.delayed = [] := Classical.byContradiction fun q => by have := b4 q; omega
  have z := hw _ _ _ h1; rw [e] at b2 z b6; simp only [List.append_nil] at b2 z b6
  refine ⟨b1, ?_, by simp only [List.length_append, List.length_singleton]; omega, fun q => absurd e q, b5, ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
  · dsimp only; rw [e, List.append_nil, List.map_append]; exact nda _ _ b2 z
  · dsimp only; rw [e, List.append_nil]; intro w hw; rcases List.mem_append.1 hw with g | g
    · exact b6 w g
    · simp at g; rw [g]; exact ⟨b5, Nat.le_refl _⟩
theorem v4 (s : PwqState) (k : Nat) (h : ValidPwq s) (h1 : ¬ (hasWork k s.active || hasWork k s.delayed) = true) (h2 : ¬ s.active.length < s.maxActive) : ValidPwq { s with delayed := s.delayed ++ [{ wid := k, color := s.workColor }], queuedTotal := s.queuedTotal + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h
  refine ⟨b1, ?_, b3, fun _ => by dsimp only; omega, b5, ?_, by simp only [List.length_append, List.length_singleton]; omega⟩
  · dsimp only; rw [← List.append_assoc, List.map_append]; exact nda _ _ b2 (hw _ _ _ h1)
  · dsimp only; rw [← List.append_assoc]; intro w hw; rcases List.mem_append.1 hw with g | g
    · exact b6 w g
    · simp at g; rw [g]; exact ⟨b5, Nat.le_refl _⟩
--stepalt have q := v1 s _ _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v2 s _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v3 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2
--stepalt have q := v4 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2

--nohint ndi
--nohint nds
--nohint nda
--nohint rw1
--nohint pd
--nohint hw
--nohint v0
--nohint v1
--nohint v2
--nohint v3
--nohint v4
theorem gp (c : Nat) (a r : List WorkItem) (d : WorkItem) (h : a.length + 1 = c) : promoteDelayed c a (d :: r) = (a ++ [d], r, 1) := by
  unfold promoteDelayed; rw [if_pos (by omega)]; have e : min (c - a.length) (d :: r).length = 1 := by simp only [List.length_cons]; omega
  simp only [e]; rfl
theorem gq (s : PwqState) (k : Nat) (w d : WorkItem) (a r : List WorkItem) (h : ValidPwq s) (e : removeWork k s.active = some (w, a)) (e2 : s.delayed = d :: r) : promoteDelayed s.maxActive a s.delayed = (a ++ [d], r, 1) := by
  rw [e2]; have q := (rw1 _ _ _ _ e).1; have := h.2.2.2.1 (by rw [e2]; simp); exact gp _ _ _ _ (by omega)
--nohint gp
--nohint gq
--genstep
theorem step_ok (s : PwqState) (op : PwqOp) (h : ValidPwq s) : ValidPwq (stepPwq s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption)) | (exact v2 s _ hv0 (by assumption)) | (exact v3 s _ hv0 (by assumption) (by assumption)) | (exact v4 s _ hv0 (by assumption) (by assumption)) | (simp only [ValidPwq] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed] | simp_all [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed] | skip)
--endgenstep


theorem run_ok (ops : List PwqOp) : ∀ s, ValidPwq s → ValidPwq (runPwq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPwq (initPwq ) := by
  first | (simp [ValidPwq, initPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidPwq, initPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidPwq, initPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok  (ops : List PwqOp) : ValidPwq (runPwq (initPwq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPwq (initPwq ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPwq, initPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidPwq, initPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidPwq, initPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · (simp_all [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, initPwq, stepPwq, runPwq, ValidPwq, pwqWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · rename_i s k w a d r h e e2
    simp only [stepPwq, e, gq s k w d a r h e e2]
  · rename_i s k w a d r h e e2
    simp only [stepPwq, e, gq s k w d a r h e e2]
  · rename_i s k w a d r h e e2
    simp only [stepPwq, e, gq s k w d a r h e e2]
  · grind [ValidPwq, stepPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidPwq, stepPwq, NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPwq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasWork, hasColor, removeWork, promoteDelayed, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
