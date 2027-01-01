/-
  AutoPrize (autoprize.org), problem linux-irq-desc-depth-disable-shared-action-mask
  Accepted 2026-12-31, proof id 59775, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeAction_mem (k : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ removeAction k l) : x ∈ l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem hasAction_ex_devId (k : Nat) (l : List IrqAction) : hasAction k l = true ↔ ∃ e ∈ l, e.devId = k := by
  induction l <;> first | grind [hasAction] | grind (splits := 20) [hasAction, Option.isSome]
theorem hasAction_gx (devId : Nat) (l : List IrqAction) : hasAction devId l = true ↔ ∃ x ∈ l, ((x.devId == devId)) := by
  induction l <;> first | grind [hasAction] | grind (splits := 20) [hasAction, Option.isSome]
theorem removeAction_gm (devId : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ removeAction devId l) : x ∈ l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem removeAction_gk (devId : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ l) (hc : ¬(x.devId == devId)) : x ∈ removeAction devId l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasAction_app_or (devId : Nat) (l m : List IrqAction) : hasAction devId (l ++ m) = (hasAction devId l || hasAction devId m) := by
  induction l <;> first | grind [hasAction] | grind (splits := 20) [hasAction, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_devId_ap_id (a : IrqAction) (l : List IrqAction) (h : NoDupNat (l.map (·.devId))) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : NoDupNat ((l ++ [a]).map (·.devId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeAction_devId_s_hh (devId : Nat) (l : List IrqAction) : ((removeAction devId l).map (·.devId)).Sublist (l.map (·.devId)) := by
  induction l with
  | nil => simp [removeAction]
  | cons a0 t ih =>
    simp only [removeAction, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_devId_removeAction_id (devId : Nat) (l : List IrqAction) (h : NoDupNat (l.map (·.devId))) : NoDupNat ((removeAction devId l).map (·.devId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeAction_devId_s_hh devId l)
--w104
theorem sbn (l m : List IrqAction) (hs : l.Sublist m) (h : NoDupNat (m.map (fun x => x.devId))) : NoDupNat (l.map (fun x => x.devId)) := by
  induction hs with
  | slnil => trivial
  | cons a _ ih => exact ih h.2
  | cons_cons a s ih => refine ⟨fun q => h.1 ?_, ih h.2⟩; obtain ⟨x, h1, h2⟩ := List.mem_map.1 q; exact List.mem_map.2 ⟨x, s.subset h1, h2⟩
--nohint sbn

theorem rs (k : Nat) (l : List IrqAction) : (removeAction k l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a t ih => simp only [removeAction]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons a
theorem rm (k : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ removeAction k l) : x ∈ l := (rs k l).subset h
theorem rn (k : Nat) (l : List IrqAction) (h : NoDupNat (l.map (fun a => a.devId))) : NoDupNat ((removeAction k l).map (fun a => a.devId)) := sbn _ _ (rs k l) h
theorem rl (k : Nat) (l : List IrqAction) (h : hasAction k l = true) : (removeAction k l).length + 1 = l.length := by
  induction l with
  | nil => simp [hasAction] at h
  | cons a t ih => simp only [hasAction, Bool.or_eq_true] at h; simp only [removeAction]; split
                   · rfl
                   · rename_i c; simp only [List.length_cons, ih (h.resolve_left c)]
theorem re (k : Nat) (l : List IrqAction) (h : hasAction k l = true) (h2 : removeAction k l = []) : l.length = 1 := by have := rl k l h; rw [h2] at this; simpa using this.symm
--nohint rs

theorem step_ok (s : IrqState) (op : IrqOp) (h : ValidIrq s) : ValidIrq (stepIrq s op) := by
  simp only [ValidIrq] at h
  cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIrq]); (repeat' apply And.intro) <;> first | omega | grind [ValidIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re] | grind (splits := 20) [ValidIrq, Option.isSome, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]) | ((skip) <;> grind [ValidIrq, Option.isSome, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]) | (simp_all [Option.isSome]; grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]) | grind (splits := 25) (ematch := 10) [ValidIrq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]))
theorem run_ok (ops : List IrqOp) : ∀ s, ValidIrq s → ValidIrq (runIrq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIrq (initIrq ) := by
  first | (simp [ValidIrq, initIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]; done) | grind [ValidIrq, initIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re] | (simp [ValidIrq, initIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]; omega)
theorem reach_ok  (ops : List IrqOp) : ValidIrq (runIrq (initIrq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIrq (initIrq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrq, initIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]; done) | grind [ValidIrq, initIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re] | (simp [ValidIrq, initIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]; omega))
  · grind [ValidIrq, stepIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]
  · grind [ValidIrq, stepIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]
  · (simp_all [NoDupNat, hasAction, removeAction, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]; done)
  · (simp_all [NoDupNat, hasAction, removeAction, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]; done)
  · (simp_all [NoDupNat, hasAction, removeAction, initIrq, stepIrq, runIrq, ValidIrq, irqWitnessTrace, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]; done)
  · grind [ValidIrq, stepIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]
  · grind [ValidIrq, stepIrq, NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, hasAction, removeAction, removeAction_mem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasAction_ex_devId, hasAction_gx, removeAction_gm, removeAction_gk, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasAction_app_or, NoDupNat_devId_ap_id, NoDupNat_devId_removeAction_id, rm, rn, rl, re]))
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
