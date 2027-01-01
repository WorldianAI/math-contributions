/-
  AutoPrize (autoprize.org), problem linux-security-landlock-staging-attenuation-fsm
  Accepted 2026-12-31, proof id 59706, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupRuleObj_append (l : List ObjRule) (a : ObjRule) (h : NoDupRuleObj l) (h2 : ∀ x ∈ l, x.objId ≠ a.objId) : NoDupRuleObj (l ++ [a]) := by
  induction l <;> first | grind [NoDupRuleObj] | grind (splits := 20) [NoDupRuleObj, Option.isSome]
theorem NoDupRuleObj_cat_objId (l m : List ObjRule) : NoDupRuleObj (l ++ m) ↔ NoDupRuleObj l ∧ NoDupRuleObj m ∧ ∀ x ∈ l, ∀ y ∈ m, x.objId ≠ y.objId := by
  induction l <;> first | grind [NoDupRuleObj] | grind (splits := 20) [NoDupRuleObj, Option.isSome]
theorem mo (a b c : AccessMask) (h : maskLeq a c = true) (h2 : maskLeq b c = true) : maskLeq (maskOr a b) c = true := by
  rcases a with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rcases c with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> simp_all [maskLeq, maskOr]
theorem um (k : Nat) (m : AccessMask) (l : List ObjRule) (x : ObjRule) (h : x ∈ upsertRule k m l) : x.objId = k ∨ ∃ y ∈ l, x.objId = y.objId := by
  induction l with
  | nil => simp [upsertRule] at h; subst h; exact Or.inl rfl
  | cons a t ih =>
    simp only [upsertRule] at h; split at h <;> rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr ⟨a, by simp, rfl⟩
    · exact Or.inr ⟨x, by simp [h], rfl⟩
    · exact Or.inr ⟨x, by simp, rfl⟩
    · rcases ih h with q | ⟨y, h1, h2⟩
      · exact Or.inl q
      · exact Or.inr ⟨y, by simp [h1], h2⟩
theorem nu (k : Nat) (m : AccessMask) (l : List ObjRule) (h : NoDupRuleObj l) : NoDupRuleObj (upsertRule k m l) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a t ih =>
    simp only [upsertRule]; split
    · exact ⟨h.1, h.2⟩
    · rename_i c; simp at c
      refine ⟨fun x hx => ?_, ih h.2⟩
      rcases um _ _ _ _ hx with q | ⟨y, h1, h2⟩
      · rw [q]; exact c
      · rw [h2]; exact h.1 y h1
theorem ul (k : Nat) (m c : AccessMask) (l : List ObjRule) (hm : maskLeq m c = true) (h : ∀ r, r ∈ l → maskLeq r.allowed c = true) : ∀ r, r ∈ upsertRule k m l → maskLeq r.allowed c = true := by
  induction l with
  | nil => intro r hr; simp [upsertRule] at hr; subst hr; exact hm
  | cons a t ih =>
    intro r hr; simp only [upsertRule] at hr; split at hr <;> rcases List.mem_cons.1 hr with rfl | hr
    · exact mo _ _ _ (h a (by simp)) hm
    · exact h r (by simp [hr])
    · exact h r (by simp)
    · exact ih (fun x hx => h x (by simp [hx])) r hr
theorem step_ok (s : LandlockState) (op : LandlockOp) (h : ValidLandlock s) : ValidLandlock (stepLandlock s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases op with
  | createRuleset m =>
    simp only [stepLandlock]; split
    · exact h0
    · rename_i c; simp at c
      exact ⟨h1, h2, h3, fun q => by simp at q, fun _ => ⟨c.2, trivial, fun r hr => by simp at hr⟩, h6⟩
  | addRule k m =>
    simp only [stepLandlock]; split
    · exact h0
    · rename_i c; simp at c
      have q := h5 c.1.1
      exact ⟨h1, h2, h3, fun q => by simp [c.1.1] at q, fun _ => ⟨q.1, nu _ _ _ q.2.1, ul _ _ _ _ c.1.2 q.2.2⟩, h6⟩
  | restrictSelf =>
    simp only [stepLandlock]; split
    · exact h0
    · rename_i c; simp at c
      have q := h5 c.1
      refine ⟨h1, by dsimp only [List.length_cons]; omega, by dsimp only [List.length_cons]; omega, fun _ => ⟨rfl, rfl⟩, fun q => by simp at q, ?_⟩
      intro l hl; rcases List.mem_cons.1 hl with rfl | hl
      · exact q
      · exact h6 l hl
  | checkAccess k r => simp only [stepLandlock]; split <;> exact h0
--nohint mo
--nohint um
--nohint nu
--nohint ul


theorem run_ok (ops : List LandlockOp) : ∀ s, ValidLandlock s → ValidLandlock (runLandlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mLayers : Nat) : ValidLandlock (initLandlock mLayers) := by
  first | (simp [ValidLandlock, initLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]; done) | grind [ValidLandlock, initLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId] | (simp [ValidLandlock, initLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]; omega)
theorem reach_ok (mLayers : Nat) (ops : List LandlockOp) : ValidLandlock (runLandlock (initLandlock mLayers) ops) := run_ok ops _ (init_ok mLayers)
grind_pattern reach_ok => runLandlock (initLandlock mLayers) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLandlock, initLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]; done) | grind [ValidLandlock, initLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId] | (simp [ValidLandlock, initLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId])
  · (simp_all [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, initLandlock, stepLandlock, runLandlock, NoDupRuleObj, ValidLandlock, rwMask, rOnly, wOnly, xOnly, landlockWitnessTrace, NoDupRuleObj_append, NoDupRuleObj_cat_objId]; done)
  · (simp_all [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, initLandlock, stepLandlock, runLandlock, NoDupRuleObj, ValidLandlock, rwMask, rOnly, wOnly, xOnly, landlockWitnessTrace, NoDupRuleObj_append, NoDupRuleObj_cat_objId]; done)
  · (simp_all [maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, initLandlock, stepLandlock, runLandlock, NoDupRuleObj, ValidLandlock, rwMask, rOnly, wOnly, xOnly, landlockWitnessTrace, NoDupRuleObj_append, NoDupRuleObj_cat_objId]; done)
  · grind [ValidLandlock, stepLandlock, maskNone, maskAll, maskAnd, maskOr, maskLeq, layerPermitsMask, lookupAllowed, upsertRule, effectiveAccess, NoDupRuleObj, rwMask, rOnly, wOnly, xOnly, NoDupRuleObj_append, NoDupRuleObj_cat_objId]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
