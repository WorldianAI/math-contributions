/-
  AutoPrize (autoprize.org), problem linux-security-safesetid-uid-policy-gate-fsm
  Accepted 2026-12-31, proof id 59713, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem isConstrained_ex_src (k : Nat) (l : List UidRule) : isConstrained k l = true ↔ ∃ e ∈ l, e.src = k := by
  induction l <;> first | grind [isConstrained] | grind (splits := 20) [isConstrained, Option.isSome]
theorem hasRule_gx (src dst : Nat) (l : List UidRule) : hasRule src dst l = true ↔ ∃ x ∈ l, (x.src == src && x.dst == dst) := by
  induction l <;> first | grind [hasRule] | grind (splits := 20) [hasRule, Option.isSome]
theorem isConstrained_gx (src : Nat) (l : List UidRule) : isConstrained src l = true ↔ ∃ x ∈ l, (x.src == src) := by
  induction l <;> first | grind [isConstrained] | grind (splits := 20) [isConstrained, Option.isSome]
theorem hasRule_app_or (src dst : Nat) (l m : List UidRule) : hasRule src dst (l ++ m) = (hasRule src dst l || hasRule src dst m) := by
  induction l <;> first | grind [hasRule] | grind (splits := 20) [hasRule, Option.isSome]
theorem isConstrained_app_or (src : Nat) (l m : List UidRule) : isConstrained src (l ++ m) = (isConstrained src l || isConstrained src m) := by
  induction l <;> first | grind [isConstrained] | grind (splits := 20) [isConstrained, Option.isSome]
theorem hr_f (a b : Nat) (l : List UidRule) (h : hasRule a b l = false) : ∀ x ∈ l, x ≠ ⟨a, b⟩ := by
  induction l <;> grind [hasRule]
theorem nd_app (r : UidRule) (l : List UidRule) (h : NoDupRule l) (h2 : ∀ x ∈ l, x ≠ r) : NoDupRule (l ++ [r]) := by
  induction l <;> grind [NoDupRule]
theorem nd_add (a b : Nat) (l : List UidRule) (h : NoDupRule l) (h2 : hasRule a b l = false) : NoDupRule (l ++ [⟨a, b⟩]) :=
  nd_app _ _ h (hr_f a b l h2)
theorem step_ok (s : SafeSetIdState) (op : SafeSetIdOp) (h : ValidSafeSetId s) : ValidSafeSetId (stepSafeSetId s op) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases op <;> simp only [stepSafeSetId] <;> (repeat' split) <;> try exact ⟨h1, h2, h3⟩
  · rename_i hc; simp at hc
    refine ⟨nd_add _ _ _ h1 hc.2, ?_, h3⟩
    intro r hr; simp at hr; rcases hr with hr | hr
    · exact h2 r hr
    · subst hr; exact hc.1.2
  · exact ⟨trivial, by simp, h3⟩
  all_goals exact ⟨h1, h2, by dsimp only; omega⟩
--nohint nd_app
--nohint hr_f


theorem run_ok (ops : List SafeSetIdOp) : ∀ s, ValidSafeSetId s → ValidSafeSetId (runSafeSetId s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSafeSetId (initSafeSetId ) := by
  first | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]; done) | grind [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add] | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]; omega)
theorem reach_ok  (ops : List SafeSetIdOp) : ValidSafeSetId (runSafeSetId (initSafeSetId ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSafeSetId (initSafeSetId ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]; done) | grind [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add] | (simp [ValidSafeSetId, initSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
       | cons op t ih =>
         simp only [runSafeSetId] at *
         have h1 := ih (stepSafeSetId s op)
         cases op <;> simp only [stepSafeSetId] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSafeSetId]) <;> (repeat' split) <;> first | rfl | grind [hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
       | cons op t ih =>
         simp only [runSafeSetId] at *
         have h1 := ih (stepSafeSetId s op)
         cases op <;> simp only [stepSafeSetId] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
       | cons op t ih =>
         simp only [runSafeSetId] at *
         have h1 := ih (stepSafeSetId s op)
         cases op <;> simp only [stepSafeSetId] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add])
  · grind [ValidSafeSetId, stepSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
  · grind [ValidSafeSetId, stepSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
  · grind [ValidSafeSetId, stepSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
  · grind [ValidSafeSetId, stepSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
  · grind [ValidSafeSetId, stepSafeSetId, hasRule, isConstrained, NoDupRule, isConstrained_ex_src, hasRule_gx, isConstrained_gx, hasRule_app_or, isConstrained_app_or, nd_add]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
