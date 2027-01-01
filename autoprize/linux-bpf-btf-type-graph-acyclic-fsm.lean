/-
  AutoPrize (autoprize.org), problem linux-bpf-btf-type-graph-acyclic-fsm
  Accepted 2026-12-30, proof id 59612, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem vt_app (k : BtfKind) (l : List BtfKind) : ∀ i, validTailFrom i l → validNewKind (i + l.length) k = true → validTailFrom i (l ++ [k]) := by
  induction l <;> grind [validTailFrom]
theorem vb_app (k : BtfKind) (l : List BtfKind) (h : validBtfTable l) (hk : validNewKind l.length k = true) : validBtfTable (l ++ [k]) := by
  cases l with
  | nil => exact h.elim
  | cons a t => exact ⟨h.1, vt_app k t 1 h.2 (by rw [Nat.add_comm]; exact hk)⟩
--nohint vt_app
theorem tv (l : List BtfKind) : ∀ b i k, validTailFrom b l → getType i l = some k → validNewKind (b + i) k = true := by
  induction l with
  | nil => intro b i k _ h; simp [getType] at h
  | cons a t ih =>
    intro b i k h1 h2
    cases i with
    | zero => simp [getType] at h2; subst h2; exact h1.1
    | succ i => have := ih (b + 1) i k h1.2 h2; rw [show b + (i + 1) = b + 1 + i by omega]; exact this
theorem tl (l : List BtfKind) (i : Nat) (k : BtfKind) (t : Nat) (h : validBtfTable l) (h1 : getType i l = some k) (h2 : modTarget k = some t) : t < i := by
  cases l with
  | nil => exact h.elim
  | cons a r =>
    cases i with
    | zero => simp [getType] at h1; subst h1; rw [h.1] at h2; simp [modTarget] at h2
    | succ i =>
      have := tv r 1 i k h.2 h1
      cases k <;> simp [modTarget] at h2 <;> subst h2 <;> simp [validNewKind] at this <;> omega
theorem gl (l : List BtfKind) : ∀ i, i < l.length → ∃ k, getType i l = some k := by
  induction l with
  | nil => intro i h; simp at h
  | cons a t ih => intro i h; cases i with
    | zero => exact ⟨a, rfl⟩
    | succ i => exact ih i (by simp at h; omega)
theorem ga (l : List BtfKind) (x : BtfKind) : ∀ i, i < l.length → getType i (l ++ [x]) = getType i l := by
  induction l with
  | nil => intro i h; simp at h
  | cons a t ih => intro i h; cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at h; omega)
theorem rs1 (l : List BtfKind) (h : validBtfTable l) : ∀ f i, i < l.length → i ≤ f → resolveSteps f l i ≤ i ∧ ∃ k, getType (resolveSteps f l i) l = some k ∧ modTarget k = none := by
  intro f
  induction f with
  | zero =>
    intro i hi hf
    obtain ⟨k, hk⟩ := gl l i hi
    refine ⟨Nat.le_refl _, k, hk, ?_⟩
    cases hm : modTarget k with
    | none => rfl
    | some t => have := tl l i k t h hk hm; omega
  | succ f ih =>
    intro i hi hf
    obtain ⟨k, hk⟩ := gl l i hi
    cases hm : modTarget k with
    | none =>
      rw [show resolveSteps (f + 1) l i = i by simp only [resolveSteps, hk, hm]]; exact ⟨Nat.le_refl _, k, hk, hm⟩
    | some t =>
      have := tl l i k t h hk hm
      have hh := ih t (by omega) (by omega)
      rw [show resolveSteps (f + 1) l i = resolveSteps f l t by simp only [resolveSteps, hk, hm]]; exact ⟨by omega, hh.2⟩
theorem rs2 (l : List BtfKind) (h : validBtfTable l) : ∀ f g i, i < l.length → i ≤ f → i ≤ g → resolveSteps f l i = resolveSteps g l i := by
  intro f
  induction f with
  | zero =>
    intro g i hi hf hg
    have := (rs1 l h g i hi hg).1
    simp only [resolveSteps]; omega
  | succ f ih =>
    intro g i hi hf hg
    obtain ⟨k, hk⟩ := gl l i hi
    cases g with
    | zero => have := (rs1 l h (f + 1) i hi hf).1; simp only [resolveSteps] at *; omega
    | succ g =>
      cases hm : modTarget k with
      | none => simp only [resolveSteps, hk, hm]
      | some t =>
        have := tl l i k t h hk hm
        simp only [resolveSteps, hk, hm]; exact ih g t (by omega) (by omega) (by omega)
theorem rs3 (l : List BtfKind) (i : Nat) (k : BtfKind) (h : getType i l = some k) (h2 : modTarget k = none) : ∀ f, resolveSteps f l i = i := by
  intro f; cases f <;> simp only [resolveSteps, h, h2]
theorem rs4 (l : List BtfKind) (x : BtfKind) (h : validBtfTable l) : ∀ f i, i < l.length → resolveSteps f (l ++ [x]) i = resolveSteps f l i := by
  intro f
  induction f with
  | zero => intro i _; rfl
  | succ f ih =>
    intro i hi
    obtain ⟨k, hk⟩ := gl l i hi
    have hg := ga l x i hi
    cases hm : modTarget k with
    | none => simp only [resolveSteps, hg, hk, hm]
    | some t =>
      have := tl l i k t h hk hm
      simp only [resolveSteps, hg, hk, hm]; exact ih t (by omega)
--nohint tv
--nohint tl
--nohint gl
--nohint ga
--nohint rs1
--nohint rs2
--nohint rs3
--nohint rs4

theorem step_ok (s : BtfState) (op : BtfOp) (h : ValidBtf s) : ValidBtf (stepBtf s op) := by
  simp only [ValidBtf] at h
  cases op <;> (try simp only [stepBtf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidBtf]); (repeat' apply And.intro) <;> first | omega | grind [ValidBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app] | grind (splits := 20) [ValidBtf, Option.isSome, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app, cases BtfKind] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app, cases BtfKind]) | ((skip) <;> grind [ValidBtf, Option.isSome, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app, cases BtfKind]) | (simp_all [Option.isSome]; grind [isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]) | grind (splits := 25) (ematch := 10) [ValidBtf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app, cases BtfKind]))
theorem run_ok (ops : List BtfOp) : ∀ s, ValidBtf s → ValidBtf (runBtf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBtf (initBtf ) := by
  first | (simp [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]; done) | grind [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app] | (simp [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]; omega)
theorem reach_ok  (ops : List BtfOp) : ValidBtf (runBtf (initBtf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBtf (initBtf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]; done) | grind [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app] | (simp [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]; omega))
  · ((try simp only [ValidBtf, stepBtf] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app, cases BtfKind])
  · ((try simp only [ValidBtf, stepBtf] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app, cases BtfKind])
  · rename_i s i h hi
    exact (rs1 _ h.1 i i hi (Nat.le_refl _)).1
  · rename_i s i h hi
    exact Nat.lt_of_le_of_lt (rs1 _ h.1 i i hi (Nat.le_refl _)).1 hi
  · rename_i s i h hi
    obtain ⟨k, h1, h2⟩ := (rs1 _ h.1 i i hi (Nat.le_refl _)).2
    simp only [btfSkipModifiers, h1]
    cases k <;> simp_all [modTarget, isModifier]
  · rename_i s i f h hi hf
    exact rs2 _ h.1 _ _ _ hi hf (Nat.le_refl _)
  · rename_i s i h hi
    obtain ⟨k, h1, h2⟩ := (rs1 _ h.1 i i hi (Nat.le_refl _)).2
    exact rs3 _ _ k h1 h2 _
  · rename_i s i k t h hi h1 h2
    have ht := tl _ i k t h.1 h1 h2
    cases i with
    | zero => omega
    | succ i =>
      simp only [btfSkipModifiers]
      rw [show resolveSteps (i + 1) s.types (i + 1) = resolveSteps i s.types t by simp only [resolveSteps, h1, h2]]
      exact rs2 _ h.1 _ _ _ (by omega) (by omega) (Nat.le_refl _)
  · rename_i s k i h hi
    simp only [stepBtf]; split
    · exact rs4 _ _ h.1 _ _ hi
    · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBtf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBtf]) <;> (repeat' split) <;> first | rfl | grind [isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBtf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBtf]) <;> (repeat' split) <;> first | rfl | grind [isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBtf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBtf]) <;> (repeat' split) <;> first | rfl | grind [isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]))
  · (with_reducible apply run_ok; first | (simp [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]; done) | grind [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app] | (simp [ValidBtf, initBtf, isModifier, modTarget, validNewKind, getType, resolveSteps, btfSkipModifiers, validTailFrom, validBtfTable, vb_app]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
