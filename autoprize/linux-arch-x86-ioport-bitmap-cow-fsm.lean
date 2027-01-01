/-
  AutoPrize (autoprize.org), problem linux-arch-x86-ioport-bitmap-cow-fsm
  Accepted 2026-12-30, proof id 59526, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasPort_iff (k : Nat) (l : List Nat) : hasPort k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasPort] | grind (splits := 20) [hasPort, Option.isSome]
theorem NoDupPort_append (l : List Nat) (a : Nat) (h : NoDupPort l) (h2 : a ∉ l) : NoDupPort (l ++ [a]) := by
  induction l <;> first | grind [NoDupPort, hasPort_iff] | grind (splits := 20) [NoDupPort, hasPort_iff, Option.isSome]
theorem removePort_len_le (p : Nat) (l : List Nat) : (removePort p l).length ≤ l.length := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem removePort_sub (p : Nat) (l : List Nat) (x : Nat) (h : x ∈ removePort p l) : x ∈ l := by
  induction l <;> first | grind [removePort] | grind (splits := 20) [removePort, Option.isSome]
theorem NoDupPort_removePort_p (p : Nat) (l : List Nat) (h : NoDupPort l) : NoDupPort (removePort p l) := by
  induction l <;> first | grind [removePort, NoDupPort, removePort_sub] | grind (splits := 20) [removePort, NoDupPort, removePort_sub, Option.isSome]
theorem NoDupPort_app (l : List Nat) (m : List Nat) (h : NoDupPort (l ++ m)) : NoDupPort l := by
  induction l <;> first | grind [NoDupPort] | grind (splits := 20) [NoDupPort, Option.isSome]
theorem NoDupPort_cat (l m : List Nat) : NoDupPort (l ++ m) ↔ NoDupPort l ∧ NoDupPort m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupPort, hasPort_iff] | grind (splits := 20) [NoDupPort, hasPort_iff, Option.isSome]
theorem AllPortsValid_cat (k : Nat) (l m : List Nat) : AllPortsValid k (l ++ m) ↔ AllPortsValid k l ∧ AllPortsValid k m := by
  induction l <;> first | grind [AllPortsValid] | grind (splits := 20) [AllPortsValid, Option.isSome]
theorem AllPortsValid_removePort_p (k : Nat) (q : Nat) (l : List Nat) (h : AllPortsValid k l) : AllPortsValid k (removePort q l) := by
  induction l <;> first | grind [AllPortsValid, removePort] | grind (splits := 20) [AllPortsValid, removePort, Option.isSome]
theorem AllPortsValid_mono (k j : Nat) (l : List Nat) (h : AllPortsValid k l) (hj : k ≤ j) : AllPortsValid j l := by
  induction l <;> first | grind [AllPortsValid] | grind (splits := 20) [AllPortsValid, Option.isSome]
theorem AllPortsValid_lt (k : Nat) (l : List Nat) (e : Nat) (h : AllPortsValid k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [AllPortsValid] | grind (splits := 20) [AllPortsValid, Option.isSome]
theorem hasPort_app_or (p : Nat) (l m : List Nat) : hasPort p (l ++ m) = (hasPort p l || hasPort p m) := by
  induction l <;> first | grind [hasPort] | grind (splits := 20) [hasPort, Option.isSome]
theorem step_ok (s : IoPortState) (op : IoPortOp) (h : ValidIoPort s) : ValidIoPort (stepIoPort s op) := by
  simp only [ValidIoPort] at h
  cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIoPort]); (repeat' apply And.intro) <;> first | omega | grind [ValidIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or] | grind (splits := 20) [ValidIoPort, Option.isSome, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or] | (simp_all; done) | (simp_all [Option.isSome]; grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])))
theorem run_ok (ops : List IoPortOp) : ∀ s, ValidIoPort s → ValidIoPort (runIoPort s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mp : Nat) (cap : Bool) : ValidIoPort (initIoPort mp cap) := by
  first | (simp [ValidIoPort, initIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done) | grind [ValidIoPort, initIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or] | (simp [ValidIoPort, initIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; omega)
theorem reach_ok (mp : Nat) (cap : Bool) (ops : List IoPortOp) : ValidIoPort (runIoPort (initIoPort mp cap) ops) := run_ok ops _ (init_ok mp cap)
grind_pattern reach_ok => runIoPort (initIoPort mp cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIoPort, initIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done) | grind [ValidIoPort, initIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or] | (simp [ValidIoPort, initIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | rfl | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]
       | cons op t ih =>
         simp only [runIoPort] at *
         have h1 := ih (stepIoPort s op)
         cases op <;> simp only [stepIoPort] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | rfl | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | rfl | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | rfl | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | rfl | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIoPort]) <;> (repeat' split) <;> first | rfl | grind [hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]))
  · (simp_all [hasPort, removePort, AllPortsValid, NoDupPort, initIoPort, stepIoPort, runIoPort, ValidIoPort, ioPortWitnessTrace, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done)
  · (simp_all [hasPort, removePort, AllPortsValid, NoDupPort, initIoPort, stepIoPort, runIoPort, ValidIoPort, ioPortWitnessTrace, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done)
  · (simp_all [hasPort, removePort, AllPortsValid, NoDupPort, initIoPort, stepIoPort, runIoPort, ValidIoPort, ioPortWitnessTrace, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done)
  · (simp_all [hasPort, removePort, AllPortsValid, NoDupPort, initIoPort, stepIoPort, runIoPort, ValidIoPort, ioPortWitnessTrace, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done)
  · (simp_all [hasPort, removePort, AllPortsValid, NoDupPort, initIoPort, stepIoPort, runIoPort, ValidIoPort, ioPortWitnessTrace, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done)
  · (simp_all [hasPort, removePort, AllPortsValid, NoDupPort, initIoPort, stepIoPort, runIoPort, ValidIoPort, ioPortWitnessTrace, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done)
  · (simp_all [hasPort, removePort, AllPortsValid, NoDupPort, initIoPort, stepIoPort, runIoPort, ValidIoPort, ioPortWitnessTrace, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]; done)
  · grind [ValidIoPort, stepIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]
  · grind [ValidIoPort, stepIoPort, hasPort, removePort, AllPortsValid, NoDupPort, hasPort_iff, NoDupPort_append, removePort_len_le, removePort_sub, NoDupPort_removePort_p, NoDupPort_app, NoDupPort_cat, AllPortsValid_cat, AllPortsValid_removePort_p, AllPortsValid_mono, AllPortsValid_lt, hasPort_app_or]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
