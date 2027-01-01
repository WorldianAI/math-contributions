/-
  AutoPrize (autoprize.org), problem linux-irq-nested-disable-pending-replay
  Accepted 2026-12-31, proof id 59656, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem dn (k : Nat) : ∀ s, (runIrq s (repeatIrqOp k .disableIrq)).depth = s.depth + k ∧ (0 < k → (runIrq s (repeatIrqOp k .disableIrq)).masked = true) := by
  induction k with
  | zero => intro s; exact ⟨rfl, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ k ih =>
    intro s; have := ih (stepIrq s .disableIrq)
    simp only [repeatIrqOp, runIrq]
    refine ⟨by rw [this.1]; simp only [stepIrq]; omega, fun _ => ?_⟩
    cases k with
    | zero => rfl
    | succ k => exact this.2 (by omega)
theorem en (k : Nat) : ∀ s, s.depth = k → (k = 0 → s.masked = false) → (runIrq s (repeatIrqOp k .enableIrq)).depth = 0 ∧ (runIrq s (repeatIrqOp k .enableIrq)).masked = false := by
  induction k with
  | zero => intro s h h2; exact ⟨h, h2 rfl⟩
  | succ k ih =>
    intro s h _
    simp only [repeatIrqOp, runIrq]
    refine ih _ ?_ ?_
    · simp only [stepIrq, h]; (repeat' split) <;> simp_all <;> omega
    · intro z; subst z; simp only [stepIrq, h]; (repeat' split) <;> simp_all
theorem ra (a b : List IrqOp) : ∀ s, runIrq s (a ++ b) = runIrq (runIrq s a) b := by
  induction a with
  | nil => intro s; rfl
  | cons x t ih => intro s; exact ih _
theorem de (s : IrqState) (k : Nat) (h : ValidIrq s) (h0 : s.depth = 0) : (runIrq s (repeatIrqOp k .disableIrq ++ repeatIrqOp k .enableIrq)).depth = 0 ∧ (runIrq s (repeatIrqOp k .disableIrq ++ repeatIrqOp k .enableIrq)).masked = false := by
  rw [ra]; refine en k _ (by rw [(dn k s).1, h0]; omega) ?_
  intro z; subst z; show s.masked = false
  cases m : s.masked with
  | false => rfl
  | true => have := h.1.1 m; omega
--nohint dn
--nohint en
--nohint ra
--nohint de

theorem step_ok (s : IrqState) (op : IrqOp) (h : ValidIrq s) : ValidIrq (stepIrq s op) := by
  simp only [ValidIrq] at h
  cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIrq]); (repeat' apply And.intro) <;> first | omega | grind [ValidIrq, repeatIrqOp] | grind (splits := 20) [ValidIrq, Option.isSome, repeatIrqOp] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIrq, repeatIrqOp]) | ((skip) <;> grind [ValidIrq, Option.isSome, repeatIrqOp]) | (simp_all [Option.isSome]; grind [repeatIrqOp]) | grind (splits := 25) (ematch := 10) [ValidIrq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, repeatIrqOp]))
theorem run_ok (ops : List IrqOp) : ∀ s, ValidIrq s → ValidIrq (runIrq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIrq (initIrq ) := by
  first | (simp [ValidIrq, initIrq, repeatIrqOp]; done) | grind [ValidIrq, initIrq, repeatIrqOp] | (simp [ValidIrq, initIrq, repeatIrqOp]; omega)
theorem reach_ok  (ops : List IrqOp) : ValidIrq (runIrq (initIrq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIrq (initIrq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrq, initIrq, repeatIrqOp]; done) | grind [ValidIrq, initIrq, repeatIrqOp] | (simp [ValidIrq, initIrq, repeatIrqOp]; omega))
  · rename_i s k h h0
    rw [(dn k s).1, h0]; omega
  · exact (dn _ _).2 ‹_›
  · exact (de _ _ ‹_› ‹_›).1
  · exact (de _ _ ‹_› ‹_›).2
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · grind [ValidIrq, stepIrq, repeatIrqOp]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [repeatIrqOp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [repeatIrqOp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [repeatIrqOp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [repeatIrqOp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [repeatIrqOp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [repeatIrqOp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [repeatIrqOp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [repeatIrqOp]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
