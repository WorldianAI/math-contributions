/-
  AutoPrize (autoprize.org), problem linux-security-landlock-layer-narrow-fsm
  Accepted 2026-12-31, proof id 59705, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sa (r l e : AccessRights) (h : rightsSubset r e = false) : rightsSubset r (rightsAnd l e) = false := by
  rcases r with ⟨a, b, c, d⟩; rcases l with ⟨a1, b1, c1, d1⟩; rcases e with ⟨a2, b2, c2, d2⟩
  simp only [rightsSubset, rightsAnd] at *
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> grind
theorem sx (r : AccessRights) (s : LandlockState) (op : LandlockOp) (h : rightsSubset r s.effective = false) : rightsSubset r (stepLandlock s op).effective = false := by
  cases op <;> simp only [stepLandlock] <;> (repeat' split) <;> first | exact h | exact sa _ _ _ h
theorem rx (r : AccessRights) (ops : List LandlockOp) : ∀ s : LandlockState, rightsSubset r s.effective = false → rightsSubset r (runLandlock s ops).effective = false := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (sx r s a h)
--nohint sa
--nohint sx
--nohint rx

theorem step_ok (s : LandlockState) (op : LandlockOp) (h : ValidLandlock s) : ValidLandlock (stepLandlock s op) := by
  simp only [ValidLandlock] at h
  cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLandlock]); (repeat' apply And.intro) <;> first | omega | grind [ValidLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty] | grind (splits := 20) [ValidLandlock, Option.isSome, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]) | ((skip) <;> grind [ValidLandlock, Option.isSome, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]) | (simp_all [Option.isSome]; grind [fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]) | grind (splits := 25) (ematch := 10) [ValidLandlock, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]))
theorem run_ok (ops : List LandlockOp) : ∀ s, ValidLandlock s → ValidLandlock (runLandlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidLandlock (initLandlock cap) := by
  first | (simp [ValidLandlock, initLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]; done) | grind [ValidLandlock, initLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty] | (simp [ValidLandlock, initLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]; omega)
theorem reach_ok (cap : Nat) (ops : List LandlockOp) : ValidLandlock (runLandlock (initLandlock cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runLandlock (initLandlock cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLandlock, initLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]; done) | grind [ValidLandlock, initLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty] | (simp [ValidLandlock, initLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, rRW, rReadOnly, rExecOnly, rEmpty])
  · (simp_all [fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, initLandlock, stepLandlock, runLandlock, ValidLandlock, rRW, rReadOnly, rExecOnly, rEmpty, landlockWitnessTrace]; done)
  · (simp_all [fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, initLandlock, stepLandlock, runLandlock, ValidLandlock, rRW, rReadOnly, rExecOnly, rEmpty, landlockWitnessTrace]; done)
  · (simp_all [fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, initLandlock, stepLandlock, runLandlock, ValidLandlock, rRW, rReadOnly, rExecOnly, rEmpty, landlockWitnessTrace]; done)
  · (simp_all [fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, initLandlock, stepLandlock, runLandlock, ValidLandlock, rRW, rReadOnly, rExecOnly, rEmpty, landlockWitnessTrace]; done)
  · (simp_all [fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, initLandlock, stepLandlock, runLandlock, ValidLandlock, rRW, rReadOnly, rExecOnly, rEmpty, landlockWitnessTrace]; done)
  · (simp_all [fullRights, rightsSubset, rightsAnd, layerPermits, computeEffective, initLandlock, stepLandlock, runLandlock, ValidLandlock, rRW, rReadOnly, rExecOnly, rEmpty, landlockWitnessTrace]; done)
  · rename_i s ops req hv hh
    have hr := rx req ops s hh
    simp [stepLandlock, hr]
  · rename_i s ops req hv hh
    have hr := rx req ops s hh
    simp [stepLandlock, hr]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
