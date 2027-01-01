/-
  AutoPrize (autoprize.org), problem linux-iouring-sqpoll-park-wakeup-fsm
  Accepted 2026-12-30, proof id 59632, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : SqPollState) (op : SqPollOp) (h : ValidSqPoll s) : ValidSqPoll (stepSqPoll s op) := by
  simp only [ValidSqPoll] at h
  cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSqPoll]); (repeat' apply And.intro) <;> first | omega | grind [ValidSqPoll] | grind (splits := 20) [ValidSqPoll, Option.isSome, cases SqThreadMode] | (simp_all; done) | ((cases hq0 : s.mode) <;> simp_all [Option.isSome] <;> grind [ValidSqPoll, cases SqThreadMode]) | ((cases hq0 : s.mode) <;> grind [ValidSqPoll, Option.isSome, cases SqThreadMode]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidSqPoll, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases SqThreadMode]))
theorem run_ok (ops : List SqPollOp) : ∀ s, ValidSqPoll s → ValidSqPoll (runSqPoll s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (iLim bCap : Nat) : ValidSqPoll (initSqPoll iLim bCap) := by
  first | (simp [ValidSqPoll, initSqPoll]; done) | grind [ValidSqPoll, initSqPoll] | (simp [ValidSqPoll, initSqPoll]; omega)
theorem reach_ok (iLim bCap : Nat) (ops : List SqPollOp) : ValidSqPoll (runSqPoll (initSqPoll iLim bCap) ops) := run_ok ops _ (init_ok iLim bCap)
grind_pattern reach_ok => runSqPoll (initSqPoll iLim bCap) ops

theorem az6s (sz : SqPollState) (op : SqPollOp) (h : (sz.mode = SqThreadMode.stopped)) : (((stepSqPoll sz op).mode = SqThreadMode.stopped)) ∧ ((stepSqPoll sz op).mode = SqThreadMode.stopped) := by
  cases op <;> simp only [stepSqPoll] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done)
theorem az6 (opsz : List SqPollOp) : ∀ sz : SqPollState, ((sz.mode = SqThreadMode.stopped)) → (runSqPoll sz opsz).mode = SqThreadMode.stopped := by
  induction opsz with
  | nil => intro sz h; simp only [runSqPoll] at * <;> first | (simp_all; done) | omega | grind | grind [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az6s  sz op h
    have h2 := ih (stepSqPoll sz op) h1.1
    have h3 := h1.2
    simp only [runSqPoll] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az6s
--nohint az6
theorem az7s (sz : SqPollState) (op : SqPollOp) (h : (sz.mode = SqThreadMode.stopped)) : (((stepSqPoll sz op).mode = SqThreadMode.stopped)) ∧ ((stepSqPoll sz op).drainedTotal = sz.drainedTotal) := by
  cases op <;> simp only [stepSqPoll] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done)
theorem az7 (opsz : List SqPollOp) : ∀ sz : SqPollState, ((sz.mode = SqThreadMode.stopped)) → (runSqPoll sz opsz).drainedTotal = sz.drainedTotal := by
  induction opsz with
  | nil => intro sz h; simp only [runSqPoll] at * <;> first | (simp_all; done) | omega | grind | grind [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az7s  sz op h
    have h2 := ih (stepSqPoll sz op) h1.1
    have h3 := h1.2
    simp only [runSqPoll] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az7s
--nohint az7
theorem az8s (sz : SqPollState) (op : SqPollOp) (h : (sz.mode = SqThreadMode.stopped)) : (((stepSqPoll sz op).mode = SqThreadMode.stopped)) ∧ ((stepSqPoll sz op).pendingSqes = sz.pendingSqes) := by
  cases op <;> simp only [stepSqPoll] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done)
theorem az8 (opsz : List SqPollOp) : ∀ sz : SqPollState, ((sz.mode = SqThreadMode.stopped)) → (runSqPoll sz opsz).pendingSqes = sz.pendingSqes := by
  induction opsz with
  | nil => intro sz h; simp only [runSqPoll] at * <;> first | (simp_all; done) | omega | grind | grind [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az8s  sz op h
    have h2 := ih (stepSqPoll sz op) h1.1
    have h3 := h1.2
    simp only [runSqPoll] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az8s
--nohint az8

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSqPoll, initSqPoll]; done) | grind [ValidSqPoll, initSqPoll] | (simp [ValidSqPoll, initSqPoll]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSqPoll]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSqPoll]
       | cons op t ih =>
         simp only [runSqPoll] at *
         have h1 := ih (stepSqPoll s op)
         cases op <;> simp only [stepSqPoll] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSqPoll])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSqPoll]
       | cons op t ih =>
         simp only [runSqPoll] at *
         have h1 := ih (stepSqPoll s op)
         cases op <;> simp only [stepSqPoll] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSqPoll])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runSqPoll]
       | cons op t ih =>
         simp only [runSqPoll] at *
         have h1 := ih (stepSqPoll s op)
         cases op <;> simp only [stepSqPoll] at * <;> (repeat' split at *) <;> first | omega | grind [ValidSqPoll])
  · grind [ValidSqPoll, stepSqPoll]
  · grind [ValidSqPoll, stepSqPoll]
  · grind [ValidSqPoll, stepSqPoll]
  · (simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done)
  · (simp_all [initSqPoll, stepSqPoll, runSqPoll, ValidSqPoll, sqPollWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
