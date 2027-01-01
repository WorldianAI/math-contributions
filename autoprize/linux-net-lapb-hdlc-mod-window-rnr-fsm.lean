/-
  AutoPrize (autoprize.org), problem linux-net-lapb-hdlc-mod-window-rnr-fsm
  Accepted 2026-12-30, proof id 59557, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : LapbState) (op : LapbOp) (h : ValidLapb s) : ValidLapb (stepLapb s op) := by
  simp only [ValidLapb] at h
  cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLapb]); (repeat' apply And.intro) <;> first | omega | grind [ValidLapb] | grind (splits := 20) [ValidLapb, Option.isSome, cases LapbPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List LapbOp) : ∀ s, ValidLapb s → ValidLapb (runLapb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (extended : Bool) (k : Nat) : ValidLapb (initLapb extended k) := by
  first | (simp [ValidLapb, initLapb]; done) | grind [ValidLapb, initLapb] | (simp [ValidLapb, initLapb]; omega)
theorem reach_ok (extended : Bool) (k : Nat) (ops : List LapbOp) : ValidLapb (runLapb (initLapb extended k) ops) := run_ok ops _ (init_ok extended k)
grind_pattern reach_ok => runLapb (initLapb extended k) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLapb, initLapb]; done) | grind [ValidLapb, initLapb] | (simp [ValidLapb, initLapb]; omega))
  · (simp_all [initLapb, stepLapb, runLapb, ValidLapb, lapbWitnessOps]; done)
  · (simp_all [initLapb, stepLapb, runLapb, ValidLapb, lapbWitnessOps]; done)
  · (simp_all [initLapb, stepLapb, runLapb, ValidLapb, lapbWitnessOps]; done)
  · (simp_all [initLapb, stepLapb, runLapb, ValidLapb, lapbWitnessOps]; done)
  · grind [ValidLapb, stepLapb]
  · grind [ValidLapb, stepLapb]
  · grind [ValidLapb, stepLapb]
  · (simp_all [initLapb, stepLapb, runLapb, ValidLapb, lapbWitnessOps]; done)
  · (simp_all [initLapb, stepLapb, runLapb, ValidLapb, lapbWitnessOps]; done)
  · (simp_all [initLapb, stepLapb, runLapb, ValidLapb, lapbWitnessOps]; done)
  · grind [ValidLapb, stepLapb]
  · grind [ValidLapb, stepLapb]
  · grind [ValidLapb, stepLapb]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLapb]) <;> (repeat' split) <;> first | rfl | grind []))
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
