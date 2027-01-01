/-
  AutoPrize (autoprize.org), problem linux-iouring-napi-busy-poll-mode-tracking-fsm
  Accepted 2026-12-30, proof id 59541, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : NapiState) (op : NapiOp) (h : ValidNapi s) : ValidNapi (stepNapi s op) := by
  simp only [ValidNapi] at h
  cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNapi]); (repeat' apply And.intro) <;> first | omega | grind [ValidNapi] | grind (splits := 20) [ValidNapi, Option.isSome, cases NapiTrackMode] | (simp_all; done) | (simp_all [Option.isSome]; grind [])))
theorem run_ok (ops : List NapiOp) : ∀ s, ValidNapi s → ValidNapi (runNapi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidNapi (initNapi cap) := by
  first | (simp [ValidNapi, initNapi]; done) | grind [ValidNapi, initNapi] | (simp [ValidNapi, initNapi]; omega)
theorem reach_ok (cap : Nat) (ops : List NapiOp) : ValidNapi (runNapi (initNapi cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runNapi (initNapi cap) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNapi, initNapi]; done) | grind [ValidNapi, initNapi] | (simp [ValidNapi, initNapi]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNapi]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
  · (simp_all [initNapi, stepNapi, runNapi, ValidNapi, napiWitnessTrace]; done)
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
