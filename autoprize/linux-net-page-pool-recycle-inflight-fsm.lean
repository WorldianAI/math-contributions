/-
  AutoPrize (autoprize.org), problem linux-net-page-pool-recycle-inflight-fsm
  Accepted 2026-12-31, proof id 59637, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : PagePoolState) (op : PagePoolOp) (h : ValidPagePool s) : ValidPagePool (stepPagePool s op) := by
  simp only [ValidPagePool] at h
  cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPagePool]); (repeat' apply And.intro) <;> first | omega | grind [ValidPagePool] | grind (splits := 20) [ValidPagePool, Option.isSome, cases PagePoolPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidPagePool, cases PagePoolPhase]) | ((cases hq0 : s.phase) <;> grind [ValidPagePool, Option.isSome, cases PagePoolPhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidPagePool, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases PagePoolPhase]))
theorem run_ok (ops : List PagePoolOp) : ∀ s, ValidPagePool s → ValidPagePool (runPagePool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ccap rcap : Nat) : ValidPagePool (initPagePool ccap rcap) := by
  first | (simp [ValidPagePool, initPagePool]; done) | grind [ValidPagePool, initPagePool] | (simp [ValidPagePool, initPagePool]; omega)
theorem reach_ok (ccap rcap : Nat) (ops : List PagePoolOp) : ValidPagePool (runPagePool (initPagePool ccap rcap) ops) := run_ok ops _ (init_ok ccap rcap)
grind_pattern reach_ok => runPagePool (initPagePool ccap rcap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPagePool, initPagePool]; done) | grind [ValidPagePool, initPagePool] | (simp [ValidPagePool, initPagePool]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runPagePool]
       | cons op t ih =>
         simp only [runPagePool] at *
         have h1 := ih (stepPagePool s op)
         cases op <;> simp only [stepPagePool] at * <;> (repeat' split at *) <;> first | omega | grind [ValidPagePool])
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · grind [ValidPagePool, stepPagePool]
  · grind [ValidPagePool, stepPagePool]
  · grind [ValidPagePool, stepPagePool]
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (simp_all [initPagePool, stepPagePool, runPagePool, ValidPagePool, pagePoolWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPagePool]) <;> (repeat' split) <;> first | rfl | grind []))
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
