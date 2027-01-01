/-
  AutoPrize (autoprize.org), problem linux-net-tbf-dual-bucket-burst-law
  Accepted 2026-12-30, proof id 59560, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumBytes_append (l m : List Nat) : sumBytes (l ++ m) = sumBytes l + sumBytes m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem allPktValid_cat (k : Nat) (l m : List Nat) : allPktValid k (l ++ m) ↔ allPktValid k l ∧ allPktValid k m := by
  induction l <;> first | grind [allPktValid] | grind (splits := 20) [allPktValid, Option.isSome]
theorem allPktValid_mono (k j : Nat) (l : List Nat) (h : allPktValid k l) (hj : k ≤ j) : allPktValid j l := by
  induction l <;> first | grind [allPktValid] | grind (splits := 20) [allPktValid, Option.isSome]
theorem sumBytes_app_add  (l m : List Nat) : sumBytes  (l ++ m) = sumBytes  l + sumBytes  m := by
  induction l <;> first | grind [sumBytes] | grind (splits := 20) [sumBytes, Option.isSome]
theorem step_ok (s : TbfState) (op : TbfOp) (h : ValidTbf s) : ValidTbf (stepTbf s op) := by
  simp only [ValidTbf] at h
  cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTbf]); (repeat' apply And.intro) <;> first | omega | grind [ValidTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add] | grind (splits := 20) [ValidTbf, Option.isSome, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add] | (simp_all; done) | (simp_all [Option.isSome]; grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])))
theorem run_ok (ops : List TbfOp) : ∀ s, ValidTbf s → ValidTbf (runTbf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rateIn burstIn peakIn mtuIn limitIn : Nat) : ValidTbf (initTbf rateIn burstIn peakIn mtuIn limitIn) := by
  first | (simp [ValidTbf, initTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done) | grind [ValidTbf, initTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add] | (simp [ValidTbf, initTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; omega)
theorem reach_ok (rateIn burstIn peakIn mtuIn limitIn : Nat) (ops : List TbfOp) : ValidTbf (runTbf (initTbf rateIn burstIn peakIn mtuIn limitIn) ops) := run_ok ops _ (init_ok rateIn burstIn peakIn mtuIn limitIn)
grind_pattern reach_ok => runTbf (initTbf rateIn burstIn peakIn mtuIn limitIn) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTbf, initTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done) | grind [ValidTbf, initTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add] | (simp [ValidTbf, initTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; omega))
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · (simp_all [sumBytes, allPktValid, initTbf, stepTbf, runTbf, ValidTbf, tbfWitnessOps, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]; done)
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · grind [ValidTbf, stepTbf, sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> first | rfl | grind [sumBytes, allPktValid, sumBytes_append, allPktValid_cat, allPktValid_mono, sumBytes_app_add]))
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
