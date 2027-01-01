/-
  AutoPrize (autoprize.org), problem linux-cgroup-pids-v2-tree-charge-rollback
  Accepted 2026-12-30, proof id 59550, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : CgroupPidsState) (op : PidsOp) (h : ValidPids s) : ValidPids (stepPids s op) := by
  simp only [ValidPids] at h
  cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPids]); (repeat' apply And.intro) <;> first | omega | grind [ValidPids, withinLim] | grind (splits := 20) [ValidPids, Option.isSome, withinLim, cases CgTarget] | (simp_all; done) | (simp_all [Option.isSome]; grind [withinLim])))
theorem run_ok (ops : List PidsOp) : ∀ s, ValidPids s → ValidPids (runPids s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limR limA limB : Option Nat) : ValidPids (initPids limR limA limB) := by
  first | (simp [ValidPids, initPids, withinLim]; done) | grind [ValidPids, initPids, withinLim] | (simp [ValidPids, initPids, withinLim]; omega)
theorem reach_ok (limR limA limB : Option Nat) (ops : List PidsOp) : ValidPids (runPids (initPids limR limA limB) ops) := run_ok ops _ (init_ok limR limA limB)
grind_pattern reach_ok => runPids (initPids limR limA limB) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPids, initPids, withinLim]; done) | grind [ValidPids, initPids, withinLim] | (simp [ValidPids, initPids, withinLim]; omega))
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · (simp_all [withinLim, initPids, stepPids, runPids, ValidPids, pidsWitnessTrace]; done)
  · ((try simp only [stepPids]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidPids, stepPids, withinLim])
  · ((try simp only [stepPids]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidPids, stepPids, withinLim])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [withinLim])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | rfl | grind [withinLim]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [withinLim])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | rfl | grind [withinLim]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [withinLim])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | rfl | grind [withinLim]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [withinLim])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | rfl | grind [withinLim]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [withinLim])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | rfl | grind [withinLim]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [withinLim])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPids]) <;> (repeat' split) <;> first | rfl | grind [withinLim]))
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
