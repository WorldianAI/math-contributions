/-
  AutoPrize (autoprize.org), problem linux-security-landlock-domain-hierarchy-fsm
  Accepted 2026-12-31, proof id 59849, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fa (x : FsRights) (l : List FsRights) : ∀ a, foldRights a (l ++ [x]) = intersectRights (foldRights a l) x := by
  induction l with
  | nil => intro a; rfl
  | cons b t ih => intro a; exact ih _

theorem step_ok (s : LandlockState) (op : LandlockOp) (h : ValidLandlock s) : ValidLandlock (stepLandlock s op) := by
  simp only [ValidLandlock] at h
  cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLandlock]); (repeat' apply And.intro) <;> first | omega | grind [ValidLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa] | grind (splits := 20) [ValidLandlock, Option.isSome, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]) | ((skip) <;> grind [ValidLandlock, Option.isSome, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]) | (simp_all [Option.isSome]; grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]) | grind (splits := 25) (ematch := 10) [ValidLandlock, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]))
theorem run_ok (ops : List LandlockOp) : ∀ s, ValidLandlock s → ValidLandlock (runLandlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidLandlock (initLandlock cap) := by
  first | (simp [ValidLandlock, initLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]; done) | grind [ValidLandlock, initLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa] | (simp [ValidLandlock, initLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]; omega)
theorem reach_ok (cap : Nat) (ops : List LandlockOp) : ValidLandlock (runLandlock (initLandlock cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runLandlock (initLandlock cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLandlock, initLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]; done) | grind [ValidLandlock, initLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa] | (simp [ValidLandlock, initLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
       | cons op t ih =>
         simp only [runLandlock] at *
         have h1 := ih (stepLandlock s op)
         cases op <;> simp only [stepLandlock] at * <;> (repeat' split at *) <;> first | omega | grind [ValidLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepLandlock]) <;> (repeat' split) <;> first | rfl | grind [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]))
  · (simp_all [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, initLandlock, stepLandlock, runLandlock, ValidLandlock, roRights, rwExecRights, writeReq, landlockWitnessTrace, fa]; done)
  · (simp_all [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, initLandlock, stepLandlock, runLandlock, ValidLandlock, roRights, rwExecRights, writeReq, landlockWitnessTrace, fa]; done)
  · (simp_all [allRights, intersectRights, rightsSub, rightsSubBool, foldRights, initLandlock, stepLandlock, runLandlock, ValidLandlock, roRights, rwExecRights, writeReq, landlockWitnessTrace, fa]; done)
  · grind [ValidLandlock, stepLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
  · grind [ValidLandlock, stepLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
  · grind [ValidLandlock, stepLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
  · grind [ValidLandlock, stepLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
  · grind [ValidLandlock, stepLandlock, allRights, intersectRights, rightsSub, rightsSubBool, foldRights, roRights, rwExecRights, writeReq, fa]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
