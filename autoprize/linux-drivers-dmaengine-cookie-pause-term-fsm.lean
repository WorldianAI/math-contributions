/-
  AutoPrize (autoprize.org), problem linux-drivers-dmaengine-cookie-pause-term-fsm
  Accepted 2026-12-30, proof id 59617, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : DmaChanState) (op : DmaChanOp) (h : ValidDmaChan s) : ValidDmaChan (stepDmaChan s op) := by
  simp only [ValidDmaChan] at h
  cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDmaChan]); (repeat' apply And.intro) <;> first | omega | grind [ValidDmaChan, isCookieComplete] | grind (splits := 20) [ValidDmaChan, Option.isSome, isCookieComplete, cases DmaState] | (simp_all; done) | ((cases hq0 : s.chanState) <;> simp_all [Option.isSome] <;> grind [ValidDmaChan, isCookieComplete, cases DmaState]) | ((cases hq0 : s.chanState) <;> grind [ValidDmaChan, Option.isSome, isCookieComplete, cases DmaState]) | (simp_all [Option.isSome]; grind [isCookieComplete]) | grind (splits := 25) (ematch := 10) [ValidDmaChan, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isCookieComplete, cases DmaState]))
theorem run_ok (ops : List DmaChanOp) : ∀ s, ValidDmaChan s → ValidDmaChan (runDmaChan s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (md : Nat) : ValidDmaChan (initDmaChan md) := by
  first | (simp [ValidDmaChan, initDmaChan, isCookieComplete]; done) | grind [ValidDmaChan, initDmaChan, isCookieComplete] | (simp [ValidDmaChan, initDmaChan, isCookieComplete]; omega)
theorem reach_ok (md : Nat) (ops : List DmaChanOp) : ValidDmaChan (runDmaChan (initDmaChan md) ops) := run_ok ops _ (init_ok md)
grind_pattern reach_ok => runDmaChan (initDmaChan md) ops

theorem az11s (cz : Nat) (sz : DmaChanState) (op : DmaChanOp) (h : (isCookieComplete sz cz)) : ((isCookieComplete (stepDmaChan sz op) cz)) ∧ (cz ≤ (stepDmaChan sz op).lastCompleted) := by
  cases op <;> simp only [stepDmaChan] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]; done)
theorem az11 (cz : Nat) (opsz : List DmaChanOp) : ∀ sz : DmaChanState, ((isCookieComplete sz cz)) → cz ≤ (runDmaChan sz opsz).lastCompleted := by
  induction opsz with
  | nil => intro sz h; simp only [runDmaChan] at * <;> first | (simp_all; done) | omega | grind | grind [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]
  | cons op opsz ih =>
    intro sz h
    have h1 := az11s cz sz op h
    have h2 := ih (stepDmaChan sz op) h1.1
    have h3 := h1.2
    simp only [runDmaChan] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az11s
--nohint az11

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDmaChan, initDmaChan, isCookieComplete]; done) | grind [ValidDmaChan, initDmaChan, isCookieComplete] | (simp [ValidDmaChan, initDmaChan, isCookieComplete]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isCookieComplete])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaChan]) <;> (repeat' split) <;> first | rfl | grind [isCookieComplete]))
  · (simp_all [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]; done)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runDmaChan, isCookieComplete]
       | cons op t ih =>
         simp only [runDmaChan] at *
         have h1 := ih (stepDmaChan s op)
         cases op <;> simp only [stepDmaChan] at * <;> (repeat' split at *) <;> first | omega | grind [ValidDmaChan, isCookieComplete])
  · (simp_all [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]; done)
  · (simp_all [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]; done)
  · (simp_all [initDmaChan, isCookieComplete, stepDmaChan, runDmaChan, ValidDmaChan, dmaChanWitnessTrace]; done)
  · rfl
  · rfl
  · rfl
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
