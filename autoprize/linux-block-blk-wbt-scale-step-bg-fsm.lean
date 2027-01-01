/-
  AutoPrize (autoprize.org), problem linux-block-blk-wbt-scale-step-bg-fsm
  Accepted 2026-12-31, proof id 59965, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem cn (d k : Nat) (h : 2 ≤ d) : calcNormal d k ≤ d ∧ 1 ≤ calcNormal d k := by
  have := Nat.div_le_self d (2 ^ k)
  simp only [calcNormal]; omega
theorem cm (d k : Nat) : calcNormal d (k + 1) ≤ calcNormal d k := by
  have := Nat.div_le_div_left (a := d) (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_succ k)) (Nat.two_pow_pos k)
  rw [Nat.succ_eq_add_one] at this; simp only [calcNormal]; omega
--nohint cm

theorem step_ok (s : WbtState) (op : WbtOp) (h : ValidWbt s) : ValidWbt (stepWbt s op) := by
  simp only [ValidWbt] at h
  cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWbt]); (repeat' apply And.intro) <;> first | omega | grind [ValidWbt, calcNormal, calcBg, cn] | grind (splits := 20) [ValidWbt, Option.isSome, calcNormal, calcBg, cn] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidWbt, calcNormal, calcBg, cn]) | ((skip) <;> grind [ValidWbt, Option.isSome, calcNormal, calcBg, cn]) | (simp_all [Option.isSome]; grind [calcNormal, calcBg, cn]) | grind (splits := 25) (ematch := 10) [ValidWbt, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, calcNormal, calcBg, cn]))
theorem run_ok (ops : List WbtOp) : ∀ s, ValidWbt s → ValidWbt (runWbt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (depth : Nat) : ValidWbt (initWbt depth) := by
  first | (simp [ValidWbt, initWbt, calcNormal, calcBg, cn]; done) | grind [ValidWbt, initWbt, calcNormal, calcBg, cn] | (simp [ValidWbt, initWbt, calcNormal, calcBg, cn]; omega)
theorem reach_ok (depth : Nat) (ops : List WbtOp) : ValidWbt (runWbt (initWbt depth) ops) := run_ok ops _ (init_ok depth)
grind_pattern reach_ok => runWbt (initWbt depth) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWbt, initWbt, calcNormal, calcBg, cn]; done) | grind [ValidWbt, initWbt, calcNormal, calcBg, cn] | (simp [ValidWbt, initWbt, calcNormal, calcBg, cn]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [calcNormal, calcBg, cn])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> first | rfl | grind [calcNormal, calcBg, cn]))
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
  · rename_i s h
    simp only [stepWbt]; split
    · dsimp only; rw [h.2.1]; exact cm _ _
    · exact Nat.le_refl _
  · rename_i s h
    simp only [stepWbt]; split
    · dsimp only; rw [h.2.2.1]; have := cm s.maxDepth s.scaleStep; simp only [calcBg]; omega
    · exact Nat.le_refl _
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
  · grind [ValidWbt, stepWbt, calcNormal, calcBg, cn]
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
  · decide +kernel
