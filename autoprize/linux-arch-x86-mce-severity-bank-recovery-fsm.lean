/-
  AutoPrize (autoprize.org), problem linux-arch-x86-mce-severity-bank-recovery-fsm
  Accepted 2026-12-30, proof id 59599, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize

theorem step_ok (s : MceState) (op : MceOp) (h : ValidMce s) : ValidMce (stepMce s op) := by
  simp only [ValidMce] at h
  cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMce]); (repeat' apply And.intro) <;> first | omega | grind [ValidMce, sevRank, maxSev, gradeBank] | grind (splits := 20) [ValidMce, Option.isSome, sevRank, maxSev, gradeBank, cases MceSeverity] | (simp_all; done) | ((cases hq0 : s.worstSev) <;> simp_all [Option.isSome] <;> grind [ValidMce, sevRank, maxSev, gradeBank, cases MceSeverity]) | ((cases hq0 : s.worstSev) <;> grind [ValidMce, Option.isSome, sevRank, maxSev, gradeBank, cases MceSeverity]) | (simp_all [Option.isSome]; grind [sevRank, maxSev, gradeBank]) | grind (splits := 25) (ematch := 10) [ValidMce, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sevRank, maxSev, gradeBank, cases MceSeverity]))
theorem run_ok (ops : List MceOp) : ∀ s, ValidMce s → ValidMce (runMce s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMce (initMce ) := by
  first | (simp [ValidMce, initMce, sevRank, maxSev, gradeBank]; done) | grind [ValidMce, initMce, sevRank, maxSev, gradeBank] | (simp [ValidMce, initMce, sevRank, maxSev, gradeBank]; omega)
theorem reach_ok  (ops : List MceOp) : ValidMce (runMce (initMce ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMce (initMce ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMce, initMce, sevRank, maxSev, gradeBank]; done) | grind [ValidMce, initMce, sevRank, maxSev, gradeBank] | (simp [ValidMce, initMce, sevRank, maxSev, gradeBank]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sevRank, maxSev, gradeBank])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [sevRank, maxSev, gradeBank]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sevRank, maxSev, gradeBank])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [sevRank, maxSev, gradeBank]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sevRank, maxSev, gradeBank])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [sevRank, maxSev, gradeBank]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sevRank, maxSev, gradeBank])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [sevRank, maxSev, gradeBank]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sevRank, maxSev, gradeBank])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [sevRank, maxSev, gradeBank]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [sevRank, maxSev, gradeBank])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMce]) <;> (repeat' split) <;> first | rfl | grind [sevRank, maxSev, gradeBank]))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runMce, sevRank, maxSev, gradeBank]
       | cons op t ih =>
         simp only [runMce] at *
         have h1 := ih (stepMce s op)
         cases op <;> simp only [stepMce] at * <;> (repeat' split at *) <;> first | omega | grind [ValidMce, sevRank, maxSev, gradeBank])
  · (simp_all [sevRank, maxSev, gradeBank, initMce, stepMce, runMce, ValidMce, mceWitnessTrace]; done)
  · (simp_all [sevRank, maxSev, gradeBank, initMce, stepMce, runMce, ValidMce, mceWitnessTrace]; done)
  · (simp_all [sevRank, maxSev, gradeBank, initMce, stepMce, runMce, ValidMce, mceWitnessTrace]; done)
  · (simp_all [sevRank, maxSev, gradeBank, initMce, stepMce, runMce, ValidMce, mceWitnessTrace]; done)
  · rename_i s b
    rcases s with ⟨a1, a2, w⟩
    rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
    cases a1 <;> cases a2 <;> cases w <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> simp [stepMce, gradeBank, maxSev, sevRank]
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
