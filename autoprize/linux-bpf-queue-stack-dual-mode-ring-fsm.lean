/-
  AutoPrize (autoprize.org), problem linux-bpf-queue-stack-dual-mode-ring-fsm
  Accepted 2026-12-30, proof id 59613, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem dl (l : List Nat) : (dropLast l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t <;> simp_all [dropLast]
theorem pl (m : QSMode) (l : List Nat) (v : Nat) (h : peekItem m l = some v) : (popItems m l).length + 1 = l.length := by
  cases m <;> cases l <;> simp_all [peekItem, popItems, dl]
theorem dla (l : List Nat) (x : Nat) : dropLast (l ++ [x]) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t <;> simp_all [dropLast]
--nohint dla

theorem step_ok (s : QSState) (op : QSOp) (h : ValidQS s) : ValidQS (stepQS s op) := by
  simp only [ValidQS] at h
  cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQS]); (repeat' apply And.intro) <;> first | omega | grind [ValidQS, dropLast, peekItem, popItems, dl, pl] | grind (splits := 20) [ValidQS, Option.isSome, dropLast, peekItem, popItems, dl, pl, cases QSMode] | (simp_all; done) | ((cases hq0 : s.mode <;> cases hq1 : s.lastOut) <;> simp_all [Option.isSome] <;> grind [ValidQS, dropLast, peekItem, popItems, dl, pl, cases QSMode]) | ((cases hq0 : s.mode <;> cases hq1 : s.lastOut) <;> grind [ValidQS, Option.isSome, dropLast, peekItem, popItems, dl, pl, cases QSMode]) | (simp_all [Option.isSome]; grind [dropLast, peekItem, popItems, dl, pl]) | grind (splits := 25) (ematch := 10) [ValidQS, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, dropLast, peekItem, popItems, dl, pl, cases QSMode]))
theorem run_ok (ops : List QSOp) : ∀ s, ValidQS s → ValidQS (runQS s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mode : QSMode) (cap : Nat) : ValidQS (initQS mode cap) := by
  first | (simp [ValidQS, initQS, dropLast, peekItem, popItems, dl, pl]; done) | grind [ValidQS, initQS, dropLast, peekItem, popItems, dl, pl] | (simp [ValidQS, initQS, dropLast, peekItem, popItems, dl, pl]; omega)
theorem reach_ok (mode : QSMode) (cap : Nat) (ops : List QSOp) : ValidQS (runQS (initQS mode cap) ops) := run_ok ops _ (init_ok mode cap)
grind_pattern reach_ok => runQS (initQS mode cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQS, initQS, dropLast, peekItem, popItems, dl, pl]; done) | grind [ValidQS, initQS, dropLast, peekItem, popItems, dl, pl] | (simp [ValidQS, initQS, dropLast, peekItem, popItems, dl, pl]; omega))
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · rename_i s x xs h1 h2
    simp [stepQS, h1, h2, peekItem, popItems, dla]
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · (simp_all [dropLast, peekItem, popItems, initQS, stepQS, runQS, ValidQS, qsWitnessOps, dl, pl]; done)
  · grind [ValidQS, stepQS, dropLast, peekItem, popItems, dl, pl]
  · grind [ValidQS, stepQS, dropLast, peekItem, popItems, dl, pl]
  · grind [ValidQS, stepQS, dropLast, peekItem, popItems, dl, pl]
  · grind [ValidQS, stepQS, dropLast, peekItem, popItems, dl, pl]
  · grind [ValidQS, stepQS, dropLast, peekItem, popItems, dl, pl]
  · grind [ValidQS, stepQS, dropLast, peekItem, popItems, dl, pl]
  · rename_i s h
    have : ∃ v, peekItem s.mode s.items = some v := by
      cases hm : s.mode <;> cases hi : s.items <;> simp_all [peekItem, List.getLast?_cons]
    obtain ⟨v, hv⟩ := this
    simp [stepQS, hv]
  · grind [ValidQS, stepQS, dropLast, peekItem, popItems, dl, pl]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [dropLast, peekItem, popItems, dl, pl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | rfl | grind [dropLast, peekItem, popItems, dl, pl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [dropLast, peekItem, popItems, dl, pl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | rfl | grind [dropLast, peekItem, popItems, dl, pl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [dropLast, peekItem, popItems, dl, pl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | rfl | grind [dropLast, peekItem, popItems, dl, pl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [dropLast, peekItem, popItems, dl, pl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | rfl | grind [dropLast, peekItem, popItems, dl, pl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [dropLast, peekItem, popItems, dl, pl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | rfl | grind [dropLast, peekItem, popItems, dl, pl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [dropLast, peekItem, popItems, dl, pl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQS]) <;> (repeat' split) <;> first | rfl | grind [dropLast, peekItem, popItems, dl, pl]))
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
  · decide +kernel
