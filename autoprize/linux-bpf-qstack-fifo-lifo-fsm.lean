/-
  AutoPrize (autoprize.org), problem linux-bpf-qstack-fifo-lifo-fsm
  Accepted 2026-12-30, proof id 59608, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem ne (l : List Nat) (h : ¬l = []) : 1 ≤ l.length := by cases l <;> simp_all

theorem step_ok (s : QStackState) (op : QStackOp) (h : ValidQStack s) : ValidQStack (stepQStack s op) := by
  simp only [ValidQStack] at h
  cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidQStack]); (repeat' apply And.intro) <;> first | omega | grind [ValidQStack, qstackMaxCap, ne] | grind (splits := 20) [ValidQStack, Option.isSome, qstackMaxCap, ne, cases MapMode] | (simp_all; done) | ((cases hq0 : s.mode <;> cases hq1 : s.lastOut) <;> simp_all [Option.isSome] <;> grind [ValidQStack, qstackMaxCap, ne, cases MapMode]) | ((cases hq0 : s.mode <;> cases hq1 : s.lastOut) <;> grind [ValidQStack, Option.isSome, qstackMaxCap, ne, cases MapMode]) | (simp_all [Option.isSome]; grind [qstackMaxCap, ne]) | grind (splits := 25) (ematch := 10) [ValidQStack, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, qstackMaxCap, ne, cases MapMode]))
theorem run_ok (ops : List QStackOp) : ∀ s, ValidQStack s → ValidQStack (runQStack s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mode : MapMode) (cap : Nat) : ValidQStack (initQStack mode cap) := by
  first | (simp [ValidQStack, initQStack, qstackMaxCap, ne]; done) | grind [ValidQStack, initQStack, qstackMaxCap, ne] | (simp [ValidQStack, initQStack, qstackMaxCap, ne]; omega)
theorem reach_ok (mode : MapMode) (cap : Nat) (ops : List QStackOp) : ValidQStack (runQStack (initQStack mode cap) ops) := run_ok ops _ (init_ok mode cap)
grind_pattern reach_ok => runQStack (initQStack mode cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidQStack, initQStack, qstackMaxCap, ne]; done) | grind [ValidQStack, initQStack, qstackMaxCap, ne] | (simp [ValidQStack, initQStack, qstackMaxCap, ne]; omega))
  · grind [ValidQStack, stepQStack, qstackMaxCap, ne]
  · grind [ValidQStack, stepQStack, qstackMaxCap, ne]
  · grind [ValidQStack, stepQStack, qstackMaxCap, ne]
  · grind [ValidQStack, stepQStack, qstackMaxCap, ne]
  · grind [ValidQStack, stepQStack, qstackMaxCap, ne]
  · grind [ValidQStack, stepQStack, qstackMaxCap, ne]
  · grind [ValidQStack, stepQStack, qstackMaxCap, ne]
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidQStack, stepQStack, Option.isSome, qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne, cases MapMode]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidQStack, stepQStack, Option.isSome, qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne, cases MapMode]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidQStack, stepQStack, Option.isSome, qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne, cases MapMode]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidQStack, stepQStack, Option.isSome, qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne, cases MapMode]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidQStack, stepQStack, Option.isSome, qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne, cases MapMode]
  · grind (splits := 25) (ematch := 12) (gen := 12) [ValidQStack, stepQStack, Option.isSome, qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne, cases MapMode]
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (simp_all [qstackMaxCap, initQStack, stepQStack, runQStack, ValidQStack, qstackWitnessOps, ne]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qstackMaxCap, ne])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | rfl | grind [qstackMaxCap, ne]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qstackMaxCap, ne])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | rfl | grind [qstackMaxCap, ne]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qstackMaxCap, ne])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | rfl | grind [qstackMaxCap, ne]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qstackMaxCap, ne])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | rfl | grind [qstackMaxCap, ne]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [qstackMaxCap, ne])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepQStack]) <;> (repeat' split) <;> first | rfl | grind [qstackMaxCap, ne]))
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
