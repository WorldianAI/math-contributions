/-
  AutoPrize (autoprize.org), problem linux-bpf-netns-link-attach-fsm
  Accepted 2026-12-31, proof id 59633, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : NetnsBpfState) (op : NetnsBpfOp) (h : ValidNetnsBpf s) : ValidNetnsBpf (stepNetnsBpf s op) := by
  simp only [ValidNetnsBpf] at h
  cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNetnsBpf]); (repeat' apply And.intro) <;> first | omega | grind [ValidNetnsBpf] | grind (splits := 20) [ValidNetnsBpf, Option.isSome, cases NetnsBpfPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidNetnsBpf, cases NetnsBpfPhase]) | ((cases hq0 : s.phase) <;> grind [ValidNetnsBpf, Option.isSome, cases NetnsBpfPhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidNetnsBpf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases NetnsBpfPhase]))
theorem run_ok (ops : List NetnsBpfOp) : ∀ s, ValidNetnsBpf s → ValidNetnsBpf (runNetnsBpf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidNetnsBpf (initNetnsBpf cap) := by
  first | (simp [ValidNetnsBpf, initNetnsBpf]; done) | grind [ValidNetnsBpf, initNetnsBpf] | (simp [ValidNetnsBpf, initNetnsBpf]; omega)
theorem reach_ok (cap : Nat) (ops : List NetnsBpfOp) : ValidNetnsBpf (runNetnsBpf (initNetnsBpf cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runNetnsBpf (initNetnsBpf cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNetnsBpf, initNetnsBpf]; done) | grind [ValidNetnsBpf, initNetnsBpf] | (simp [ValidNetnsBpf, initNetnsBpf]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runNetnsBpf]
       | cons op t ih =>
         simp only [runNetnsBpf] at *
         have h1 := ih (stepNetnsBpf s op)
         cases op <;> simp only [stepNetnsBpf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidNetnsBpf])
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · grind [ValidNetnsBpf, stepNetnsBpf]
  · grind [ValidNetnsBpf, stepNetnsBpf]
  · grind [ValidNetnsBpf, stepNetnsBpf]
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (simp_all [initNetnsBpf, stepNetnsBpf, runNetnsBpf, ValidNetnsBpf, netnsBpfWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> first | rfl | grind []))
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
