/-
  AutoPrize (autoprize.org), problem linux-net-hw-addr-sync-refcnt-fsm
  Accepted 2026-12-31, proof id 59742, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : HwAddrState) (op : HwAddrOp) (h : ValidHwAddr s) : ValidHwAddr (stepHwAddr s op) := by
  simp only [ValidHwAddr] at h
  cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHwAddr]); (repeat' apply And.intro) <;> first | omega | grind [ValidHwAddr] | grind (splits := 20) [ValidHwAddr, Option.isSome, cases HwAddrPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidHwAddr, cases HwAddrPhase]) | ((cases hq0 : s.phase) <;> grind [ValidHwAddr, Option.isSome, cases HwAddrPhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidHwAddr, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases HwAddrPhase]))
theorem run_ok (ops : List HwAddrOp) : ∀ s, ValidHwAddr s → ValidHwAddr (runHwAddr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidHwAddr (initHwAddr cap) := by
  first | (simp [ValidHwAddr, initHwAddr]; done) | grind [ValidHwAddr, initHwAddr] | (simp [ValidHwAddr, initHwAddr]; omega)
theorem reach_ok (cap : Nat) (ops : List HwAddrOp) : ValidHwAddr (runHwAddr (initHwAddr cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runHwAddr (initHwAddr cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHwAddr, initHwAddr]; done) | grind [ValidHwAddr, initHwAddr] | (simp [ValidHwAddr, initHwAddr]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runHwAddr]
       | cons op t ih =>
         simp only [runHwAddr] at *
         have h1 := ih (stepHwAddr s op)
         cases op <;> simp only [stepHwAddr] at * <;> (repeat' split at *) <;> first | omega | grind [ValidHwAddr])
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (simp_all [initHwAddr, stepHwAddr, runHwAddr, ValidHwAddr, hwAddrWitnessOps]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHwAddr]) <;> (repeat' split) <;> first | rfl | grind []))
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
