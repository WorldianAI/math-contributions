/-
  AutoPrize (autoprize.org), problem linux-arch-x86-fpu-kernel-begin-lazy-restore
  Accepted 2026-12-30, proof id 59468, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : X86FpuState) (op : X86FpuOp) (h : ValidX86Fpu s) : ValidX86Fpu (stepX86Fpu s op) := by
  simp only [ValidX86Fpu] at h
  cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidX86Fpu]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidX86Fpu] | grind (splits := 20) [ValidX86Fpu, Option.isSome]))
theorem run_ok (ops : List X86FpuOp) : ∀ s, ValidX86Fpu s → ValidX86Fpu (runX86Fpu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidX86Fpu, initX86Fpu]; done) | grind [ValidX86Fpu, initX86Fpu] | (simp [ValidX86Fpu, initX86Fpu]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | rfl | grind []))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepX86Fpu]) <;> (repeat' split) <;> first | rfl | grind []))
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
  · (simp_all [initX86Fpu, stepX86Fpu, runX86Fpu, ValidX86Fpu, x86FpuWitnessTrace]; done)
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
