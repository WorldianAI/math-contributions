/-
  AutoPrize (autoprize.org), problem linux-security-ima-pcr-log-attestation-chain
  Accepted 2026-12-31, proof id 59698, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem foldPcr_app (l : List Nat) (x : Nat) : ∀ h, foldPcr h (l ++ [x]) = pcrExtend (foldPcr h l) x := by
  induction l <;> simp_all [foldPcr]
theorem pre_refl (l m : List Nat) : isPrefixOf l (l ++ m) = true := by
  induction l <;> simp_all [isPrefixOf]
theorem log_app (ops : List ImaOp) : ∀ s, ∃ m, (runIma s ops).log = s.log ++ m := by
  induction ops with
  | nil => intro s; exact ⟨[], by simp [runIma]⟩
  | cons a t ih =>
    intro s
    obtain ⟨m, hm⟩ := ih (stepIma s a)
    have h1 : ∃ k, (stepIma s a).log = s.log ++ k := by
      cases a <;> simp only [stepIma] <;> (repeat' split) <;> first | exact ⟨_, rfl⟩ | exact ⟨[], (List.append_nil _).symm⟩
    obtain ⟨k, hk⟩ := h1
    exact ⟨k ++ m, by simp only [runIma]; rw [hm, hk, List.append_assoc]⟩
--nohint pre_refl
--nohint log_app

theorem step_ok (s : ImaState) (op : ImaOp) (h : ValidIma s) : ValidIma (stepIma s op) := by
  simp only [ValidIma] at h
  cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIma]); (repeat' apply And.intro) <;> first | omega | grind [ValidIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app] | grind (splits := 20) [ValidIma, Option.isSome, pcrExtend, foldPcr, isPrefixOf, foldPcr_app] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]) | ((skip) <;> grind [ValidIma, Option.isSome, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]) | (simp_all [Option.isSome]; grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app]) | grind (splits := 25) (ematch := 10) [ValidIma, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]))
theorem run_ok (ops : List ImaOp) : ∀ s, ValidIma s → ValidIma (runIma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIma (initIma ) := by
  first | (simp [ValidIma, initIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]; done) | grind [ValidIma, initIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app] | (simp [ValidIma, initIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]; omega)
theorem reach_ok  (ops : List ImaOp) : ValidIma (runIma (initIma ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIma (initIma ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIma, initIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]; done) | grind [ValidIma, initIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app] | (simp [ValidIma, initIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | rfl | grind [pcrExtend, foldPcr, isPrefixOf, foldPcr_app]))
  · rename_i s ops
    obtain ⟨m, hm⟩ := log_app ops s
    rw [hm]; exact pre_refl _ _
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app]
       | cons op t ih =>
         simp only [runIma] at *
         have h1 := ih (stepIma s op)
         cases op <;> simp only [stepIma] at * <;> (repeat' split at *) <;> first | omega | grind [ValidIma, pcrExtend, foldPcr, isPrefixOf, foldPcr_app])
  · rfl
  · rfl
  · rfl
  · (simp_all [pcrExtend, foldPcr, isPrefixOf, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, foldPcr_app]; done)
  · (simp_all [pcrExtend, foldPcr, isPrefixOf, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, foldPcr_app]; done)
  · (simp_all [pcrExtend, foldPcr, isPrefixOf, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, foldPcr_app]; done)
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
