/-
  AutoPrize (autoprize.org), problem linux-drivers-char-random-crng-init-reseed-fsm
  Accepted 2026-12-30, proof id 59615, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--auto

theorem step_ok (s : CrngState) (op : CrngOp) (h : ValidCrng s) : ValidCrng (stepCrng s op) := by
  simp only [ValidCrng] at h
  cases op <;> (try simp only [stepCrng]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCrng]); (repeat' apply And.intro) <;> first | omega | grind [ValidCrng] | grind (splits := 20) [ValidCrng, Option.isSome] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidCrng]) | ((skip) <;> grind [ValidCrng, Option.isSome]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidCrng, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome]))
theorem run_ok (ops : List CrngOp) : ∀ s, ValidCrng s → ValidCrng (runCrng s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCrng (initCrng ) := by
  first | (simp [ValidCrng, initCrng]; done) | grind [ValidCrng, initCrng] | (simp [ValidCrng, initCrng]; omega)
theorem reach_ok  (ops : List CrngOp) : ValidCrng (runCrng (initCrng ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCrng (initCrng ) ops

theorem az3s (sz : CrngState) (op : CrngOp) (hv : ValidCrng sz) (h : True) : (True) ∧ (sz.crngInit ≤ (stepCrng sz op).crngInit) := by
  cases op <;> simp only [stepCrng, ValidCrng] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
theorem az3 (opsz : List CrngOp) : ∀ sz : CrngState, ValidCrng sz → (True) → sz.crngInit ≤ (runCrng sz opsz).crngInit := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCrng, ValidCrng] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az3s  sz op hv h
    have h2 := ih (stepCrng sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCrng] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az3s
--nohint az3
theorem az4s (sz : CrngState) (op : CrngOp) (hv : ValidCrng sz) (h : True) : (True) ∧ (sz.crngGeneration ≤ (stepCrng sz op).crngGeneration) := by
  cases op <;> simp only [stepCrng, ValidCrng] at * <;> (repeat' split) <;> first | (simp_all; done) | (simp_all; omega) | grind [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace] | (rename_i xx _; cases xx <;> simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done) | (rename_i xx _ _; cases xx <;> simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done) | (rename_i xx _ _ _; cases xx <;> simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
theorem az4 (opsz : List CrngOp) : ∀ sz : CrngState, ValidCrng sz → (True) → sz.crngGeneration ≤ (runCrng sz opsz).crngGeneration := by
  induction opsz with
  | nil => intro sz hv h; simp only [runCrng, ValidCrng] at *; first | (simp_all; done) | omega | grind
  | cons op opsz ih =>
    intro sz hv h
    have h1 := az4s  sz op hv h
    have h2 := ih (stepCrng sz op) (step_ok _ _ hv) h1.1
    have h3 := h1.2
    simp only [runCrng] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az4s
--nohint az4

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCrng, initCrng]; done) | grind [ValidCrng, initCrng] | (simp [ValidCrng, initCrng]; omega))
  · ((try simp only [stepCrng]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidCrng, stepCrng])
  · ((try simp only [stepCrng]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidCrng, stepCrng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCrng]
       | cons op t ih =>
         simp only [runCrng] at *
         have h1 := ih (stepCrng s op)
         cases op <;> simp only [stepCrng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCrng])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runCrng]
       | cons op t ih =>
         simp only [runCrng] at *
         have h1 := ih (stepCrng s op)
         cases op <;> simp only [stepCrng] at * <;> (repeat' split at *) <;> first | omega | grind [ValidCrng])
  · (simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
  · (simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
  · (simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
  · grind [ValidCrng, stepCrng]
  · grind [ValidCrng, stepCrng]
  · grind [ValidCrng, stepCrng]
  · grind [ValidCrng, stepCrng]
  · grind [ValidCrng, stepCrng]
  · (simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
  · (simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
  · (simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
  · (simp_all [initCrng, stepCrng, runCrng, ValidCrng, crngWitnessTrace]; done)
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
