/-
  AutoPrize (autoprize.org), problem linux-drivers-acpi-osl-global-lock-cas-fsm
  Accepted 2026-12-31, proof id 59967, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
--w152
theorem step_ok (s : GlkState) (op : GlkOp) (h : ValidGlk s) : ValidGlk (stepGlk s op) := by
  obtain ⟨o, b, p, ow, bw, _, _, _, _, _, _, _, _, _⟩ := s
  cases o <;> cases b <;> cases p <;> cases ow <;> cases bw <;> simp [ValidGlk, glkWord] at h <;> cases op <;> simp [stepGlk, ValidGlk, glkAcquireCas, glkReleaseCas, glkWord] <;> omega
--nohint step_ok


theorem run_ok (ops : List GlkOp) : ∀ s, ValidGlk s → ValidGlk (runGlk s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidGlk (initGlk ) := by
  first | (simp [ValidGlk, initGlk, glkWord, glkAcquireCas, glkReleaseCas]; done) | grind [ValidGlk, initGlk, glkWord, glkAcquireCas, glkReleaseCas] | (simp [ValidGlk, initGlk, glkWord, glkAcquireCas, glkReleaseCas]; omega)
theorem reach_ok  (ops : List GlkOp) : ValidGlk (runGlk (initGlk ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runGlk (initGlk ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGlk, initGlk, glkWord, glkAcquireCas, glkReleaseCas]; done) | grind [ValidGlk, initGlk, glkWord, glkAcquireCas, glkReleaseCas] | (simp [ValidGlk, initGlk, glkWord, glkAcquireCas, glkReleaseCas]; omega))
  · rfl
  · rfl
  · decide +kernel
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
  · (simp_all [glkWord, glkAcquireCas, glkReleaseCas, initGlk, stepGlk, runGlk, ValidGlk, glkWitnessTrace]; done)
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
