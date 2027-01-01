/-
  AutoPrize (autoprize.org), problem linux-mm-readahead-async-ra-size-doubling-marker-random-shrink
  Accepted 2026-12-31, proof id 59918, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RaState) (op : RaOp) (h : ValidRa s) : ValidRa (stepRa s op) := by
  simp only [ValidRa] at h
  cases op <;> (try simp only [stepRa]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRa]); (repeat' apply And.intro) <;> first | omega | grind [ValidRa, markerPos, halfLookahead, nextRaSize] | grind (splits := 20) [ValidRa, Option.isSome, markerPos, halfLookahead, nextRaSize] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidRa, markerPos, halfLookahead, nextRaSize]) | ((skip) <;> grind [ValidRa, Option.isSome, markerPos, halfLookahead, nextRaSize]) | (simp_all [Option.isSome]; grind [markerPos, halfLookahead, nextRaSize]) | grind (splits := 25) (ematch := 10) [ValidRa, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, markerPos, halfLookahead, nextRaSize]))
theorem run_ok (ops : List RaOp) : ∀ s, ValidRa s → ValidRa (runRa s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRa, initRa, markerPos, halfLookahead, nextRaSize]; done) | grind [ValidRa, initRa, markerPos, halfLookahead, nextRaSize] | (simp [ValidRa, initRa, markerPos, halfLookahead, nextRaSize]; omega))
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · grind [ValidRa, stepRa, markerPos, halfLookahead, nextRaSize]
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · grind [ValidRa, stepRa, markerPos, halfLookahead, nextRaSize]
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · (simp_all [markerPos, halfLookahead, nextRaSize, initRa, stepRa, runRa, ValidRa, raWitnessTrace]; done)
  · grind [ValidRa, stepRa, markerPos, halfLookahead, nextRaSize]
  · grind [ValidRa, stepRa, markerPos, halfLookahead, nextRaSize]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
