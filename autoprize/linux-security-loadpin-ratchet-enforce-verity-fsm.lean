/-
  AutoPrize (autoprize.org), problem linux-security-loadpin-ratchet-enforce-verity-fsm
  Accepted 2026-12-31, proof id 59708, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fz1 (s : LoadPinState) (op : LoadPinOp) (h : s.enforce = true) : (fun s : LoadPinState => s.enforce = true) (stepLoadPin s op) := by
  cases op <;> simp only [stepLoadPin] <;> (repeat' split) <;> first | exact h | (simp_all; done) | grind [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]
theorem fzr (ops : List LoadPinOp) : ∀ s : LoadPinState, (s.enforce = true) → (fun s : LoadPinState => s.enforce = true) (runLoadPin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (fz1 s a h)
--nohint fz1
--nohint fzr

theorem step_ok (s : LoadPinState) (op : LoadPinOp) (h : ValidLoadPin s) : ValidLoadPin (stepLoadPin s op) := by
  simp only [ValidLoadPin] at h
  cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLoadPin]); (repeat' apply And.intro) <;> first | omega | grind [ValidLoadPin, isVerityTrusted] | grind (splits := 20) [ValidLoadPin, Option.isSome, isVerityTrusted] | (simp_all; done) | ((cases hq0 : s.pinnedRoot) <;> simp_all [Option.isSome] <;> grind [ValidLoadPin, isVerityTrusted]) | ((cases hq0 : s.pinnedRoot) <;> grind [ValidLoadPin, Option.isSome, isVerityTrusted]) | (simp_all [Option.isSome]; grind [isVerityTrusted]) | grind (splits := 25) (ematch := 10) [ValidLoadPin, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, isVerityTrusted]))
theorem run_ok (ops : List LoadPinOp) : ∀ s, ValidLoadPin s → ValidLoadPin (runLoadPin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (enforce : Bool) : ValidLoadPin (initLoadPin enforce) := by
  first | (simp [ValidLoadPin, initLoadPin, isVerityTrusted]; done) | grind [ValidLoadPin, initLoadPin, isVerityTrusted] | (simp [ValidLoadPin, initLoadPin, isVerityTrusted]; omega)
theorem reach_ok (enforce : Bool) (ops : List LoadPinOp) : ValidLoadPin (runLoadPin (initLoadPin enforce) ops) := run_ok ops _ (init_ok enforce)
grind_pattern reach_ok => runLoadPin (initLoadPin enforce) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLoadPin, initLoadPin, isVerityTrusted]; done) | grind [ValidLoadPin, initLoadPin, isVerityTrusted] | (simp [ValidLoadPin, initLoadPin, isVerityTrusted]; omega))
  · (rename_i s x ops h h2; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runLoadPin]; done)
       | cons op t ih =>
         simp only [runLoadPin] at *
         apply ih <;> (cases op <;> (try simp only [stepLoadPin]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidLoadPin, Option.isSome, isVerityTrusted]))
  · exact fzr _ _ ‹_›
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · (simp_all [isVerityTrusted, initLoadPin, stepLoadPin, runLoadPin, ValidLoadPin, loadPinWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
