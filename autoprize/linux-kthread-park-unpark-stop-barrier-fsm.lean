/-
  AutoPrize (autoprize.org), problem linux-kthread-park-unpark-stop-barrier-fsm
  Accepted 2026-12-31, proof id 59650, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem fz1 (s : KthreadState) (op : KthreadOp) (h : s.phase = .stopped) : (fun s : KthreadState => s.phase = .stopped) (stepKthread s op) := by
  cases op <;> simp only [stepKthread] <;> (repeat' split) <;> first | exact h | (simp_all; done) | (rename_i xx _; cases xx <;> simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done) | grind [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]
theorem fzr (ops : List KthreadOp) : ∀ s : KthreadState, (s.phase = .stopped) → (fun s : KthreadState => s.phase = .stopped) (runKthread s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (fz1 s a h)
--nohint fz1
--nohint fzr

theorem step_ok (s : KthreadState) (op : KthreadOp) (h : ValidKthread s) : ValidKthread (stepKthread s op) := by
  simp only [ValidKthread] at h
  cases op <;> (try simp only [stepKthread]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKthread]); (repeat' apply And.intro) <;> first | omega | grind [ValidKthread] | grind (splits := 20) [ValidKthread, Option.isSome, cases KthreadPhase] | (simp_all; done) | ((cases hq0 : s.phase) <;> simp_all [Option.isSome] <;> grind [ValidKthread, cases KthreadPhase]) | ((cases hq0 : s.phase) <;> grind [ValidKthread, Option.isSome, cases KthreadPhase]) | (simp_all [Option.isSome]; grind []) | grind (splits := 25) (ematch := 10) [ValidKthread, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, cases KthreadPhase]))
theorem run_ok (ops : List KthreadOp) : ∀ s, ValidKthread s → ValidKthread (runKthread s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKthread (initKthread ) := by
  first | (simp [ValidKthread, initKthread]; done) | grind [ValidKthread, initKthread] | (simp [ValidKthread, initKthread]; omega)
theorem reach_ok  (ops : List KthreadOp) : ValidKthread (runKthread (initKthread ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKthread (initKthread ) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKthread, initKthread]; done) | grind [ValidKthread, initKthread] | (simp [ValidKthread, initKthread]; omega))
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (simp_all [initKthread, stepKthread, runKthread, ValidKthread, kthreadWitnessTrace]; done)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runKthread]
       | cons op t ih =>
         simp only [runKthread] at *
         have h1 := ih (stepKthread s op)
         cases op <;> simp only [stepKthread] at * <;> (repeat' split at *) <;> first | omega | grind [ValidKthread])
  · rename_i s ops hv hp
    have h1 := fzr ops s hp
    have h2 := run_ok ops s hv
    grind [ValidKthread]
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
