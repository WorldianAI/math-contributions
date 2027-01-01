/-
  AutoPrize (autoprize.org), problem linux-rcu-boot-scheduler-active-phase-mono
  Accepted 2026-12-31, proof id 61152, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
set_option maxHeartbeats 0 in
theorem step_ok (s : RcuBootState) (op : RcuBootOp) (h : ValidRcuBoot s) : ValidRcuBoot (stepRcuBoot s op) := by
  simp only [ValidRcuBoot] at h
  cases op <;> (try simp only [stepRcuBoot]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRcuBoot]); (repeat' apply And.intro)))
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · grind []
theorem run_ok (ops : List RcuBootOp) : ∀ s, ValidRcuBoot s → ValidRcuBoot (runRcuBoot s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRcuBoot (initRcuBoot ) := by
  first | (simp [ValidRcuBoot, initRcuBoot, phaseRank, rejBoot]; done) | grind [ValidRcuBoot, initRcuBoot, phaseRank, rejBoot] | (simp [ValidRcuBoot, initRcuBoot, phaseRank, rejBoot]; omega)
theorem reach_ok  (ops : List RcuBootOp) : ValidRcuBoot (runRcuBoot (initRcuBoot ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRcuBoot (initRcuBoot ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRcuBoot, initRcuBoot, phaseRank, rejBoot]; done) | grind [ValidRcuBoot, initRcuBoot, phaseRank, rejBoot] | (simp [ValidRcuBoot, initRcuBoot, phaseRank, rejBoot]; omega))
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRcuBoot, phaseRank, rejBoot]
       | cons op t ih =>
         simp only [runRcuBoot] at *
         have h1 := ih (stepRcuBoot s op)
         cases op <;> simp only [stepRcuBoot] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRcuBoot, phaseRank, rejBoot])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runRcuBoot, phaseRank, rejBoot]
       | cons op t ih =>
         simp only [runRcuBoot] at *
         have h1 := ih (stepRcuBoot s op)
         cases op <;> simp only [stepRcuBoot] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRcuBoot, phaseRank, rejBoot])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runRcuBoot, phaseRank, rejBoot]
       | cons op t ih =>
         simp only [runRcuBoot] at *
         have h1 := ih (stepRcuBoot s op)
         cases op <;> simp only [stepRcuBoot] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRcuBoot, phaseRank, rejBoot])
  · (simp_all [phaseRank, initRcuBoot, rejBoot, stepRcuBoot, runRcuBoot, ValidRcuBoot, rcuBootWitness]; done)
  · (simp_all [phaseRank, initRcuBoot, rejBoot, stepRcuBoot, runRcuBoot, ValidRcuBoot, rcuBootWitness]; done)
  · (simp_all [phaseRank, initRcuBoot, rejBoot, stepRcuBoot, runRcuBoot, ValidRcuBoot, rcuBootWitness]; done)
  · (simp_all [phaseRank, initRcuBoot, rejBoot, stepRcuBoot, runRcuBoot, ValidRcuBoot, rcuBootWitness]; done)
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
  · decide +kernel
