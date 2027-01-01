/-
  AutoPrize (autoprize.org), problem linux-net-tcp-vegas-delay-cwnd-law
  Accepted 2026-12-31, proof id 59996, first solver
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
--auto

set_option maxHeartbeats 0 in
theorem step_ok (s : VegasState) (op : VegasOp) (h : ValidVegas s) : ValidVegas (stepVegas s op) := by
  simp only [ValidVegas] at h
  cases op <;> (try simp only [stepVegas]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidVegas]); (repeat' apply And.intro)))
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · omega
  · omega
  · omega
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · omega
  · omega
  · omega
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · omega
  · omega
  · omega
  · omega
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · omega
  · omega
  · omega
  · omega
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · omega
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · omega
  · omega
  · omega
  · omega
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · omega
  · omega
  · omega
  · omega
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · omega
  · omega
  · omega
  · omega
  · grind [vegasDiff, ValidVegasCfg]
  · grind [vegasDiff, ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · omega
  · omega
  · omega
  · omega
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
  · omega
  · omega
  · omega
  · omega
  · grind [ValidVegasCfg]
  · grind [ValidVegasCfg]
theorem run_ok (ops : List VegasOp) : ∀ s, ValidVegas s → ValidVegas (runVegas s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; done) | grind [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg] | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; omega))
  · ((try simp only [stepVegas]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidVegas, stepVegas, vegasDiff, ValidVegasCfg, wVegasCfg])
  · grind [ValidVegas, stepVegas, vegasDiff, ValidVegasCfg, wVegasCfg]
  · (simp_all [vegasDiff, initVegas, stepVegas, runVegas, ValidVegasCfg, ValidVegas, wVegasCfg, wVegasOps]; done)
  · rename_i c b r1 r2 h1 h2
    simp only [vegasDiff]; split
    · exact Nat.le_refl _
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  · grind [ValidVegas, stepVegas, vegasDiff, ValidVegasCfg, wVegasCfg]
  · grind [ValidVegas, stepVegas, vegasDiff, ValidVegasCfg, wVegasCfg]
  · grind [ValidVegas, stepVegas, vegasDiff, ValidVegasCfg, wVegasCfg]
  · grind [ValidVegas, stepVegas, vegasDiff, ValidVegasCfg, wVegasCfg]
  · grind [ValidVegas, stepVegas, vegasDiff, ValidVegasCfg, wVegasCfg]
  · (simp_all [vegasDiff, initVegas, stepVegas, runVegas, ValidVegasCfg, ValidVegas, wVegasCfg, wVegasOps]; done)
  · (with_reducible apply run_ok; first | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; done) | grind [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg] | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; done) | grind [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg] | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; omega))
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; done) | grind [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg] | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; omega))
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; done) | grind [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg] | (simp [ValidVegas, initVegas, vegasDiff, ValidVegasCfg, wVegasCfg]; omega))
  · decide +kernel
  · decide +kernel
