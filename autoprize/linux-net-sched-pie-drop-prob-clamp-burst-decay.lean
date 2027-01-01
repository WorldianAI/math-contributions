/-
  AutoPrize (autoprize.org), problem linux-net-sched-pie-drop-prob-clamp-burst-decay
  Accepted 2026-12-31, proof id 61153, first solver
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
theorem rb (k : Nat) (s : PieState) (d : Nat) (h : k * 15 ≥ s.burstAllow) : (repeatTimerUpdates s d k).burstAllow = 0 := by
  induction k generalizing s with
  | zero => show s.burstAllow = 0; omega
  | succ k ih => exact ih _ (by show k * 15 ≥ s.burstAllow - 15; omega)
--nohint rb


set_option maxHeartbeats 0 in
theorem step_ok (s : PieState) (op : PieOp) (h : ValidPie s) : ValidPie (stepPie s op) := by
  simp only [ValidPie] at h
  cases op <;> (try simp only [stepPie]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPie]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [maxProb, targetDelay, pieAlpha, pieBeta, clampProb]
  · omega
  · omega
  · omega
  · omega
  · grind [maxProb, targetDelay, pieAlpha, pieBeta, clampProb]
  · omega
  · omega
  · omega
  · omega
theorem run_ok (ops : List PieOp) : ∀ s, ValidPie s → ValidPie (runPie s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limit : Nat) : ValidPie (initPie limit) := by
  first | (simp [ValidPie, initPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]; done) | grind [ValidPie, initPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates] | (simp [ValidPie, initPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]; omega)
theorem reach_ok (limit : Nat) (ops : List PieOp) : ValidPie (runPie (initPie limit) ops) := run_ok ops _ (init_ok limit)
grind_pattern reach_ok => runPie (initPie limit) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPie, initPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]; done) | grind [ValidPie, initPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates] | (simp [ValidPie, initPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]; omega))
  · grind [ValidPie, stepPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]
  · grind [ValidPie, stepPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]
  · grind [ValidPie, stepPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]
  · (simp_all [maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, initPie, shouldEarlyDrop, stepPie, runPie, repeatTimerUpdates, ValidPie, pieWitness]; done)
  · rfl
  · rename_i h; exact rb _ _ _ h
  · grind [ValidPie, stepPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]
  · grind [ValidPie, stepPie, maxProb, tUpdate, maxBurst, targetDelay, pieAlpha, pieBeta, clampProb, shouldEarlyDrop, repeatTimerUpdates]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
