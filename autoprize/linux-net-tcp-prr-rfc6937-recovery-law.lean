/-
  AutoPrize (autoprize.org), problem linux-net-tcp-prr-rfc6937-recovery-law
  Accepted 2026-12-31, proof id 59998, first solver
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
theorem pa (d sst p : Nat) (h : 1 ≤ p) (h2 : sst ≤ p) : prrTarget d sst p ≤ d := by
  simp only [prrTarget]; split
  · omega
  · refine Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul ?_)
    have a := Nat.mul_le_mul_left d h2; rw [Nat.mul_succ, Nat.mul_comm p d]; omega
theorem pb (d1 d2 sst p : Nat) (h : d1 ≤ d2) : prrTarget d1 sst p ≤ prrTarget d2 sst p := by
  simp only [prrTarget]; split
  · omega
  · exact Nat.div_le_div_right (by have := Nat.mul_le_mul_right sst h; omega)


set_option maxHeartbeats 0 in
theorem step_ok (s : PrrState) (op : PrrOp) (h : ValidPrr s) : ValidPrr (stepPrr s op) := by
  simp only [ValidPrr] at h
  cases op <;> (try simp only [stepPrr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPrr]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · grind [prrTarget, pa, pb]
  · grind [prrTarget, pa, pb]
  · omega
  · omega
  · omega
  · grind [prrTarget, pa, pb]
  · grind [prrTarget, pa, pb]
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · grind []
  · grind []
theorem run_ok (ops : List PrrOp) : ∀ s, ValidPrr s → ValidPrr (runPrr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initCwnd initSsthresh : Nat) : ValidPrr (initPrr initCwnd initSsthresh) := by
  first | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; done) | grind [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb] | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; omega)
theorem reach_ok (initCwnd initSsthresh : Nat) (ops : List PrrOp) : ValidPrr (runPrr (initPrr initCwnd initSsthresh) ops) := run_ok ops _ (init_ok initCwnd initSsthresh)
grind_pattern reach_ok => runPrr (initPrr initCwnd initSsthresh) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; done) | grind [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb] | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; omega))
  · grind [ValidPrr, stepPrr, TCP_MIN_CWND, prrTarget, pa, pb]
  · grind [ValidPrr, stepPrr, TCP_MIN_CWND, prrTarget, pa, pb]
  · exact pb _ _ _ _ (by assumption)
  · grind [ValidPrr, stepPrr, TCP_MIN_CWND, prrTarget, pa, pb]
  · (simp_all [TCP_MIN_CWND, prrTarget, initPrr, stepPrr, runPrr, ValidPrr, wPrrOps, pa, pb]; done)
  · (simp_all [TCP_MIN_CWND, prrTarget, initPrr, stepPrr, runPrr, ValidPrr, wPrrOps, pa, pb]; done)
  · (simp_all [TCP_MIN_CWND, prrTarget, initPrr, stepPrr, runPrr, ValidPrr, wPrrOps, pa, pb]; done)
  · (simp_all [TCP_MIN_CWND, prrTarget, initPrr, stepPrr, runPrr, ValidPrr, wPrrOps, pa, pb]; done)
  · (simp_all [TCP_MIN_CWND, prrTarget, initPrr, stepPrr, runPrr, ValidPrr, wPrrOps, pa, pb]; done)
  · (with_reducible apply run_ok; first | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; done) | grind [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb] | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; done) | grind [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb] | (simp [ValidPrr, initPrr, TCP_MIN_CWND, prrTarget, pa, pb]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
