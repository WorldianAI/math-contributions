/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-tcp-prr-delivered-out-ssthresh-floor
  Accepted 2026-12-31, proof id 61162, first solver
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
theorem pt (d a p : Nat) (h : a ≤ p) (g : 2 ≤ p) : prrTarget d a p ≤ d := by
  have : d * a ≤ d * p := Nat.mul_le_mul_left d h
  refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_); rw [Nat.mul_succ, Nat.mul_comm p d]; omega
theorem mx (a b : Nat) : Nat.max a b = max a b := rfl
theorem mi (a b : Nat) : Nat.min a b = min a b := rfl
theorem step_ok (s : TcpPrrState) (o : TcpPrrOp) (h : ValidTcpPrr s) : ValidTcpPrr (stepTcpPrr s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; simp only [minSsthresh] at h1 h2
  cases o with
  | enterRecovery a b =>
    simp only [stepTcpPrr]; split
    · exact h
    · refine ⟨?_, ?_, ?_, h4, rfl, rfl, Nat.zero_le _⟩ <;> simp only [mx, mi, minSsthresh] <;> omega
  | exitRecovery =>
    simp only [stepTcpPrr]; split
    · exact h
    · exact ⟨h1, h2, h3, by dsimp only; omega, h5, h6, h7⟩
  | caGrow d =>
    simp only [stepTcpPrr]; split
    · exact h
    · exact ⟨h1, h2, h3, by dsimp only; omega, h5, h6, h7⟩
  | onAck a b =>
    simp only [stepTcpPrr]; split
    · exact h
    · have T := pt (s.prrDelivered + a) s.ssthresh s.priorCwnd h3 h1; split
      · refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
      · refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩ <;> simp only [mx, mi] <;> omega
--nohint pt
--nohint mx
--nohint mi



theorem run_ok (ops : List TcpPrrOp) : ∀ s, ValidTcpPrr s → ValidTcpPrr (runTcpPrr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initCwnd initSsthresh : Nat) : ValidTcpPrr (initTcpPrr initCwnd initSsthresh) := by
  first | (simp [ValidTcpPrr, initTcpPrr, minSsthresh, prrTarget]; done) | grind [ValidTcpPrr, initTcpPrr, minSsthresh, prrTarget] | (simp [ValidTcpPrr, initTcpPrr, minSsthresh, prrTarget]; omega)
theorem reach_ok (initCwnd initSsthresh : Nat) (ops : List TcpPrrOp) : ValidTcpPrr (runTcpPrr (initTcpPrr initCwnd initSsthresh) ops) := run_ok ops _ (init_ok initCwnd initSsthresh)
grind_pattern reach_ok => runTcpPrr (initTcpPrr initCwnd initSsthresh) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTcpPrr, initTcpPrr, minSsthresh, prrTarget]; done) | grind [ValidTcpPrr, initTcpPrr, minSsthresh, prrTarget] | (simp [ValidTcpPrr, initTcpPrr, minSsthresh, prrTarget]; omega))
  · (simp_all [minSsthresh, prrTarget, initTcpPrr, stepTcpPrr, runTcpPrr, ValidTcpPrr, tcpPrrWitness]; done)
  · grind [ValidTcpPrr, stepTcpPrr, minSsthresh, prrTarget]
  · rename_i s a b h r z; have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; have T := pt (s.prrDelivered + a) s.ssthresh s.priorCwnd h3 h1
    simp only [stepTcpPrr, r, Bool.not_true, Bool.false_eq_true, if_false, if_pos z, mx]; omega
  · grind [ValidTcpPrr, stepTcpPrr, minSsthresh, prrTarget]
  · grind [ValidTcpPrr, stepTcpPrr, minSsthresh, prrTarget]
  · grind [ValidTcpPrr, stepTcpPrr, minSsthresh, prrTarget]
  · grind [ValidTcpPrr, stepTcpPrr, minSsthresh, prrTarget]
  · grind [ValidTcpPrr, stepTcpPrr, minSsthresh, prrTarget]
  · (simp_all [minSsthresh, prrTarget, initTcpPrr, stepTcpPrr, runTcpPrr, ValidTcpPrr, tcpPrrWitness]; done)
  · (simp_all [minSsthresh, prrTarget, initTcpPrr, stepTcpPrr, runTcpPrr, ValidTcpPrr, tcpPrrWitness]; done)
  · (simp_all [minSsthresh, prrTarget, initTcpPrr, stepTcpPrr, runTcpPrr, ValidTcpPrr, tcpPrrWitness]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
