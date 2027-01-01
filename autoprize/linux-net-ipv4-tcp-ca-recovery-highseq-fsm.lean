/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-tcp-ca-recovery-highseq-fsm
  Accepted 2026-12-31, proof id 61166, first solver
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
theorem step_ok (s : TcpRecState) (op : TcpRecOp) (h : ValidTcpRec s) : ValidTcpRec (stepTcpRec s op) := by
  simp only [ValidTcpRec] at h
  cases op <;> (try simp only [stepTcpRec]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTcpRec]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · grind [inActiveRecovery]
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · grind [inActiveRecovery]
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · grind [inActiveRecovery]
  · grind []
  · omega
  · omega
  · omega
  · grind [inActiveRecovery]
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · grind [inActiveRecovery]
  · omega
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · omega
  · omega
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · omega
  · omega
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · omega
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · omega
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
  · grind [inActiveRecovery]
theorem run_ok (ops : List TcpRecOp) : ∀ s, ValidTcpRec s → ValidTcpRec (runTcpRec s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTcpRec (initTcpRec ) := by
  first | (simp [ValidTcpRec, initTcpRec, inActiveRecovery]; done) | grind [ValidTcpRec, initTcpRec, inActiveRecovery] | (simp [ValidTcpRec, initTcpRec, inActiveRecovery]; omega)
theorem reach_ok  (ops : List TcpRecOp) : ValidTcpRec (runTcpRec (initTcpRec ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTcpRec (initTcpRec ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTcpRec, initTcpRec, inActiveRecovery]; done) | grind [ValidTcpRec, initTcpRec, inActiveRecovery] | (simp [ValidTcpRec, initTcpRec, inActiveRecovery]; omega))
  · grind [ValidTcpRec, stepTcpRec, inActiveRecovery]
  · grind [ValidTcpRec, stepTcpRec, inActiveRecovery]
  · grind [ValidTcpRec, stepTcpRec, inActiveRecovery]
  · grind [ValidTcpRec, stepTcpRec, inActiveRecovery]
  · grind [ValidTcpRec, stepTcpRec, inActiveRecovery]
  · grind [ValidTcpRec, stepTcpRec, inActiveRecovery]
  · ((try simp only [stepTcpRec]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTcpRec, stepTcpRec, inActiveRecovery])
  · ((try simp only [stepTcpRec]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTcpRec, stepTcpRec, inActiveRecovery])
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
