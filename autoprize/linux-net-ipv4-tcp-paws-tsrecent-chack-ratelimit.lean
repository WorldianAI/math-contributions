/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-tcp-paws-tsrecent-chack-ratelimit
  Accepted 2026-12-31, proof id 61151, first solver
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
theorem step_ok (s : TcpPawsState) (op : TcpPawsOp) (h : ValidTcpPaws s) : ValidTcpPaws (stepTcpPaws s op) := by
  simp only [ValidTcpPaws] at h
  cases op <;> (try simp only [stepTcpPaws]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTcpPaws]); (repeat' apply And.intro)))
  · grind [trySendChallengeAck, pawsActive]
  · grind [trySendChallengeAck, pawsActive]
  · grind [trySendChallengeAck, pawsActive]
  · grind [trySendChallengeAck, pawsActive]
  · grind [trySendChallengeAck, pawsActive]
  · grind [trySendChallengeAck, pawsActive]
  · grind [trySendChallengeAck, pawsActive]
  · grind [trySendChallengeAck, pawsActive]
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
  · omega
  · omega
  · grind [trySendChallengeAck]
  · grind [trySendChallengeAck]
  · grind [trySendChallengeAck]
  · grind [trySendChallengeAck]
  · grind [trySendChallengeAck]
  · grind [trySendChallengeAck]
  · grind [trySendChallengeAck]
  · grind [trySendChallengeAck]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
theorem run_ok (ops : List TcpPawsOp) : ∀ s, ValidTcpPaws s → ValidTcpPaws (runTcpPaws s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (idleLimit chackLimit rcvWnd : Nat) : ValidTcpPaws (initTcpPaws idleLimit chackLimit rcvWnd) := by
  first | (simp [ValidTcpPaws, initTcpPaws, trySendChallengeAck, pawsActive]; done) | grind [ValidTcpPaws, initTcpPaws, trySendChallengeAck, pawsActive] | (simp [ValidTcpPaws, initTcpPaws, trySendChallengeAck, pawsActive]; omega)
theorem reach_ok (idleLimit chackLimit rcvWnd : Nat) (ops : List TcpPawsOp) : ValidTcpPaws (runTcpPaws (initTcpPaws idleLimit chackLimit rcvWnd) ops) := run_ok ops _ (init_ok idleLimit chackLimit rcvWnd)
grind_pattern reach_ok => runTcpPaws (initTcpPaws idleLimit chackLimit rcvWnd) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTcpPaws, initTcpPaws, trySendChallengeAck, pawsActive]; done) | grind [ValidTcpPaws, initTcpPaws, trySendChallengeAck, pawsActive] | (simp [ValidTcpPaws, initTcpPaws, trySendChallengeAck, pawsActive]; omega))
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · ((try simp only [stepTcpPaws]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive])
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · grind [ValidTcpPaws, stepTcpPaws, trySendChallengeAck, pawsActive]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
