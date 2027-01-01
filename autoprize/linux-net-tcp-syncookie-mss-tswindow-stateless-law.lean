/-
  AutoPrize (autoprize.org), problem linux-net-tcp-syncookie-mss-tswindow-stateless-law
  Accepted 2026-12-31, proof id 61350, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sq0 (s : SynServer) (o : Option Nat) (g : Nat → SynServer) (h : ∀ m, (g m).synQueueLen = s.synQueueLen) : (match o with | none => s | some m => g m).synQueueLen = s.synQueueLen := by
  cases o
  · rfl
  · exact h _
theorem sq (h1 h2 : Tuple4 → Nat → Nat) (s : SynServer) (x : SynOp) : (stepServer h1 h2 s x).synQueueLen = s.synQueueLen := by
  have G : ∀ V : (Tuple4 → Nat → Nat) → (Tuple4 → Nat → Nat) → Tuple4 → Nat → Nat → Nat → Option Nat, ((match x with
    | .tick dt => { s with nowSec := s.nowSec + dt }
    | .recvSyn _ _ _ => { s with synAcksSent := s.synAcksSent + 1 }
    | .recvAck tup sseq ackSeq =>
      match V h1 h2 tup sseq ackSeq s.nowSec with
      | none => s
      | some mss => { s with estabCount := s.estabCount + 1, lastMss := some mss }) : SynServer).synQueueLen = s.synQueueLen := by
    intro V; cases x with
    | tick d => rfl
    | recvSyn a b c => rfl
    | recvAck a b c => exact sq0 s (V h1 h2 a b c s.nowSec) _ (fun _ => rfl)
  exact G @verifyCookie
theorem q0 (h1 h2 : Tuple4 → Nat → Nat) (l : List SynOp) : ∀ s : SynServer, s.synQueueLen = 0 → (runServer h1 h2 s l).synQueueLen = 0 := by
  induction l with
  | nil => exact fun _ h => h
  | cons o t ih => exact fun s h => ih _ ((sq h1 h2 s o).trans h)
theorem vc (h1 h2 : Tuple4 → Nat → Nat) (u : Tuple4) (s n t i m : Nat) (ht : t < 32) (hi : i < 4) (hm : m < 16777216) : verifyCookie h1 h2 u s ((t * 2 ^ 27 + i * MAC24_MOD + m + 1) % SEQ32_MOD) n = if i < 4 && cookieAge (tsSlot n) t ≤ MAX_COOKIE_AGE && m == (h1 u s + h2 u t) % MAC24_MOD then some (mssVal i) else none := by
  have e1 : ((t * 2 ^ 27 + i * MAC24_MOD + m + 1) % SEQ32_MOD + SEQ32_MOD - 1) % SEQ32_MOD = t * 134217728 + i * 16777216 + m := by simp only [MAC24_MOD, SEQ32_MOD, Nat.reducePow]; omega
  have e2 : (t * 134217728 + i * 16777216 + m) / 2 ^ 27 = t := by simp only [Nat.reducePow]; omega
  have e3 : (t * 134217728 + i * 16777216 + m) / MAC24_MOD % 8 = i := by simp only [MAC24_MOD, Nat.reducePow]; omega
  have e4 : (t * 134217728 + i * 16777216 + m) % MAC24_MOD = m := by simp only [MAC24_MOD, Nat.reducePow]; omega
  simp only [verifyCookie, e1, e2, e3, e4]
theorem en (m : Nat) : encodeMssIdx m < 4 := by unfold encodeMssIdx; repeat' split
                                                all_goals decide
theorem vk (h1 h2 : Tuple4 → Nat → Nat) (u : Tuple4) (s a n m : Nat) : verifyCookie h1 h2 u s ((mkCookie h1 h2 u s a m + 1) % SEQ32_MOD) n = if cookieAge (tsSlot n) (tsSlot a) ≤ MAX_COOKIE_AGE then some (mssVal (encodeMssIdx m)) else none := by
  unfold mkCookie; (try dsimp only)
  rw [vc h1 h2 u s n (tsSlot a) (encodeMssIdx m) ((h1 u s + h2 u (tsSlot a)) % MAC24_MOD) (Nat.mod_lt _ (by decide)) (en m) (Nat.mod_lt _ (by decide))]
  simp only [en m, decide_true, Bool.true_and, beq_self_eq_true, Bool.and_true, decide_eq_true_eq]
theorem main : Statement := by
  refine ⟨fun h1 h2 t l => q0 h1 h2 l _ rfl, fun m => ⟨en m, fun h => ?_⟩, fun a b h => ?_, by decide, fun h1 h2 u s a n m h k => ?_, fun h1 h2 u s a n m h => ?_, fun h1 h2 u s n t i m a b c d => ?_, by decide⟩
  · unfold encodeMssIdx; repeat' split
    all_goals (simp only [mssVal]; omega)
  · unfold encodeMssIdx; repeat' split
    all_goals omega
  · show verifyCookie h1 h2 u s ((mkCookie h1 h2 u s a m + 1) % SEQ32_MOD) n = _
    rw [vk, if_pos]; simp only [cookieAge, tsSlot, TS_TICK_SEC, TS_MOD, MAX_COOKIE_AGE] at *; omega
  · show verifyCookie h1 h2 u s ((mkCookie h1 h2 u s a m + 1) % SEQ32_MOD) n = _
    rw [vk, if_neg (Nat.not_le.2 h)]
  · show verifyCookie h1 h2 u s ((t * 2 ^ 27 + i * MAC24_MOD + m + 1) % SEQ32_MOD) n = _
    rw [vc _ _ _ _ _ _ _ _ a b c, if_neg]; intro z; simp only [Bool.and_eq_true, beq_iff_eq] at z; exact d z.2

end Autoprize
theorem solution : Autoprize.Statement := Autoprize.main
