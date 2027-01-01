/-
  AutoPrize (autoprize.org), problem linux-net-tcp-nagle-cork-dispatch-law
  Accepted 2026-12-31, proof id 59997, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumSegs_append (l m : List Nat) : sumSegs (l ++ m) = sumSegs l + sumSegs m := by
  induction l <;> first | grind [sumSegs] | grind (splits := 20) [sumSegs, Option.isSome]
theorem sumSegs_app_add  (l m : List Nat) : sumSegs  (l ++ m) = sumSegs  l + sumSegs  m := by
  induction l <;> first | grind [sumSegs] | grind (splits := 20) [sumSegs, Option.isSome]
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
theorem dp (m : Nat) (hm : 0 < m) : ∀ f r, r ≤ f → sumSegs (drainPendingAux m f r) = r ∧ ∀ x ∈ drainPendingAux m f r, 0 < x ∧ x ≤ m := by
  intro f; induction f with
  | zero => intro r h; simp [drainPendingAux, sumSegs]; omega
  | succ n ih =>
    intro r h; simp only [drainPendingAux]; split
    · rename_i c; simp at c; simp [sumSegs]; omega
    · rename_i c; simp at c; have q := ih (r - min r m) (by omega)
      refine ⟨by simp only [sumSegs, q.1]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with g | g
      · omega
      · exact q.2 x g
theorem fl (s : TcpOutState) (h : ValidTcpOut s) : unsent (stepTcpOut s (TcpOutOp.setCork false)) = 0 ∧ (stepTcpOut s (TcpOutOp.setCork false)).sndNxt = s.writeSeq := by
  have a := h.1; have b := h.2.2.2.1; have q := (dp s.mss h.1 (unsent s) (unsent s) (Nat.le_refl _)).1
  simp only [stepTcpOut]; split
  · rename_i c; simp at c; simp only [unsent] at *; omega
  · simp only [unsent, drainPending] at *; omega
--nohint dp

set_option maxHeartbeats 0 in
theorem step_ok (s : TcpOutState) (op : TcpOutOp) (h : ValidTcpOut s) : ValidTcpOut (stepTcpOut s op) := by
  have hv0 := h
  simp only [ValidTcpOut] at h
  cases op <;> (try simp only [stepTcpOut]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTcpOut]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · grind [inflight, unsent, canDispatch]
  · grind [inflight, unsent, sumSegs, canDispatch, sumSegs_append, sumSegs_app_add]
  · grind [inflight, unsent, canDispatch]
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · grind [inflight, unsent, canDispatch]
  · grind [inflight, unsent, sumSegs, canDispatch, sumSegs_append, sumSegs_app_add]
  · grind [inflight, unsent, canDispatch]
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · have q := (dp s.mss h.1 (unsent s) (unsent s) (Nat.le_refl _)).1; have := h.2.2.2.1
    simp only [drainPending, unsent] at *; omega
  · grind [unsent, sumSegs, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add]
  · intro x hx; rcases List.mem_append.1 hx with g | g
    · exact h.2.2.2.2.2 x g
    · exact (dp s.mss h.1 (unsent s) (unsent s) (Nat.le_refl _)).2 x g
theorem run_ok (ops : List TcpOutOp) : ∀ s, ValidTcpOut s → ValidTcpOut (runTcpOut s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; done) | grind [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl] | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; omega))
  · ((try simp only [stepTcpOut]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl])
  · ((try simp only [stepTcpOut]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl])
  · ((try simp only [stepTcpOut]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl])
  · grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]
  · grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]
  · grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]
  · grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]
  · grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]
  · grind [ValidTcpOut, stepTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]
  · (with_reducible apply run_ok; first | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; done) | grind [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl] | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; done) | grind [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl] | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; done) | grind [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl] | (simp [ValidTcpOut, initTcpOut, inflight, unsent, sumSegs, canDispatch, drainPendingAux, drainPending, sumSegs_append, sumSegs_app_add, fl]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
