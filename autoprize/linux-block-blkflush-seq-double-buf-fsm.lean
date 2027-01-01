/-
  AutoPrize (autoprize.org), problem linux-block-blkflush-seq-double-buf-fsm
  Accepted 2026-12-31, proof id 59666, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem countFlushDone_append (l m : List FlushReq) : countFlushDone (l ++ m) = countFlushDone l + countFlushDone m := by
  induction l <;> first | grind [countFlushDone] | grind (splits := 20) [countFlushDone, Option.isSome]
theorem advanceToData_len_le  (l : List FlushReq) : (advanceToData  l).length ≤ l.length := by
  induction l <;> first | grind [advanceToData] | grind (splits := 20) [advanceToData, Option.isSome]
theorem countFlushDone_app_add  (l m : List FlushReq) : countFlushDone  (l ++ m) = countFlushDone  l + countFlushDone  m := by
  induction l <;> first | grind [countFlushDone] | grind (splits := 20) [countFlushDone, Option.isSome]
theorem ad (l : List FlushReq) : ∀ r ∈ advanceToData l, r.stage = .data := by
  induction l with
  | nil => simp [advanceToData]
  | cons a t ih => simp only [advanceToData]; split <;> simp_all
theorem ac (l : List FlushReq) : countFlushDone l + (advanceToData l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [advanceToData, countFlushDone, List.length_cons]; split <;> simp_all <;> omega
theorem step_ok (s : BlkFlushState) (op : FlushOp) (h : ValidBlkFlush s) : ValidBlkFlush (stepBlkFlush s op) := by
  obtain ⟨ri, q0, q1, dq, fl, n1, n2, n3, n4, n5, n6⟩ := s
  have hr : ri = 0 ∨ ri = 1 := by have := h.1; dsimp only at this; omega
  have a0 := ad q0; have a1 := ad q1; have b0 := ac q0; have b1 := ac q1
  rcases hr with rfl | rfl <;> cases op with
  | submitReq a b c => cases a <;> cases b <;> cases c <;> cases fl <;> simp [ValidBlkFlush, stepBlkFlush, runningQueue, pendingQueue, getQueue, setQueues, enqueueFlush] at h ⊢ <;> grind
  | completeFlush => cases fl <;> simp [ValidBlkFlush, stepBlkFlush, runningQueue, pendingQueue, getQueue, setQueues, enqueueFlush] at h ⊢ <;> (repeat' split) <;> grind
  | completeDataHead => cases dq <;> cases fl <;> simp [ValidBlkFlush, stepBlkFlush, runningQueue, pendingQueue, getQueue, setQueues, enqueueFlush] at h ⊢ <;> (repeat' split) <;> grind
--nohint ad
--nohint ac


theorem run_ok (ops : List FlushOp) : ∀ s, ValidBlkFlush s → ValidBlkFlush (runBlkFlush s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBlkFlush (initBlkFlush ) := by
  first | (simp [ValidBlkFlush, initBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]; done) | grind [ValidBlkFlush, initBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add] | (simp [ValidBlkFlush, initBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]; omega)
theorem reach_ok  (ops : List FlushOp) : ValidBlkFlush (runBlkFlush (initBlkFlush ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBlkFlush (initBlkFlush ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBlkFlush, initBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]; done) | grind [ValidBlkFlush, initBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add] | (simp [ValidBlkFlush, initBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | rfl | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | rfl | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | rfl | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBlkFlush]) <;> (repeat' split) <;> first | rfl | grind [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]))
  · grind [ValidBlkFlush, stepBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]
  · grind [ValidBlkFlush, stepBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]
  · grind [ValidBlkFlush, stepBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]
  · grind [ValidBlkFlush, stepBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]
  · grind [ValidBlkFlush, stepBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]
  · grind [ValidBlkFlush, stepBlkFlush, getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]
  · (simp_all [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, initBlkFlush, stepBlkFlush, runBlkFlush, ValidBlkFlush, flushWitnessTrace, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]; done)
  · (simp_all [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, initBlkFlush, stepBlkFlush, runBlkFlush, ValidBlkFlush, flushWitnessTrace, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]; done)
  · rfl
  · rfl
  · (simp_all [getQueue, runningQueue, pendingQueue, setQueues, advanceToData, countFlushDone, enqueueFlush, initBlkFlush, stepBlkFlush, runBlkFlush, ValidBlkFlush, flushWitnessTrace, countFlushDone_append, advanceToData_len_le, countFlushDone_app_add]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
