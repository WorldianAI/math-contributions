/-
  AutoPrize (autoprize.org), problem linux-iouring-futex-bitset-queue-fsm
  Accepted 2026-12-31, proof id 59648, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeReqId_mem (k : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ removeReqId k l) : x ∈ l := by
  induction l <;> first | grind [removeReqId] | grind (splits := 20) [removeReqId, Option.isSome]
theorem AllWaitersWellFormed_removeReqId (k : Nat) (l : List FutexWaiter) (h : AllWaitersWellFormed l) : AllWaitersWellFormed (removeReqId k l) := by
  induction l <;> first | grind [removeReqId, AllWaitersWellFormed] | grind (splits := 20) [removeReqId, AllWaitersWellFormed, Option.isSome]
theorem AllWaitersWellFormed_mem (l : List FutexWaiter) (e : FutexWaiter) (h : AllWaitersWellFormed l) (hm : e ∈ l) : 0 < e.reqId ∧ 0 < e.bitset := by
  induction l <;> first | grind [AllWaitersWellFormed] | grind (splits := 20) [AllWaitersWellFormed, Option.isSome]
theorem AllWaitersWellFormed_append (l m : List FutexWaiter) : AllWaitersWellFormed (l ++ m) ↔ AllWaitersWellFormed l ∧ AllWaitersWellFormed m := by
  induction l <;> first | grind [AllWaitersWellFormed] | grind (splits := 20) [AllWaitersWellFormed, Option.isSome]
theorem AllWaitersWellFormed_cat (l m : List FutexWaiter) : AllWaitersWellFormed (l ++ m) ↔ AllWaitersWellFormed l ∧ AllWaitersWellFormed m := by
  induction l <;> first | grind [AllWaitersWellFormed] | grind (splits := 20) [AllWaitersWellFormed, Option.isSome]
theorem hasReqId_ex_reqId (k : Nat) (l : List FutexWaiter) : hasReqId k l = true ↔ ∃ e ∈ l, e.reqId = k := by
  induction l <;> first | grind [hasReqId] | grind (splits := 20) [hasReqId, Option.isSome]
theorem hasReqId_gx (rid : Nat) (l : List FutexWaiter) : hasReqId rid l = true ↔ ∃ x ∈ l, (x.reqId == rid) := by
  induction l <;> first | grind [hasReqId] | grind (splits := 20) [hasReqId, Option.isSome]
theorem removeReqId_gm (rid : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ removeReqId rid l) : x ∈ l := by
  induction l <;> first | grind [removeReqId] | grind (splits := 20) [removeReqId, Option.isSome]
theorem removeReqId_gi (rid : Nat) (l : List FutexWaiter) (x : FutexWaiter) : x ∈ removeReqId rid l ↔ x ∈ l ∧ ¬(x.reqId == rid) := by
  induction l <;> first | grind [removeReqId] | grind (splits := 20) [removeReqId, Option.isSome]
theorem AllWaitersWellFormed_gp  (l : List FutexWaiter) (x : FutexWaiter) (h : AllWaitersWellFormed l) (hm : x ∈ l) : (0 < x.reqId ∧ 0 < x.bitset) := by
  induction l <;> first | grind [AllWaitersWellFormed] | grind (splits := 20) [AllWaitersWellFormed, Option.isSome]
theorem hasReqId_app_or (rid : Nat) (l m : List FutexWaiter) : hasReqId rid (l ++ m) = (hasReqId rid l || hasReqId rid m) := by
  induction l <;> first | grind [hasReqId] | grind (splits := 20) [hasReqId, Option.isSome]
theorem aw (l : List FutexWaiter) : AllWaitersWellFormed l ↔ ∀ w ∈ l, 0 < w.reqId ∧ 0 < w.bitset := by
  induction l <;> simp_all [AllWaitersWellFormed, and_assoc]
theorem uw (l : List FutexWaiter) : UniqueReqIds l ↔ l.Pairwise (fun a b => a.reqId ≠ b.reqId) := by
  induction l <;> simp_all [UniqueReqIds]
theorem hr (x : Nat) (l : List FutexWaiter) (h : hasReqId x l = false) : ∀ w ∈ l, w.reqId ≠ x := by
  induction l <;> grind [hasReqId]
theorem ua (x : FutexWaiter) (l : List FutexWaiter) (h : UniqueReqIds l) (h2 : hasReqId x.reqId l = false) : UniqueReqIds (l ++ [x]) := by
  rw [uw] at *; refine List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, ?_⟩
  intro y hy z hz; simp at hz; subst hz; exact hr _ _ h2 y hy
theorem ws (a m : Nat) (l : List FutexWaiter) : ∀ b, (wakeWaiters a m b l).1.Sublist l ∧ (wakeWaiters a m b l).1.length + (wakeWaiters a m b l).2 = l.length ∧ (wakeWaiters a m b l).2 ≤ b ∧ ∀ w ∈ l, (w.uaddr ≠ a ∨ w.bitset &&& m = 0) → w ∈ (wakeWaiters a m b l).1 := by
  induction l with
  | nil => intro b; cases b <;> simp [wakeWaiters]
  | cons x t ih =>
    intro b; cases b with
    | zero => simp only [wakeWaiters]; exact ⟨List.Sublist.refl _, rfl, Nat.le_refl _, fun w h _ => h⟩
    | succ b =>
      simp only [wakeWaiters]; split
      · rename_i c; simp at c
        have i := ih b
        refine ⟨i.1.trans (List.sublist_cons_self _ _), by simp only [List.length_cons]; omega, by dsimp only; omega, ?_⟩
        intro w hw hc; rcases List.mem_cons.1 hw with rfl | hw
        · rcases hc with hc | hc
          · exact absurd c.1 hc
          · exact absurd hc c.2
        · exact i.2.2.2 w hw hc
      · have i := ih (b + 1)
        refine ⟨i.1.cons₂ x, by simp only [List.length_cons]; omega, i.2.2.1, ?_⟩
        intro w hw hc; rcases List.mem_cons.1 hw with rfl | hw
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (i.2.2.2 w hw hc)
theorem w1 (a m b : Nat) (l : List FutexWaiter) : (wakeWaiters a m b l).1.length + (wakeWaiters a m b l).2 = l.length := (ws a m l b).2.1
theorem w2 (a m b : Nat) (l : List FutexWaiter) (h : AllWaitersWellFormed l) : AllWaitersWellFormed (wakeWaiters a m b l).1 := by
  rw [aw] at *; exact fun w hw => h w ((ws a m l b).1.subset hw)
theorem w3 (a m b : Nat) (l : List FutexWaiter) (h : UniqueReqIds l) : UniqueReqIds (wakeWaiters a m b l).1 := by
  rw [uw] at *; exact h.sublist (ws a m l b).1
theorem mz (x : Nat) (l : List FutexWaiter) (h : ∀ w ∈ l, w.reqId ≠ x) : removeReqId x l = l := by
  induction l <;> grind [removeReqId]
theorem mr (x : Nat) (w : FutexWaiter) (l : List FutexWaiter) (h : w ∈ removeReqId x l) : w ∈ l := by
  induction l <;> grind [removeReqId]
theorem ur (x : Nat) (l : List FutexWaiter) (h : UniqueReqIds l) : UniqueReqIds (removeReqId x l) := by
  induction l <;> grind [UniqueReqIds, removeReqId, mr]
theorem lr (x : Nat) (l : List FutexWaiter) (h : UniqueReqIds l) (h2 : hasReqId x l = true) : (removeReqId x l).length + 1 = l.length := by
  induction l with
  | nil => simp [hasReqId] at h2
  | cons a t ih =>
    simp only [hasReqId] at h2; simp only [removeReqId]
    split
    · rename_i c; simp at c; subst c; rw [mz _ _ (fun w hw e => h.1 w hw e.symm)]; rfl
    · rename_i c; simp only [c] at h2; simp only [List.length_cons]; rw [ih h.2 (by simpa using h2)]
--nohint aw
--nohint uw
--nohint hr
--nohint ws
--nohint mz
--nohint mr

theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro) <;> first | omega | grind [ValidFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr] | grind (splits := 20) [ValidFutex, Option.isSome, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]) | ((skip) <;> grind [ValidFutex, Option.isSome, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]) | (simp_all [Option.isSome]; grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]) | grind (splits := 25) (ematch := 10) [ValidFutex, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]))
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mw : Nat) : ValidFutex (initFutex mw) := by
  first | (simp [ValidFutex, initFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]; done) | grind [ValidFutex, initFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr] | (simp [ValidFutex, initFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]; omega)
theorem reach_ok (mw : Nat) (ops : List FutexOp) : ValidFutex (runFutex (initFutex mw) ops) := run_ok ops _ (init_ok mw)
grind_pattern reach_ok => runFutex (initFutex mw) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]; done) | grind [ValidFutex, initFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr] | (simp [ValidFutex, initFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]))
  · (simp_all [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]; done)
  · (simp_all [hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]; done)
  · grind [ValidFutex, stepFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]
  · grind [ValidFutex, stepFutex, hasReqId, removeReqId, wakeWaiters, AllWaitersWellFormed, UniqueReqIds, removeReqId_mem, AllWaitersWellFormed_removeReqId, AllWaitersWellFormed_mem, AllWaitersWellFormed_append, AllWaitersWellFormed_cat, hasReqId_ex_reqId, hasReqId_gx, removeReqId_gm, removeReqId_gi, AllWaitersWellFormed_gp, hasReqId_app_or, ua, w1, w2, w3, ur, lr]
  · rename_i s a m b w hw hc
    simp only [stepFutex]; split
    · exact (ws a m s.waiters b).2.2.2 w hw hc
    · exact hw
  · rename_i s a m b
    simp only [stepFutex]; split
    · have := (ws a m s.waiters b).2.2.1; dsimp only; omega
    · dsimp only; omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
