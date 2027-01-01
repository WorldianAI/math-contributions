/-
  AutoPrize (autoprize.org), problem linux-futex-cmp-requeue-bitset-wake-conserve
  Accepted 2026-12-31, proof id 60129, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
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
theorem NoDupNat_FutexWaiter_tid_uq_hh (l : List FutexWaiter) (hn : NoDupNat (l.map (·.tid))) (x y : FutexWaiter) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_FutexWaiter_tid_ax_hh (l : List FutexWaiter) (a : FutexWaiter) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
--nohint nn
theorem wm (m : Nat) (l : List FutexWaiter) : ∀ n, (wakeMatching n m l).1.Sublist l ∧ (wakeMatching n m l).1.length + (wakeMatching n m l).2 = l.length ∧ ∀ w ∈ l, w.bitset &&& m = 0 → w ∈ (wakeMatching n m l).1 := by
  induction l with
  | nil => intro n; cases n <;> simp [wakeMatching]
  | cons a t ih =>
    intro n; cases n with
    | zero => simp only [wakeMatching]; exact ⟨List.Sublist.refl _, rfl, fun w hw _ => hw⟩
    | succ n =>
      simp only [wakeMatching]; split
      · rename_i c; have i := ih n; refine ⟨i.1.cons _, by simp only [List.length_cons]; omega, fun w hw e => ?_⟩; rcases List.mem_cons.1 hw with g | g
        · subst g; simp [e] at c
        · exact i.2.2 w g e
      · have i := ih (n+1); refine ⟨i.1.cons_cons _, by simp only [List.length_cons]; omega, fun w hw e => ?_⟩; rcases List.mem_cons.1 hw with g | g
        · simp [g]
        · simp [i.2.2 w g e]
theorem rq (r w : Nat) (a b : List FutexWaiter) (h : ((a ++ b).map (fun w => w.tid)).Nodup) : ((List.drop r (List.drop w a) ++ (b ++ List.take r (List.drop w a))).map (fun w => w.tid)).Nodup := by
  have p : (List.drop r (List.drop w a) ++ (b ++ List.take r (List.drop w a))).Perm (List.drop w a ++ b) := by
    rw [← List.append_assoc]; refine List.perm_append_comm.trans ?_; rw [← List.append_assoc, List.take_append_drop]
  rw [(p.map _).nodup_iff]; exact h.sublist (((List.drop_sublist _ _).append (List.Sublist.refl _)).map _)
--nohint wm
--nohint rq

set_option maxHeartbeats 0 in
theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro)))
  · grind [NoDupNat, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [getVal, allWaiterTids]
  · grind [getVal, allWaiterTids]
  · omega
  · grind [getVal, allWaiterTids]
  · grind [NoDupNat, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [getVal, allWaiterTids]
  · omega
  · grind [getVal, allWaiterTids]
  · grind [getVal, allWaiterTids]
  · grind [NoDupNat, wakeMatching, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [wakeMatching]
  · grind [wakeMatching]
  · omega
  · grind [wakeMatching]
  · grind [NoDupNat, wakeMatching, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [wakeMatching]
  · omega
  · grind [wakeMatching]
  · grind [wakeMatching]
  · grind [NoDupNat, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [getVal, allWaiterTids]
  · grind [getVal, allWaiterTids]
  · omega
  · grind [getVal, allWaiterTids]
  · grind [NoDupNat, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [getVal, allWaiterTids]
  · omega
  · grind [getVal, allWaiterTids]
  · grind [getVal, allWaiterTids]
  · rename_i n m _ _; rw [nn]; exact ((nn _).1 h.1).sublist ((((wm _ _ _).1).append (List.Sublist.refl _)).map _)
  · rename_i n m _ _; exact fun w hw => h.2.1 w ((((wm _ _ _).1).append (List.Sublist.refl _)).subset hw)
  · rename_i n m _ _; have q := (wm m s.q1 n).2.1; have := h.2.2.1; omega
  · omega
  · rename_i n m _ _; have q := (wm m s.q1 n).2.1; have := h.2.2.2.2; omega
  · rename_i n m _ _; rw [nn]; exact ((nn _).1 h.1).sublist (((List.Sublist.refl _).append ((wm _ _ _).1)).map _)
  · rename_i n m _ _; exact fun w hw => h.2.1 w (((List.Sublist.refl _).append ((wm _ _ _).1)).subset hw)
  · omega
  · rename_i n m _ _; have q := (wm m s.q2 n).2.1; have := h.2.2.2.1; omega
  · rename_i n m _ _; have q := (wm m s.q2 n).2.1; have := h.2.2.2.2; omega
  · rw [nn]; exact rq _ _ _ _ ((nn _).1 h.1)
  · grind []
  · grind []
  · grind []
  · grind []
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidFutex, initFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidFutex, initFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done) | grind [ValidFutex, initFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl] | (simp [ValidFutex, initFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; omega))
  · grind [ValidFutex, stepFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidFutex, stepFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [ValidFutex, stepFutex, NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · (simp_all [NoDupNat, wakeMatching, getVal, allWaiterTids, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, wakeMatching, getVal, allWaiterTids, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, wakeMatching, getVal, allWaiterTids, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, wakeMatching, getVal, allWaiterTids, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · (simp_all [NoDupNat, wakeMatching, getVal, allWaiterTids, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]; done)
  · simp only [stepFutex]; rw [if_neg (by simp; omega)]; exact (wm _ _ _).2.2 _ (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, wakeMatching, getVal, allWaiterTids, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
