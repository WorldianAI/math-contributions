/-
  AutoPrize (autoprize.org), problem linux-futex-waitwake-cmp-requeue-bitset
  Accepted 2026-12-31, proof id 59785, first solver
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
theorem NoDupNat_tid_ap_id (a : FutexWaiter) (l : List FutexWaiter) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
--w112
theorem sbn (l m : List FutexWaiter) (hs : l.Sublist m) (h : NoDupNat (m.map (fun x => x.tid))) : NoDupNat (l.map (fun x => x.tid)) := by
  induction hs with
  | slnil => trivial
  | cons a _ ih => exact ih h.2
  | cons_cons a s ih => refine ⟨fun q => h.1 ?_, ih h.2⟩; obtain ⟨x, h1, h2⟩ := List.mem_map.1 q; exact List.mem_map.2 ⟨x, s.subset h1, h2⟩
--nohint sbn

theorem wm (u m : Nat) (l : List FutexWaiter) : ∀ n, (wakeMatching u m n l).2.Sublist l ∧ (wakeMatching u m n l).1.length + (wakeMatching u m n l).2.length = l.length := by
  induction l with
  | nil => intro n; cases n <;> exact ⟨List.Sublist.slnil, rfl⟩
  | cons a t ih => intro n; cases n with
    | zero => exact ⟨List.Sublist.refl _, by simp [wakeMatching]⟩
    | succ n => simp only [wakeMatching]; split
                · have q := ih n; refine ⟨q.1.cons a, ?_⟩; simp only [List.length_cons]; omega
                · have q := ih (n + 1); refine ⟨q.1.cons_cons a, ?_⟩; simp only [List.length_cons]; omega
theorem wa (u : Nat) (l : List FutexWaiter) : ∀ n, (wakeAddr u n l).2.Sublist l ∧ (wakeAddr u n l).1.length + (wakeAddr u n l).2.length = l.length := by
  induction l with
  | nil => intro n; cases n <;> exact ⟨List.Sublist.slnil, rfl⟩
  | cons a t ih => intro n; cases n with
    | zero => exact ⟨List.Sublist.refl _, by simp [wakeAddr]⟩
    | succ n => simp only [wakeAddr]; split
                · have q := ih n; refine ⟨q.1.cons a, ?_⟩; simp only [List.length_cons]; omega
                · have q := ih (n + 1); refine ⟨q.1.cons_cons a, ?_⟩; simp only [List.length_cons]; omega
theorem rq (a b : Nat) (l : List FutexWaiter) : ∀ n, (requeueMatching a b n l).1 ≤ n ∧ (requeueMatching a b n l).2.length = l.length ∧ (requeueMatching a b n l).2.map (fun w => w.tid) = l.map (fun w => w.tid) ∧ (∀ w ∈ l, w.uaddr ≠ a → w ∈ (requeueMatching a b n l).2) ∧ ((∀ w ∈ l, 0 < w.bitset) → ∀ w ∈ (requeueMatching a b n l).2, 0 < w.bitset) := by
  induction l with
  | nil => intro n; cases n <;> simp [requeueMatching]
  | cons w t ih => intro n; cases n with
    | zero => exact ⟨Nat.le_refl _, rfl, rfl, fun x hx _ => hx, fun h => h⟩
    | succ n => simp only [requeueMatching]; split
                · rename_i c; simp at c; obtain ⟨p, q, r, u, v⟩ := ih n
                  refine ⟨Nat.succ_le_succ p, by simp [q], by simp [r], fun x hx hn => ?_, fun hb x hx => ?_⟩
                  · rcases List.mem_cons.1 hx with g | g
                    · rw [g] at hn; exact absurd c hn
                    · exact List.mem_cons_of_mem _ (u x g hn)
                  · rcases List.mem_cons.1 hx with g | g
                    · rw [g]; exact hb w (by simp)
                    · exact v (fun y hy => hb y (by simp [hy])) x g
                · obtain ⟨p, q, r, u, v⟩ := ih (n + 1)
                  refine ⟨p, by simp [q], by simp [r], fun x hx hn => ?_, fun hb x hx => ?_⟩
                  · rcases List.mem_cons.1 hx with g | g
                    · rw [g]; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (u x g hn)
                  · rcases List.mem_cons.1 hx with g | g
                    · rw [g]; exact hb w (by simp)
                    · exact v (fun y hy => hb y (by simp [hy])) x g
theorem v1 (s : FutexState) (h : ValidFutex s) (u m n : Nat) : NoDupNat ((wakeMatching u m n s.waiters).2.map (fun w => w.tid)) ∧ (∀ w ∈ (wakeMatching u m n s.waiters).2, 0 < w.bitset) ∧ (wakeMatching u m n s.waiters).1.length + (wakeMatching u m n s.waiters).2.length = s.waiters.length :=
  ⟨sbn _ _ (wm u m _ n).1 h.1, fun w hw => h.2.1 w ((wm u m _ n).1.subset hw), (wm u m _ n).2⟩
theorem v2 (s : FutexState) (h : ValidFutex s) (a b n m : Nat) : NoDupNat ((requeueMatching a b m (wakeAddr a n s.waiters).2).2.map (fun w => w.tid)) ∧ (∀ w ∈ (requeueMatching a b m (wakeAddr a n s.waiters).2).2, 0 < w.bitset) ∧ (wakeAddr a n s.waiters).1.length + (requeueMatching a b m (wakeAddr a n s.waiters).2).2.length = s.waiters.length := by
  have q := rq a b (wakeAddr a n s.waiters).2 m; have r := wa a s.waiters n
  refine ⟨?_, q.2.2.2.2 fun w hw => h.2.1 w (r.1.subset hw), by rw [q.2.1]; exact r.2⟩
  rw [q.2.2.1]; exact sbn _ _ r.1 h.1
--nohint wm
--nohint wa
--nohint rq
--stepalt exact (v1 s hv0 _ _ _).1
--stepalt exact (v2 s hv0 _ _ _ _).1
--stepalt exact (v1 s hv0 _ _ _).2.1
--stepalt exact (v2 s hv0 _ _ _ _).2.1


theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  have hv0 := h
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro) <;> first | omega | (exact (v1 s hv0 _ _ _).1) | (exact (v2 s hv0 _ _ _ _).1) | (exact (v1 s hv0 _ _ _).2.1) | (exact (v2 s hv0 _ _ _ _).2.1) | grind [ValidFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2] | grind (splits := 20) [ValidFutex, Option.isSome, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]) | ((skip) <;> grind [ValidFutex, Option.isSome, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]) | (simp_all [Option.isSome]; grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]) | grind (splits := 25) (ematch := 10) [ValidFutex, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]))
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]; done) | grind [ValidFutex, initFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2] | (simp [ValidFutex, initFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

theorem wk (u m : Nat) (l : List FutexWaiter) : ∀ n, (wakeMatching u m n l).1.length ≤ n ∧ (∀ w ∈ (wakeMatching u m n l).1, w.uaddr = u ∧ w.bitset &&& m ≠ 0) ∧ (∀ w ∈ l, (w.uaddr ≠ u ∨ w.bitset &&& m = 0) → w ∈ (wakeMatching u m n l).2) := by
  induction l with
  | nil => intro n; cases n <;> simp [wakeMatching]
  | cons a t ih => intro n; cases n with
    | zero => exact ⟨Nat.le_refl _, by simp [wakeMatching], fun w hw _ => hw⟩
    | succ n => simp only [wakeMatching]; split
                · rename_i c; simp at c; obtain ⟨p, q, r⟩ := ih n; refine ⟨Nat.succ_le_succ p, fun w hw => ?_, fun w hw h => ?_⟩
                  · rcases List.mem_cons.1 hw with e | e
                    · rw [e]; exact c
                    · exact q w e
                  · rcases List.mem_cons.1 hw with e | e
                    · rw [e] at h; rcases h with h | h
                      · exact absurd c.1 h
                      · exact absurd h c.2
                    · exact r w e h
                · obtain ⟨p, q, r⟩ := ih (n + 1); refine ⟨p, q, fun w hw h => ?_⟩; rcases List.mem_cons.1 hw with e | e
                  · rw [e]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (r w e h)
--nohint wk

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]; done) | grind [ValidFutex, initFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2] | (simp [ValidFutex, initFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]; omega))
  · grind [ValidFutex, stepFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]
  · grind [ValidFutex, stepFutex, NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]
  · exact (wk _ _ _ _).1
  · exact (wm _ _ _ _).2
  · rename_i h
    exact ((wk _ _ _ _).2.1 _ h).1
  · rename_i h h1
    exact ((wk _ _ _ _).2.1 _ h).2 h1
  · rename_i h h1
    exact (wk _ _ _ _).2.2 _ h h1
  · exact (rq _ _ _ _).1
  · exact (rq _ _ _ _).2.1
  · exact (rq _ _ _ _).2.2.1
  · rename_i h h1
    exact (rq _ _ _ _).2.2.2.1 _ h h1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readMem, writeMem, wakeMatching, wakeAddr, requeueMatching, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, v1, v2]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
