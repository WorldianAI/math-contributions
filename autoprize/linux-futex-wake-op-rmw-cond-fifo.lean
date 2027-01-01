/-
  AutoPrize (autoprize.org), problem linux-futex-wake-op-rmw-cond-fifo
  Accepted 2026-12-31, proof id 60189, first solver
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
theorem countOn_app_add (addr : Nat) (l m : List Waiter) : countOn addr (l ++ m) = countOn addr l + countOn addr m := by
  induction l <;> first | grind [countOn] | grind (splits := 20) [countOn, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : Waiter) (l : List Waiter) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_Waiter_tid_uq_hh (l : List Waiter) (hn : NoDupNat (l.map (·.tid))) (x y : Waiter) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Waiter_tid_ax_hh (l : List Waiter) (a : Waiter) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem countOn_ml_hh (addr0 : Nat) (l : List Waiter) (e : Waiter) (h : e ∈ l) : countOn addr0 [e] ≤ countOn addr0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countOn]; omega
                    · have := ih g; simp only [countOn] at *; omega
grind_pattern countOn_ml_hh => countOn addr0 l, e ∈ l
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem wc (a n : Nat) (w : Waiter) (r : List Waiter) : wakeN a (n + 1) (w :: r) = if w.uaddr == a then ((wakeN a n r).1, (wakeN a n r).2 + 1) else (w :: (wakeN a (n + 1) r).1, (wakeN a (n + 1) r).2) := by simp only [wakeN]
theorem w0 (a : Nat) (l : List Waiter) : wakeN a 0 l = (l, 0) := by simp only [wakeN]
theorem wk (a : Nat) (l : List Waiter) : ∀ n, (wakeN a n l).1.Sublist l ∧ (wakeN a n l).1.length + (wakeN a n l).2 = l.length ∧ (wakeN a n l).2 = min n (countOn a l) ∧ ∀ b, b ≠ a → countOn b (wakeN a n l).1 = countOn b l := by
  induction l with
  | nil => intro n; cases n with
    | zero => rw [w0]; exact ⟨List.Sublist.refl _, rfl, rfl, fun _ _ => rfl⟩
    | succ n => rw [show wakeN a (n + 1) [] = ([], 0) by simp only [wakeN]]; exact ⟨List.Sublist.refl _, rfl, by simp [countOn], fun _ _ => rfl⟩
  | cons w r ih => intro n; cases n with
    | zero => rw [w0]; exact ⟨List.Sublist.refl _, rfl, by simp, fun _ _ => rfl⟩
    | succ n =>
      rw [wc]; split
      · rename_i c; obtain ⟨i1, i2, i3, i4⟩ := ih n; refine ⟨i1.cons _, by simp only [List.length_cons]; omega, ?_, fun b g => ?_⟩
        · simp only [countOn]; rw [if_pos c]; omega
        · have c : w.uaddr = a := by simpa using c
          simp only [countOn]; rw [if_neg (by simp only [beq_iff_eq]; omega), i4 b g]; omega
      · rename_i c; obtain ⟨i1, i2, i3, i4⟩ := ih (n + 1); refine ⟨i1.cons₂ _, by simp only [List.length_cons]; omega, ?_, fun b g => ?_⟩
        · simp only [countOn]; rw [if_neg c]; omega
        · simp only [countOn, i4 b g]
theorem wn (a n : Nat) (l : List Waiter) (h : NoDupNat (l.map (fun w => w.tid))) : NoDupNat ((wakeN a n l).1.map (fun w => w.tid)) := by
  rw [nn] at h ⊢; exact h.sublist ((wk a l n).1.map _)
theorem mm (a v x : Nat) (l : List (Nat × Nat)) (h : x ∈ (writeMem a v l).map (fun p => p.1)) : x ∈ l.map (fun p => p.1) ∨ x = a := by
  induction l with
  | nil => simp [writeMem] at h; exact Or.inr h
  | cons p t ih =>
    obtain ⟨k, u⟩ := p; simp only [writeMem] at h; split at h <;> rw [List.map_cons, List.mem_cons] at h ⊢
    · exact Or.inl h
    · rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact (ih h).imp Or.inr id
theorem mn (a v : Nat) (l : List (Nat × Nat)) (h : NoDupNat (l.map (fun p => p.1))) : NoDupNat ((writeMem a v l).map (fun p => p.1)) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons p t ih =>
    obtain ⟨k, u⟩ := p; simp only [writeMem]; split
    · exact h
    · rename_i c; exact ⟨fun m => (mm _ _ _ _ m).elim h.1 (fun e => c (by simpa using e)), ih h.2⟩
theorem rw' (a v : Nat) (l : List (Nat × Nat)) : readMem a (writeMem a v l) = v := by
  induction l with
  | nil => simp [writeMem, readMem]
  | cons p t ih => obtain ⟨k, u⟩ := p; simp only [writeMem]; split
                   · rename_i c; simp only [readMem]; rw [if_pos c]
                   · rename_i c; simp only [readMem]; rw [if_neg c]; exact ih
--nohint nn
--nohint wc
--nohint w0
--nohint wk
--nohint wn
--nohint mm
--nohint mn
--nohint rw

set_option maxHeartbeats 0 in
theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro)))
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · exact mn _ _ _ h.2.1
  · omega
  · grind [NoDupNat, readMem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [NoDupNat, readMem, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · grind [readMem]
  · exact wn _ _ _ h.1
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id]
  · rename_i a n; have := (wk a s.waiters n).2.1; have := h.2.2; omega
  · exact wn _ _ _ (wn _ _ _ h.1)
  · exact mn _ _ _ h.2.1
  · rename_i a b n m _ _ _ _ _; have := (wk a s.waiters n).2.1; have := (wk b (wakeN a n s.waiters).1 m).2.1; have := h.2.2; omega
  · exact wn _ _ _ h.1
  · exact mn _ _ _ h.2.1
  · rename_i a b n m _ _ _ _ _; have := (wk a s.waiters n).2.1; have := h.2.2; omega
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]; done) | grind [ValidFutex, initFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id] | (simp [ValidFutex, initFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]; done) | grind [ValidFutex, initFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id] | (simp [ValidFutex, initFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]; omega))
  · grind [ValidFutex, stepFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]
  · grind [ValidFutex, stepFutex, evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]
  · exact (wk _ _ _).2.2.1
  · exact (wk _ _ _).2.1
  · exact (wk _ _ _).2.2.2 _ (by assumption)
  · exact rw' _ _ _
  · rename_i s a b n m o x c y h g e; have q : (stepFutex s (.wakeOp a b n m o x c y)).waiters = (wakeN a n s.waiters).1 := by simp [stepFutex, e]
    rw [q]; exact (wk _ _ _).2.2.2 _ (fun z => g z.symm)
  · rename_i s a b n m o x c y h g e; have q : (stepFutex s (.wakeOp a b n m o x c y)).wokenTotal = s.wokenTotal + (wakeN a n s.waiters).2 := by simp [stepFutex, e]
    rw [q, (wk _ _ _).2.2.1]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [evalRmw, evalCmp, NoDupNat, readMem, writeMem, countOn, wakeN, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countOn_app_add, NoDupNat_tid_ap_id]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
