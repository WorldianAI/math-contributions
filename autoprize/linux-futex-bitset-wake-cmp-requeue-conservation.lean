/-
  AutoPrize (autoprize.org), problem linux-futex-bitset-wake-cmp-requeue-conservation
  Accepted 2026-12-31, proof id 59770, first solver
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
--w104
theorem sbn (l m : List FutexWaiter) (hs : l.Sublist m) (h : NoDupNat (m.map (fun x => x.tid))) : NoDupNat (l.map (fun x => x.tid)) := by
  induction hs with
  | slnil => trivial
  | cons a _ ih => exact ih h.2
  | cons_cons a s ih => refine ⟨fun q => h.1 ?_, ih h.2⟩; obtain ⟨x, h1, h2⟩ := List.mem_map.1 q; exact List.mem_map.2 ⟨x, s.subset h1, h2⟩
--nohint sbn

theorem ws (u m : Nat) (l : List FutexWaiter) : ∀ n, (wakeScan u m n l).1.Sublist l ∧ (wakeScan u m n l).2 + (wakeScan u m n l).1.length = l.length := by
  induction l with
  | nil => intro n; cases n <;> exact ⟨List.Sublist.slnil, rfl⟩
  | cons a t ih => intro n; cases n with
    | zero => exact ⟨List.Sublist.refl _, by simp [wakeScan]⟩
    | succ n => simp only [wakeScan]; split
                · have q := ih n; refine ⟨q.1.cons a, ?_⟩; simp only [List.length_cons]; omega
                · have q := ih (n + 1); refine ⟨q.1.cons_cons a, ?_⟩; simp only [List.length_cons]; omega
theorem w1 (u m n : Nat) (l : List FutexWaiter) (h : NoDupNat (l.map (fun w => w.tid))) : NoDupNat ((wakeScan u m n l).1.map (fun w => w.tid)) := sbn _ _ (ws u m l n).1 h
theorem w2 (u m n : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ (wakeScan u m n l).1) : x ∈ l := (ws u m l n).1.subset h
theorem w3 (u m n : Nat) (l : List FutexWaiter) : (wakeScan u m n l).2 + (wakeScan u m n l).1.length = l.length := (ws u m l n).2
theorem rq (a b : Nat) (l : List FutexWaiter) : ∀ n m, NoDupNat (l.map (fun w => w.tid)) → (∀ w ∈ l, w.bitset ≠ 0) → NoDupNat ((requeueScan a b n m l).1.map (fun w => w.tid)) ∧ (∀ x ∈ (requeueScan a b n m l).1.map (fun w => w.tid), x ∈ l.map (fun w => w.tid)) ∧ (∀ w ∈ (requeueScan a b n m l).1, w.bitset ≠ 0) ∧ (requeueScan a b n m l).2.1 + (requeueScan a b n m l).1.length = l.length := by
  induction l with
  | nil => intro n m _ _; simp [requeueScan, NoDupNat]
  | cons w t ih =>
    intro n m hd hb
    have hd1 := hd.1; have hb1 := hb w (by simp); have hb2 : ∀ w ∈ t, w.bitset ≠ 0 := fun x hx => hb x (by simp [hx])
    have key : ∀ (r : List FutexWaiter) (k : Nat) (v : FutexWaiter), v.tid = w.tid → v.bitset = w.bitset → (NoDupNat (r.map (fun w => w.tid)) ∧ (∀ x ∈ r.map (fun w => w.tid), x ∈ t.map (fun w => w.tid)) ∧ (∀ w ∈ r, w.bitset ≠ 0) ∧ k + r.length = t.length) → NoDupNat ((v :: r).map (fun w => w.tid)) ∧ (∀ x ∈ (v :: r).map (fun w => w.tid), x ∈ (w :: t).map (fun w => w.tid)) ∧ (∀ w ∈ v :: r, w.bitset ≠ 0) ∧ k + (v :: r).length = (w :: t).length := by
      intro r k v e1 e2 ⟨p, q, r', u⟩
      refine ⟨⟨fun e => hd1 (q _ (by simpa [e1] using e)), p⟩, fun x hx => ?_, fun x hx => ?_, by simp only [List.length_cons]; omega⟩
      · rcases List.mem_cons.1 hx with e | e
        · rw [e]; simp [e1]
        · exact List.mem_cons_of_mem _ (q x e)
      · rcases List.mem_cons.1 hx with e | e
        · rw [e, e2]; exact hb1
        · exact r' x e
    simp only [requeueScan]; split
    · split
      · rename_i k; obtain ⟨p, q, r, u⟩ := ih k m hd.2 hb2
        exact ⟨p, fun x hx => List.mem_cons_of_mem _ (q x hx), r, by generalize requeueScan a b k m t = z at u ⊢; obtain ⟨z1, z2, z3⟩ := z; simp only [List.length_cons]; dsimp only at *; omega⟩
      · rename_i k; exact key _ _ _ rfl rfl (ih 0 k hd.2 hb2)
      · exact ⟨hd, fun x hx => hx, hb, by simp⟩
    · exact key _ _ _ rfl rfl (ih _ _ hd.2 hb2)
theorem r1 (s : FutexState) (hv : ValidFutex s) (a b n m : Nat) : NoDupNat ((requeueScan a b n m s.waiters).1.map (fun w => w.tid)) ∧ (∀ w ∈ (requeueScan a b n m s.waiters).1, w.bitset ≠ 0) ∧ (requeueScan a b n m s.waiters).2.1 + (requeueScan a b n m s.waiters).1.length = s.waiters.length := by
  have q := rq a b s.waiters n m hv.1 hv.2.1; exact ⟨q.1, q.2.2⟩
--nohint ws
--nohint rq
--stepalt exact (r1 s hv0 _ _ _ _).1


theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  have hv0 := h
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro) <;> first | omega | (exact (r1 s hv0 _ _ _ _).1) | grind [ValidFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1] | grind (splits := 20) [ValidFutex, Option.isSome, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]) | ((skip) <;> grind [ValidFutex, Option.isSome, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]) | (simp_all [Option.isSome]; grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]) | grind (splits := 25) (ematch := 10) [ValidFutex, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]))
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]; done) | grind [ValidFutex, initFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1] | (simp [ValidFutex, initFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

theorem wx (u m : Nat) (w : FutexWaiter) (h1 : w.uaddr ≠ u ∨ w.bitset &&& m = 0) (l : List FutexWaiter) : ∀ n, w ∈ l → w ∈ (wakeScan u m n l).1 := by
  induction l with
  | nil => intro n h; simp at h
  | cons a t ih => intro n h; cases n with
    | zero => exact h
    | succ n => simp only [wakeScan]; split
                · rename_i c; rcases List.mem_cons.1 h with e | e
                  · subst e; simp at c; rcases h1 with q | q
                    · exact absurd c.1 q
                    · exact absurd q c.2
                  · exact ih _ e
                · rcases List.mem_cons.1 h with e | e
                  · subst e; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih _ e)
--nohint wx

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]; done) | grind [ValidFutex, initFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1] | (simp [ValidFutex, initFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]; omega))
  · grind [ValidFutex, stepFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]
  · grind [ValidFutex, stepFutex, NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]
  · (simp_all [NoDupNat, readWord, writeWord, wakeScan, requeueScan, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]; done)
  · (simp_all [NoDupNat, readWord, writeWord, wakeScan, requeueScan, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]; done)
  · rename_i u b k l w h1 h
    exact wx u b w h l k h1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, readWord, writeWord, wakeScan, requeueScan, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, w1, w2, w3, r1]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
