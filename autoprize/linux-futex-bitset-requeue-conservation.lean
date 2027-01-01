/-
  AutoPrize (autoprize.org), problem linux-futex-bitset-requeue-conservation
  Accepted 2026-12-31, proof id 59769, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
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

theorem ws (u m : Nat) (l : List FutexWaiter) : ∀ n, (wakeScan u m n l).2.Sublist l ∧ (wakeScan u m n l).1 + (wakeScan u m n l).2.length = l.length := by
  induction l with
  | nil => intro n; exact ⟨List.Sublist.slnil, rfl⟩
  | cons a t ih => intro n; simp only [wakeScan]; split
                   · have q := ih (n - 1); refine ⟨q.1.cons a, ?_⟩; simp only [List.length_cons] at *; (try dsimp only at *); omega
                   · have q := ih n; refine ⟨q.1.cons_cons a, ?_⟩; simp only [List.length_cons] at *; (try dsimp only at *); omega
theorem w1 (u m n : Nat) (l : List FutexWaiter) (h : NoDupNat (l.map (fun w => w.tid))) : NoDupNat ((wakeScan u m n l).2.map (fun w => w.tid)) := sbn _ _ (ws u m l n).1 h
theorem w2 (u m n : Nat) (l : List FutexWaiter) (x : FutexWaiter) (h : x ∈ (wakeScan u m n l).2) : x ∈ l := (ws u m l n).1.subset h
theorem w3 (u m n : Nat) (l : List FutexWaiter) : (wakeScan u m n l).1 + (wakeScan u m n l).2.length = l.length := (ws u m l n).2
theorem ins (l r : List Nat) (x : Nat) (h : NoDupNat (l ++ r)) (hx : x ∉ l ++ r) : NoDupNat (l ++ x :: r) := by
  induction l with
  | nil => exact ⟨hx, h⟩
  | cons a t ih => refine ⟨?_, ih h.2 (fun q => hx (List.mem_cons_of_mem _ q))⟩; intro q; rcases List.mem_append.1 q with q | q
                   · exact h.1 (List.mem_append_left _ q)
                   · rcases List.mem_cons.1 q with q | q
                     · exact hx (by simp [q])
                     · exact h.1 (List.mem_append_right _ q)
def tds (l : List FutexWaiter) : List Nat := l.map (fun w => w.tid)
theorem rq (a b : Nat) (l : List FutexWaiter) : ∀ n m, NoDupNat (tds l) → (∀ w ∈ l, w.bitset ≠ 0) → NoDupNat (tds (requeueScan a b n m l).2.2.1 ++ tds (requeueScan a b n m l).2.2.2) ∧ (∀ x ∈ tds (requeueScan a b n m l).2.2.1 ++ tds (requeueScan a b n m l).2.2.2, x ∈ tds l) ∧ (∀ w ∈ (requeueScan a b n m l).2.2.1 ++ (requeueScan a b n m l).2.2.2, w.bitset ≠ 0) ∧ (requeueScan a b n m l).1 + (requeueScan a b n m l).2.2.1.length + (requeueScan a b n m l).2.2.2.length = l.length := by
  induction l with
  | nil => intro n m _ _; simp [requeueScan, tds, NoDupNat]
  | cons w t ih =>
    intro n m hd hb
    have hd1 : w.tid ∉ tds t := hd.1
    have hb1 := hb w (by simp); have hb2 : ∀ w ∈ t, w.bitset ≠ 0 := fun x hx => hb x (by simp [hx])
    simp only [requeueScan]; split
    · split
      · obtain ⟨p, q, r, u⟩ := ih (n - 1) m hd.2 hb2
        refine ⟨p, fun x hx => List.mem_cons_of_mem _ (q x hx), r, ?_⟩; simp only [List.length_cons] at *; generalize requeueScan a b (n - 1) m t = z at *; obtain ⟨z1, z2, z3, z4⟩ := z; dsimp only at *; omega
      · split
        · obtain ⟨p, q, r, u⟩ := ih 0 (m - 1) hd.2 hb2
          refine ⟨ins _ _ _ p (fun e => hd1 (q _ e)), fun x hx => ?_, fun x hx => ?_, ?_⟩
          · rcases List.mem_append.1 hx with e | e
            · exact List.mem_cons_of_mem _ (q x (List.mem_append_left _ e))
            · rcases List.mem_cons.1 e with e | e
              · rw [e]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (q x (List.mem_append_right _ e))
          · rcases List.mem_append.1 hx with e | e
            · exact r x (List.mem_append_left _ e)
            · rcases List.mem_cons.1 e with e | e
              · rw [e]; exact hb1
              · exact r x (List.mem_append_right _ e)
          · simp only [List.length_cons] at *; generalize requeueScan a b 0 (m - 1) t = z at *; obtain ⟨z1, z2, z3, z4⟩ := z; dsimp only at *; omega
        · obtain ⟨p, q, r, u⟩ := ih 0 0 hd.2 hb2
          refine ⟨⟨fun e => hd1 (q _ e), p⟩, fun x hx => ?_, fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.1 hx with e | e
            · rw [e]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (q x e)
          · rcases List.mem_cons.1 hx with e | e
            · rw [e]; exact hb1
            · exact r x e
          · simp only [List.length_cons] at *; generalize requeueScan a b 0 0 t = z at *; obtain ⟨z1, z2, z3, z4⟩ := z; dsimp only at *; omega
    · obtain ⟨p, q, r, u⟩ := ih n m hd.2 hb2
      refine ⟨⟨fun e => hd1 (q _ e), p⟩, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.1 hx with e | e
        · rw [e]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (q x e)
      · rcases List.mem_cons.1 hx with e | e
        · rw [e]; exact hb1
        · exact r x e
      · simp only [List.length_cons] at *; generalize requeueScan a b n m t = z at *; obtain ⟨z1, z2, z3, z4⟩ := z; dsimp only at *; omega
theorem r1 (s : FutexState) (hv : ValidFutex s) (a b n m : Nat) : NoDupNat (((requeueScan a b n m s.waiters).2.2.1 ++ (requeueScan a b n m s.waiters).2.2.2).map (fun w => w.tid)) := by rw [List.map_append]; exact (rq a b s.waiters n m hv.1 hv.2.1).1
theorem r2 (s : FutexState) (hv : ValidFutex s) (a b n m : Nat) : (∀ w ∈ (requeueScan a b n m s.waiters).2.2.1 ++ (requeueScan a b n m s.waiters).2.2.2, w.bitset ≠ 0) ∧ (requeueScan a b n m s.waiters).1 + (requeueScan a b n m s.waiters).2.2.1.length + (requeueScan a b n m s.waiters).2.2.2.length = s.waiters.length := (rq a b s.waiters n m hv.1 hv.2.1).2.2
--nohint ws
--nohint ins
--nohint tds
--nohint rq
--stepalt exact r1 s hv0 _ _ _ _
--stepalt have q := r1 s hv0 _ _ _ _; simpa using q


theorem step_ok (s : FutexState) (op : FutexOp) (h : ValidFutex s) : ValidFutex (stepFutex s op) := by
  have hv0 := h
  simp only [ValidFutex] at h
  cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFutex]); (repeat' apply And.intro) <;> first | omega | (exact r1 s hv0 _ _ _ _) | (have q := r1 s hv0 _ _ _ _; simpa using q) | grind [ValidFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2] | grind (splits := 20) [ValidFutex, Option.isSome, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]) | ((skip) <;> grind [ValidFutex, Option.isSome, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]) | (simp_all [Option.isSome]; grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]) | grind (splits := 25) (ematch := 10) [ValidFutex, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]))
theorem run_ok (ops : List FutexOp) : ∀ s, ValidFutex s → ValidFutex (runFutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFutex (initFutex ) := by
  first | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]; done) | grind [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2] | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]; omega)
theorem reach_ok  (ops : List FutexOp) : ValidFutex (runFutex (initFutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFutex (initFutex ) ops

theorem wx (u m : Nat) (w : FutexWaiter) (h1 : w.uaddr ≠ u ∨ w.bitset &&& m = 0) (l : List FutexWaiter) : ∀ n, w ∈ l → w ∈ (wakeScan u m n l).2 := by
  induction l with
  | nil => intro n h; simp at h
  | cons a t ih => intro n h; simp only [wakeScan]; split
                   · rename_i c; rcases List.mem_cons.1 h with e | e
                     · subst e; simp at c; rcases h1 with q | q <;> simp_all
                     · exact ih _ e
                   · rcases List.mem_cons.1 h with e | e
                     · subst e; exact List.mem_cons_self
                     · exact List.mem_cons_of_mem _ (ih _ e)
theorem rc (a b : Nat) (l : List FutexWaiter) : ∀ n m, (requeueScan a b n m l).1 = min n (l.filter (fun w => w.uaddr == a)).length ∧ (requeueScan a b n m l).2.1 = min m ((l.filter (fun w => w.uaddr == a)).length - n) ∧ (requeueScan a b n m l).2.2.1.length + (requeueScan a b n m l).2.2.2.length + (requeueScan a b n m l).1 = l.length := by
  induction l with
  | nil => intro n m; simp [requeueScan]
  | cons w t ih =>
    intro n m; simp only [requeueScan]; split
    · rename_i c; rw [List.filter_cons, if_pos c]; split
      · have q := ih (n - 1) m; generalize requeueScan a b (n - 1) m t = z at q ⊢; obtain ⟨z1, z2, z3, z4⟩ := z; simp only [List.length_cons]; dsimp only at *; omega
      · split
        · have q := ih 0 (m - 1); generalize requeueScan a b 0 (m - 1) t = z at q ⊢; obtain ⟨z1, z2, z3, z4⟩ := z; simp only [List.length_cons]; dsimp only at *; omega
        · have q := ih 0 0; generalize requeueScan a b 0 0 t = z at q ⊢; obtain ⟨z1, z2, z3, z4⟩ := z; simp only [List.length_cons]; dsimp only at *; omega
    · rename_i c; rw [List.filter_cons, if_neg c]; have q := ih n m; generalize requeueScan a b n m t = z at q ⊢; obtain ⟨z1, z2, z3, z4⟩ := z; simp only [List.length_cons]; dsimp only at *; omega
theorem rs (s : FutexState) (a b n m c : Nat) (h : a ≠ b) (h1 : readMem a s.mem = c) : (stepFutex s (.requeue a b n m c)).wokenTotal = s.wokenTotal + (requeueScan a b n m s.waiters).1 ∧ (stepFutex s (.requeue a b n m c)).requeuedTotal = s.requeuedTotal + (requeueScan a b n m s.waiters).2.1 ∧ (stepFutex s (.requeue a b n m c)).waiters.length = (requeueScan a b n m s.waiters).2.2.1.length + (requeueScan a b n m s.waiters).2.2.2.length := by
  simp [stepFutex, h, h1]
--nohint wx
--nohint rc
--nohint rs

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]; done) | grind [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2] | (simp [ValidFutex, initFutex, NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]; omega))
  · (simp_all [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]; done)
  · (simp_all [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]; done)
  · (simp_all [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, initFutex, stepFutex, runFutex, ValidFutex, futexWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]; done)
  · rename_i s u m n w hm h1 h
    have e : (m == 0) = false := by simpa using hm
    simp only [stepFutex, e]; exact wx u m w h s.waiters n h1
  · rename_i s a b n m c h h1
    rw [(rs s a b n m c h h1).1, (rc a b s.waiters n m).1]
  · rename_i s a b n m c h h1
    rw [(rs s a b n m c h h1).2.1, (rc a b s.waiters n m).2.1]
  · rename_i s a b n m c h h1
    have q := rc a b s.waiters n m
    rw [(rs s a b n m c h h1).2.2]; omega
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFutex]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, readMem, writeMem, wakeScan, requeueScan, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_tid_ap_id, w1, w2, w3, r1, r2]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
