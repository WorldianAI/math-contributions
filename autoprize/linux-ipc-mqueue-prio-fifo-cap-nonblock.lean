/-
  AutoPrize (autoprize.org), problem linux-ipc-mqueue-prio-fifo-cap-nonblock
  Accepted 2026-12-31, proof id 59746, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumMsgBytes_append (l m : List MqMsg) : sumMsgBytes (l ++ m) = sumMsgBytes l + sumMsgBytes m := by
  induction l <;> first | grind [sumMsgBytes] | grind (splits := 20) [sumMsgBytes, Option.isSome]
theorem insertMqMsg_ins_len (msg : MqMsg) (l : List MqMsg) : (insertMqMsg msg l).length = l.length + 1 := by
  induction l <;> first | grind [insertMqMsg] | grind (splits := 20) [insertMqMsg, Option.isSome]
theorem insertMqMsg_ins (msg : MqMsg) (l : List MqMsg) (x : MqMsg) : x ∈ insertMqMsg msg l ↔ x = msg ∨ x ∈ l := by
  induction l <;> first | grind [insertMqMsg] | grind (splits := 20) [insertMqMsg, Option.isSome]
theorem sumMsgBytes_insertMqMsg (msg : MqMsg) (l : List MqMsg) : sumMsgBytes (insertMqMsg msg l) = sumMsgBytes l + (msg.size) := by
  induction l <;> first | grind [insertMqMsg, sumMsgBytes] | grind (splits := 20) [insertMqMsg, sumMsgBytes, Option.isSome]
theorem StrictPrioFifo_so (a : MqMsg) (l : List MqMsg) : StrictPrioFifo (a :: l) ↔ (∀ x ∈ l, (x.prio < a.prio ∨ (a.prio = x.prio ∧ a.seq < x.seq))) ∧ StrictPrioFifo l := by
  induction l generalizing a <;> first | grind [StrictPrioFifo] | grind (splits := 20) [StrictPrioFifo, Option.isSome]
theorem StrictPrioFifo_st (a : MqMsg) (l : List MqMsg) (h : StrictPrioFifo (a :: l)) : StrictPrioFifo l := by
  induction l <;> first | grind [StrictPrioFifo] | grind (splits := 20) [StrictPrioFifo, Option.isSome]
theorem StrictPrioFifo_sa (b : MqMsg) (l : List MqMsg) (h : StrictPrioFifo l) (h2 : ∀ x ∈ l, (b.prio < x.prio ∨ (x.prio = b.prio ∧ x.seq < b.seq))) : StrictPrioFifo (l ++ [b]) := by
  induction l <;> first | grind [StrictPrioFifo, StrictPrioFifo_so] | grind (splits := 20) [StrictPrioFifo, StrictPrioFifo_so, Option.isSome]
theorem insertMqMsg_mem (r x : MqMsg) (l : List MqMsg) (h : x ∈ insertMqMsg r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertMqMsg] | grind (splits := 20) [insertMqMsg, Option.isSome]
theorem sumMsgBytes_app_add  (l m : List MqMsg) : sumMsgBytes  (l ++ m) = sumMsgBytes  l + sumMsgBytes  m := by
  induction l <;> first | grind [sumMsgBytes] | grind (splits := 20) [sumMsgBytes, Option.isSome]
--w90
def RR (a b : MqMsg) : Prop := b.prio < a.prio ∨ (a.prio = b.prio ∧ a.seq < b.seq)
theorem sp (l : List MqMsg) : StrictPrioFifo l ↔ l.Pairwise RR := by
  induction l with
  | nil => simp [StrictPrioFifo]
  | cons a t ih =>
    cases t with
    | nil => simp [StrictPrioFifo]
    | cons b r =>
      rw [List.pairwise_cons, ← ih]; simp only [StrictPrioFifo]; constructor
      · intro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, h2⟩; rcases List.mem_cons.1 hx with q | q
        · rw [q]; exact h1
        · have := (List.pairwise_cons.1 (ih.1 h2)).1 x q; simp only [RR] at *; omega
      · intro ⟨h1, h2⟩; exact ⟨h1 b (by simp), h2⟩
theorem im (m x : MqMsg) (l : List MqMsg) (h : x ∈ insertMqMsg m l) : x = m ∨ x ∈ l := by
  induction l with
  | nil => simpa [insertMqMsg] using h
  | cons a t ih => simp only [insertMqMsg] at h; split at h <;> grind
theorem ss (m : MqMsg) (l : List MqMsg) (h : StrictPrioFifo l) (h2 : ∀ x ∈ l, x.seq < m.seq) : StrictPrioFifo (insertMqMsg m l) := by
  rw [sp] at *
  induction l with
  | nil => simp [insertMqMsg]
  | cons a t ih =>
    have p := List.pairwise_cons.1 h; simp only [insertMqMsg]; split
    · rename_i c; refine List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩; rcases List.mem_cons.1 hx with q | q
      · rw [q]; exact Or.inl c
      · have := p.1 x q; simp only [RR] at *; omega
    · rename_i c; refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih p.2 (fun x hx => h2 x (by simp [hx]))⟩
      rcases im _ _ _ hx with q | q
      · rw [q]; have := h2 a (by simp); simp only [RR]; omega
      · exact p.1 x q
theorem st (m : MqMsg) (l : List MqMsg) (h : StrictPrioFifo (m :: l)) : StrictPrioFifo l := by
  cases l with
  | nil => trivial
  | cons a t => exact h.2
theorem sl (n : Nat) (l : List MqMsg) (h : ∀ x ∈ l, x.size ≤ n) : sumMsgBytes l ≤ l.length * n := by
  induction l with
  | nil => simp [sumMsgBytes]
  | cons a t ih => have a1 := ih (fun x hx => h x (by simp [hx])); have a2 := h a (by simp); simp only [sumMsgBytes, List.length_cons, Nat.succ_mul]; omega
theorem sz (s : MqState) (n : Nat) (hv : ValidMq s) (h : s.msgs.length < s.mqMaxMsg) (hn : n ≤ s.mqMsgSize) : n + sumMsgBytes s.msgs ≤ s.mqMaxMsg * s.mqMsgSize := by
  have a := sl _ _ (fun x hx => (hv.2.2.2.1 x hx).1); have b := Nat.mul_le_mul_right s.mqMsgSize h; rw [Nat.succ_mul] at b; omega
theorem si (m : MqMsg) (l : List MqMsg) : sumMsgBytes (insertMqMsg m l) = sumMsgBytes l + m.size ∧ (insertMqMsg m l).length = l.length + 1 := by
  induction l with
  | nil => simp [insertMqMsg, sumMsgBytes]
  | cons a t ih =>
    by_cases c : a.prio < m.prio
    · simp only [insertMqMsg, c, if_true, sumMsgBytes, List.length_cons, and_true]; omega
    · simp only [insertMqMsg, c, if_false, sumMsgBytes, List.length_cons]; omega
--nohint sp
--nohint sl
theorem sz2 (s : MqState) (p n : Nat) (hv : ValidMq s) (h1 : ¬ (decide (32768 ≤ p) || decide (s.mqMsgSize < n)) = true) (h2 : ¬ s.mqMaxMsg ≤ s.msgs.length) : s.curBytes + n ≤ s.mqMaxMsg * s.mqMsgSize := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
  have a := sz s n hv (by omega) (by omega); have b := hv.2.2.2.2.2.1; omega
--stepalt exact sz2 _ _ _ hv0 (by assumption) (by assumption)

theorem step_ok (s : MqState) (op : MqOp) (h : ValidMq s) : ValidMq (stepMq s op) := by
  have hv0 := h
  simp only [ValidMq] at h
  cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMq]); (repeat' apply And.intro) <;> first | omega | (exact sz2 _ _ _ hv0 (by assumption) (by assumption)) | grind [ValidMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2] | grind (splits := 20) [ValidMq, Option.isSome, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2] | (simp_all; done) | ((cases hq0 : s.lastReceived) <;> simp_all [Option.isSome] <;> grind [ValidMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]) | ((cases hq0 : s.lastReceived) <;> grind [ValidMq, Option.isSome, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]) | (simp_all [Option.isSome]; grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]) | grind (splits := 25) (ematch := 10) [ValidMq, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]))
theorem run_ok (ops : List MqOp) : ∀ s, ValidMq s → ValidMq (runMq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem px1 (s : MqState) (o : MqOp) : (stepMq s o).mqMaxMsg = s.mqMaxMsg ∧ (stepMq s o).mqMsgSize = s.mqMsgSize := by
  cases o <;> simp only [stepMq] <;> (repeat' split) <;> exact ⟨rfl, rfl⟩
theorem px (ops : List MqOp) : ∀ s : MqState, (runMq s ops).mqMaxMsg = s.mqMaxMsg ∧ (runMq s ops).mqMsgSize = s.mqMsgSize := by
  induction ops with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons o t ih => intro s; have a := px1 s o; have b := ih (stepMq s o); exact ⟨b.1.trans a.1, b.2.trans a.2⟩
theorem ivq (a b : Nat) (ha : 0 < a) (hb : 0 < b) : ValidMq (initMq a b) := by
  simp [ValidMq, initMq, StrictPrioFifo, sumMsgBytes]; omega
theorem rvq (a b : Nat) (ops : List MqOp) (ha : 0 < a) (hb : 0 < b) : (runMq (initMq a b) ops).mqMaxMsg = a ∧ (runMq (initMq a b) ops).mqMsgSize = b := by
  have q := px ops (initMq a b); refine ⟨q.1.trans ?_, q.2.trans ?_⟩ <;> simp [initMq] <;> omega
--nohint px1
--nohint px

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMq, initMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]; done) | grind [ValidMq, initMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2] | (simp [ValidMq, initMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]; omega))
  · (simp_all [insertMqMsg, sumMsgBytes, StrictPrioFifo, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]; done)
  · (simp_all [insertMqMsg, sumMsgBytes, StrictPrioFifo, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]; done)
  · grind [ValidMq, stepMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]
  · grind [ValidMq, stepMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]
  · rename_i a b ops ha hb
    have v := run_ok ops _ (ivq a b ha hb); have q := rvq a b ops ha hb
    have := v.2.2.1; rw [q.1] at this; exact this
  · rename_i a b ops ha hb
    exact (run_ok ops _ (ivq a b ha hb)).2.2.2.2.2.1
  · rename_i a b ops ha hb
    have v := run_ok ops _ (ivq a b ha hb); have q := rvq a b ops ha hb
    have := v.2.2.2.2.2.2.1; rw [q.1, q.2] at this; exact this
  · rename_i a b ops ha hb
    exact (run_ok ops _ (ivq a b ha hb)).2.2.2.2.2.2.2.1
  · grind [ValidMq, stepMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]
  · grind [ValidMq, stepMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]
  · grind [ValidMq, stepMq, insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]
  · (simp_all [insertMqMsg, sumMsgBytes, StrictPrioFifo, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]; done)
  · (simp_all [insertMqMsg, sumMsgBytes, StrictPrioFifo, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]; done)
  · (simp_all [insertMqMsg, sumMsgBytes, StrictPrioFifo, initMq, stepMq, runMq, ValidMq, mqWitnessTrace, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMq]) <;> (repeat' split) <;> first | rfl | grind [insertMqMsg, sumMsgBytes, StrictPrioFifo, sumMsgBytes_append, insertMqMsg_ins_len, insertMqMsg_ins, sumMsgBytes_insertMqMsg, StrictPrioFifo_so, StrictPrioFifo_st, StrictPrioFifo_sa, insertMqMsg_mem, sumMsgBytes_app_add, im, ss, st, sz, si, sz2]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
