/-
  AutoPrize (autoprize.org), problem linux-net-rds-send-credit-conservation-retrans-ord
  Accepted 2026-12-31, proof id 61171, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumCredits_append (l m : List RdsMsg) : sumCredits (l ++ m) = sumCredits l + sumCredits m := by
  induction l <;> first | grind [sumCredits] | grind (splits := 20) [sumCredits, Option.isSome]
theorem StrictlySortedSeq_so (a : RdsMsg) (l : List RdsMsg) : StrictlySortedSeq (a :: l) ↔ (∀ x ∈ l, a.seq < x.seq) ∧ StrictlySortedSeq l := by
  induction l generalizing a <;> first | grind [StrictlySortedSeq] | grind (splits := 20) [StrictlySortedSeq, Option.isSome]
theorem StrictlySortedSeq_st (a : RdsMsg) (l : List RdsMsg) (h : StrictlySortedSeq (a :: l)) : StrictlySortedSeq l := by
  induction l <;> first | grind [StrictlySortedSeq] | grind (splits := 20) [StrictlySortedSeq, Option.isSome]
theorem StrictlySortedSeq_sa (b : RdsMsg) (l : List RdsMsg) (h : StrictlySortedSeq l) (h2 : ∀ x ∈ l, x.seq < b.seq) : StrictlySortedSeq (l ++ [b]) := by
  induction l <;> first | grind [StrictlySortedSeq, StrictlySortedSeq_so] | grind (splits := 20) [StrictlySortedSeq, StrictlySortedSeq_so, Option.isSome]
theorem sumCredits_app_add  (l m : List RdsMsg) : sumCredits  (l ++ m) = sumCredits  l + sumCredits  m := by
  induction l <;> first | grind [sumCredits] | grind (splits := 20) [sumCredits, Option.isSome]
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
theorem sumCredits_ml_hh  (l : List RdsMsg) (e : RdsMsg) (h : e ∈ l) : sumCredits  [e] ≤ sumCredits  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumCredits]; omega
                    · have := ih g; simp only [sumCredits] at *; omega
grind_pattern sumCredits_ml_hh => sumCredits  l, e ∈ l
theorem StrictlySortedSeq_pw_hh (l : List RdsMsg) : StrictlySortedSeq l ↔ l.Pairwise (fun uu vv => uu.seq < vv.seq) := by
  induction l with
  | nil => simp [StrictlySortedSeq]
  | cons a t ih => first | (simp only [StrictlySortedSeq, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [StrictlySortedSeq]
    | cons c u =>
      simp only [StrictlySortedSeq] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem StrictlySortedSeq_sl_hh (l m : List RdsMsg) (h : m.Sublist l) (h2 : StrictlySortedSeq l) : StrictlySortedSeq m := by
  rw [StrictlySortedSeq_pw_hh] at *; exact h2.sublist h
theorem StrictlySortedSeq_tail_sq (l : List RdsMsg) (h : StrictlySortedSeq l) : StrictlySortedSeq l.tail := StrictlySortedSeq_sl_hh _ _ (List.tail_sublist _) h
theorem StrictlySortedSeq_dropLast_sq (l : List RdsMsg) (h : StrictlySortedSeq l) : StrictlySortedSeq l.dropLast := StrictlySortedSeq_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem ss (l : List RdsMsg) : StrictlySortedSeq l ↔ l.Pairwise (fun a b => a.seq < b.seq) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih =>
    cases r with
    | nil => exact ⟨fun _ => List.pairwise_singleton _ _, fun _ => trivial⟩
    | cons b t =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have q := ih.1 h.2; refine List.pairwise_cons.2 ⟨fun x m => ?_, q⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact h.1
        · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 q).1 x m)
      · have q := List.pairwise_cons.1 h; exact ⟨q.1 b (by simp), ih.2 q.2⟩
theorem sa (l r : List RdsMsg) : sumCredits (l ++ r) = sumCredits l + sumCredits r := by
  induction l with
  | nil => simp [sumCredits]
  | cons a t ih => simp only [List.cons_append, sumCredits, ih]; omega
theorem sf (p : RdsMsg → Bool) (l : List RdsMsg) : sumCredits (l.filter p) + sumCredits (l.filter (fun m => !(p m))) = sumCredits l := by
  induction l with
  | nil => rfl
  | cons a t ih => cases e : p a <;> simp only [List.filter_cons, e, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, sumCredits] <;> omega
theorem lq (l : List RdsMsg) (a : Nat) (h : l ≠ []) : ∃ m ∈ l, lastSeqAux a l = m.seq := by
  induction l generalizing a with
  | nil => exact absurd rfl h
  | cons b t ih =>
    cases t with
    | nil => exact ⟨b, by simp, rfl⟩
    | cons c u => obtain ⟨m, h1, h2⟩ := ih b.seq (by simp); exact ⟨m, List.mem_cons_of_mem _ h1, h2⟩
theorem ini (b : Nat) : ValidRds (initRds b) := ⟨Nat.le_max_left _ _, rfl, Nat.zero_lt_one, trivial, trivial, fun m k => (by cases k), fun m k => (by cases k), fun m k => (by cases k)⟩
theorem step_ok (s : RdsSendState) (o : RdsSendOp) (h : ValidRds s) : ValidRds (stepRds s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; have p4 := (ss _).1 h4; have p5 := (ss _).1 h5
  cases o with
  | queueMsg c =>
    simp only [stepRds]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq, decide_eq_true_eq] at z
      refine ⟨h1, h2, Nat.lt_succ_of_lt h3, h4, (ss _).2 (List.pairwise_append.2 ⟨p5, List.pairwise_singleton _ _, fun a m b n => ?_⟩), fun m k => ?_, fun m k => ?_, fun r k q n => ?_⟩
      · rw [List.mem_singleton.1 n]; exact (h7 a m).2.2.2
      · have := h6 m k; exact ⟨this.1, this.2.1, this.2.2.1, Nat.lt_succ_of_lt this.2.2.2⟩
      · rcases List.mem_append.1 k with k | k
        · have := h7 m k; exact ⟨this.1, this.2.1, this.2.2.1, Nat.lt_succ_of_lt this.2.2.2⟩
        · rw [List.mem_singleton.1 k]; dsimp only; omega
      · rcases List.mem_append.1 n with n | n
        · exact h8 r k q n
        · rw [List.mem_singleton.1 n]; exact (h6 r k).2.2.2
  | xmitNext =>
    simp only [stepRds]; split
    · exact h
    · rename_i m r e; rw [e] at p5 h7 h8; have q5 := List.pairwise_cons.1 p5; split
      · exact h
      · refine ⟨h1, ?_, h3, (ss _).2 (List.pairwise_append.2 ⟨p4, List.pairwise_singleton _ _, fun a k b n => ?_⟩), (ss _).2 q5.2, fun x k => ?_, fun x k => h7 x (List.mem_cons_of_mem _ k), fun x k q n => ?_⟩
        · dsimp only; rw [sa]; simp only [sumCredits]; omega
        · rw [List.mem_singleton.1 n]; exact h8 a k m (by simp)
        · rcases List.mem_append.1 k with k | k
          · exact h6 x k
          · rw [List.mem_singleton.1 k]; exact h7 m (by simp)
        · rcases List.mem_append.1 k with k | k
          · exact h8 x k q (List.mem_cons_of_mem _ n)
          · rw [List.mem_singleton.1 k]; exact q5.1 q n
  | recvAck a =>
    simp only [stepRds]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, List.isEmpty_iff, decide_eq_true_eq] at z; split
      · exact h
      · rename_i y; obtain ⟨l, l1, l2⟩ := lq s.retransQueue 0 z.1; have E : Nat.min a (lastSeqAux 0 s.retransQueue) ≤ l.seq := by rw [l2]; exact Nat.min_le_right _ _
        generalize Nat.min a (lastSeqAux 0 s.retransQueue) = e at *
        have F := sf (fun m => decide (m.seq ≤ e)) s.retransQueue
        refine ⟨h1, by dsimp only at F ⊢; omega, Nat.lt_of_le_of_lt E (h6 l l1).2.2.2, (ss _).2 (p4.sublist List.filter_sublist), h5, fun m k => ?_, fun m k => ?_, fun r k => h8 r (List.mem_filter.1 k).1⟩
        · have k := List.mem_filter.1 k; have w := h6 m k.1; have k2 := k.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at k2; exact ⟨w.1, w.2.1, Nat.lt_of_not_le k2, w.2.2.2⟩
        · have w := h7 m k; exact ⟨w.1, w.2.1, Nat.lt_of_le_of_lt E (h8 l l1 m k), w.2.2.2⟩
  | requeueRetrans =>
    refine ⟨h1, h2, h3, trivial, (ss _).2 (List.pairwise_append.2 ⟨p4, p5, h8⟩), fun m k => (by cases k), fun m k => ?_, fun m k => (by cases k)⟩
    rcases List.mem_append.1 k with k | k
    · exact h6 m k
    · exact h7 m k
theorem tc (s : RdsSendState) (a : Nat) : (stepRds s (.recvAck a)).totalCredits = s.totalCredits := by
  simp only [stepRds]; split
  · rfl
  · split <;> rfl
--nohint ss
--nohint sa
--nohint sf
--nohint lq
--nohint ini
--nohint tc



theorem run_ok (ops : List RdsSendOp) : ∀ s, ValidRds s → ValidRds (runRds s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _)
  · (simp_all [StrictlySortedSeq, sumCredits, lastSeqAux, initRds, stepRds, runRds, ValidRds, rdsWitness, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]; done)
  · (simp_all [StrictlySortedSeq, sumCredits, lastSeqAux, initRds, stepRds, runRds, ValidRds, rdsWitness, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]; done)
  · (simp_all [StrictlySortedSeq, sumCredits, lastSeqAux, initRds, stepRds, runRds, ValidRds, rdsWitness, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]; done)
  · (simp_all [StrictlySortedSeq, sumCredits, lastSeqAux, initRds, stepRds, runRds, ValidRds, rdsWitness, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]; done)
  · grind [ValidRds, stepRds, StrictlySortedSeq, sumCredits, lastSeqAux, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]
  · rename_i s a h; have := (step_ok s (.recvAck a) h).2.1; rw [tc] at this; omega
  · grind [ValidRds, stepRds, StrictlySortedSeq, sumCredits, lastSeqAux, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]
  · grind [ValidRds, stepRds, StrictlySortedSeq, sumCredits, lastSeqAux, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]
  · (simp_all [StrictlySortedSeq, sumCredits, lastSeqAux, initRds, stepRds, runRds, ValidRds, rdsWitness, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]; done)
  · rfl
  · (simp_all [StrictlySortedSeq, sumCredits, lastSeqAux, initRds, stepRds, runRds, ValidRds, rdsWitness, sumCredits_append, StrictlySortedSeq_so, StrictlySortedSeq_st, StrictlySortedSeq_sa, sumCredits_app_add, StrictlySortedSeq_tail_sq, StrictlySortedSeq_dropLast_sq]; done)
  · rename_i h; exact (step_ok _ .requeueRetrans h).2.2.2.2.1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
