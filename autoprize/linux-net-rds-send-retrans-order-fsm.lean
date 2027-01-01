/-
  AutoPrize (autoprize.org), problem linux-net-rds-send-retrans-order-fsm
  Accepted 2026-12-31, proof id 59696, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem listBytes_append (l m : List RdsMsg) : listBytes (l ++ m) = listBytes l + listBytes m := by
  induction l <;> first | grind [listBytes] | grind (splits := 20) [listBytes, Option.isSome]
theorem allGt_cat (k : Nat) (l m : List RdsMsg) : allGt k (l ++ m) ↔ allGt k l ∧ allGt k m := by
  induction l <;> first | grind [allGt] | grind (splits := 20) [allGt, Option.isSome]
theorem allGt_ge_seq (k : Nat) (l : List RdsMsg) (e : RdsMsg) (h : allGt k l) (hm : e ∈ l) : k ≤ e.seq := by
  induction l <;> first | grind [allGt] | grind (splits := 20) [allGt, Option.isSome]
theorem allSeqLt_cat (k : Nat) (l m : List RdsMsg) : allSeqLt k (l ++ m) ↔ allSeqLt k l ∧ allSeqLt k m := by
  induction l <;> first | grind [allSeqLt] | grind (splits := 20) [allSeqLt, Option.isSome]
theorem allSeqLt_mono (k j : Nat) (l : List RdsMsg) (h : allSeqLt k l) (hj : k ≤ j) : allSeqLt j l := by
  induction l <;> first | grind [allSeqLt] | grind (splits := 20) [allSeqLt, Option.isSome]
theorem allSeqLt_lt_seq (k : Nat) (l : List RdsMsg) (e : RdsMsg) (h : allSeqLt k l) (hm : e ∈ l) : e.seq < k := by
  induction l <;> first | grind [allSeqLt] | grind (splits := 20) [allSeqLt, Option.isSome]
theorem allSeqLt_gp (bound : Nat) (l : List RdsMsg) : allSeqLt bound l ↔ ∀ x ∈ l, (x.seq < bound) := by
  induction l <;> first | grind [allSeqLt] | grind (splits := 20) [allSeqLt, Option.isSome]
theorem listBytes_app_add  (l m : List RdsMsg) : listBytes  (l ++ m) = listBytes  l + listBytes  m := by
  induction l <;> first | grind [listBytes] | grind (splits := 20) [listBytes, Option.isSome]
theorem ag (x : Nat) (l : List RdsMsg) : allGt x l ↔ ∀ m ∈ l, x < m.seq := by
  induction l with
  | nil => simp [allGt]
  | cons a t ih => simp only [allGt, ih, List.forall_mem_cons]
theorem al (x : Nat) (l : List RdsMsg) : allSeqLt x l ↔ ∀ m ∈ l, m.seq < x := by
  induction l with
  | nil => simp [allSeqLt]
  | cons a t ih => simp only [allSeqLt, ih, List.forall_mem_cons]
theorem sp (l : List RdsMsg) : strictAscSeq l ↔ l.Pairwise (fun a b => a.seq < b.seq) := by
  induction l with
  | nil => simp [strictAscSeq]
  | cons a t ih => simp only [strictAscSeq, ih, ag, List.pairwise_cons]
theorem la (l q : List RdsMsg) : listBytes (l ++ q) = listBytes l + listBytes q := by
  induction l with
  | nil => simp [listBytes]
  | cons a t ih => simp only [List.cons_append, listBytes, ih]; omega
theorem lf (k : Nat) (l : List RdsMsg) : listBytes (l.filter (fun m => decide (m.seq ≤ k))) + listBytes (l.filter (fun m => decide (k < m.seq))) = listBytes l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases c : a.seq ≤ k
    · have d : ¬ k < a.seq := by omega
      simp only [List.filter_cons, c, d, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, listBytes]; omega
    · have d : k < a.seq := by omega
      simp only [List.filter_cons, c, d, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, listBytes]; omega
theorem step_ok (s : RdsSendState) (op : RdsSendOp) (h : ValidRdsSend s) : ValidRdsSend (stepRdsSend s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [sp] at h2; rw [al] at h3
  cases op with
  | enqueue b =>
    simp only [stepRdsSend]; split
    · exact h0
    · rename_i cu; split
      · exact h0
      · rename_i c; simp at c cu
        refine ⟨h1, ?_, ?_, ?_, fun q => by simp [cu] at q, ?_⟩ <;> dsimp only
        · rw [sp, ← List.append_assoc, List.pairwise_append]
          exact ⟨h2, by simp, fun x hx y hy => by rw [List.mem_singleton.1 hy]; exact h3 x hx⟩
        · rw [al, ← List.append_assoc]; intro x hx; rcases List.mem_append.1 hx with hx | hx
          · have := h3 x hx; omega
          · rw [List.mem_singleton.1 hx]; exact Nat.lt_succ_self _
        · rw [la]; simp only [listBytes]; omega
        · rw [la]; simp only [listBytes]; omega
  | xmitOne =>
    simp only [stepRdsSend]; split
    · exact h0
    · rename_i cu; split
      · exact h0
      · split
        · exact h0
        · rename_i _ m r e; simp at cu
          rw [e] at h2 h3 h4 h6; simp only [listBytes] at h4 h6
          refine ⟨h1, ?_, ?_, ?_, fun q => by simp [cu] at q, ?_⟩ <;> dsimp only
          · rw [sp, List.append_assoc]; exact h2
          · rw [al, List.append_assoc]; exact h3
          · rw [la]; simp only [listBytes]; omega
          · rw [la]; simp only [listBytes]; omega
  | rxAck k =>
    simp only [stepRdsSend]; split
    · exact h0
    · rename_i cu; split
      · exact h0
      · simp at cu; have f := lf k s.retrans
        have sb : ((s.retrans.filter (fun m => decide (k < m.seq))) ++ s.queued).Sublist (s.retrans ++ s.queued) := List.Sublist.append List.filter_sublist (List.Sublist.refl _)
        refine ⟨h1, ?_, ?_, ?_, fun q => by simp [cu] at q, ?_⟩ <;> dsimp only
        · rw [sp]; exact h2.sublist sb
        · rw [al]; exact fun x hx => h3 x (sb.subset hx)
        · omega
        · omega
  | setCongested b => simp only [stepRdsSend]; split <;> exact h0
  | connReset =>
    simp only [stepRdsSend]; split
    · exact h0
    · rename_i cu; simp at cu
      refine ⟨h1, ?_, ?_, ?_, fun q => by simp [cu] at q, ?_⟩ <;> dsimp only
      · rw [sp]; exact h2
      · rw [al]; exact h3
      · rw [la]; simp only [listBytes]; omega
      · rw [la]; simp only [listBytes]; omega
  | connTeardown =>
    simp only [stepRdsSend]; split
    · exact h0
    · refine ⟨h1, trivial, trivial, Nat.zero_le _, fun _ => ⟨rfl, rfl⟩, ?_⟩
      dsimp only [listBytes]; omega
--nohint ag
--nohint al
--nohint sp
--nohint la
--nohint lf


theorem run_ok (ops : List RdsSendOp) : ∀ s, ValidRdsSend s → ValidRdsSend (runRdsSend s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidRdsSend (initRdsSend cap) := by
  first | (simp [ValidRdsSend, initRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done) | grind [ValidRdsSend, initRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add] | (simp [ValidRdsSend, initRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; omega)
theorem reach_ok (cap : Nat) (ops : List RdsSendOp) : ValidRdsSend (runRdsSend (initRdsSend cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runRdsSend (initRdsSend cap) ops

theorem dn (s : RdsSendState) (o : RdsSendOp) (h : s.connUp = false) : (stepRdsSend s o).connUp = false ∧ (stepRdsSend s o).retrans = s.retrans ∧ (stepRdsSend s o).queued = s.queued := by
  cases o <;> simp only [stepRdsSend, h, Bool.not_false, if_true] <;> exact ⟨trivial, trivial, trivial⟩
theorem dr (ops : List RdsSendOp) : ∀ s : RdsSendState, s.connUp = false → (runRdsSend s ops).retrans = s.retrans ∧ (runRdsSend s ops).queued = s.queued := by
  induction ops with
  | nil => intro s _; exact ⟨rfl, rfl⟩
  | cons o t ih => intro s h; have d := dn s o h; have i := ih _ d.1; exact ⟨i.1.trans d.2.1, i.2.trans d.2.2⟩
--nohint dn

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRdsSend, initRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done) | grind [ValidRdsSend, initRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add] | (simp [ValidRdsSend, initRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; omega))
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (simp_all [listBytes, allGt, strictAscSeq, allSeqLt, initRdsSend, stepRdsSend, runRdsSend, ValidRdsSend, rdsWitnessOps, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidRdsSend, stepRdsSend, Option.isSome, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add] <;> grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
  · rename_i s k h _
    exact (step_ok s _ h).2.1
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]
       | cons op t ih =>
         simp only [runRdsSend] at *
         have h1 := ih (stepRdsSend s op)
         cases op <;> simp only [stepRdsSend] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
  · rename_i s o h c
    exact (dr o s c).1.trans (h.2.2.2.2.1 c).1
  · rename_i s o h c
    exact (dr o s c).2.trans (h.2.2.2.2.1 c).2
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]
       | cons op t ih =>
         simp only [runRdsSend] at *
         have h1 := ih (stepRdsSend s op)
         cases op <;> simp only [stepRdsSend] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | grind [runRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]
       | cons op t ih =>
         simp only [runRdsSend] at *
         have h1 := ih (stepRdsSend s op)
         cases op <;> simp only [stepRdsSend] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRdsSend, listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRdsSend]) <;> (repeat' split) <;> first | rfl | grind [listBytes, allGt, strictAscSeq, allSeqLt, listBytes_append, allGt_cat, allGt_ge_seq, allSeqLt_cat, allSeqLt_mono, allSeqLt_lt_seq, allSeqLt_gp, listBytes_app_add]))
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
  · decide +kernel
  · decide +kernel
