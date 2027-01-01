/-
  AutoPrize (autoprize.org), problem linux-net-tcp-rack-tlp-xmit-loss-fsm
  Accepted 2026-12-31, proof id 60246, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPkt_mem (k : Nat) (l : List RackPkt) (e : RackPkt) (h : findPkt k l = some e) : e ∈ l ∧ e.seq = k := by
  induction l <;> first | grind [findPkt] | grind (splits := 20) [findPkt, Option.isSome]
theorem findPkt_none (k : Nat) (l : List RackPkt) (h : findPkt k l = none) : ∀ e ∈ l, e.seq ≠ k := by
  induction l <;> first | grind [findPkt] | grind (splits := 20) [findPkt, Option.isSome]
theorem findPkt_isNone (k : Nat) (l : List RackPkt) (h : (findPkt k l).isSome = false) : findPkt k l = none := by
  induction l <;> first | grind [findPkt, Option.isSome] | grind (splits := 20) [findPkt, Option.isSome, Option.isSome]
theorem applyAckAndLoss_len_le (ackSeq xt es now reoWnd : Nat) (l : List RackPkt) : (applyAckAndLoss ackSeq xt es now reoWnd l).length ≤ l.length := by
  induction l <;> first | grind [applyAckAndLoss] | grind (splits := 20) [applyAckAndLoss, Option.isSome]
theorem applyAckAndLoss_len_eq (ackSeq xt es now reoWnd : Nat) (l : List RackPkt) : (applyAckAndLoss ackSeq xt es now reoWnd l).length = l.length := by
  induction l <;> first | grind [applyAckAndLoss] | grind (splits := 20) [applyAckAndLoss, Option.isSome]
theorem retransmitPkt_len_le (seq now : Nat) (l : List RackPkt) : (retransmitPkt seq now l).length ≤ l.length := by
  induction l <;> first | grind [retransmitPkt] | grind (splits := 20) [retransmitPkt, Option.isSome]
theorem retransmitPkt_len_eq (seq now : Nat) (l : List RackPkt) : (retransmitPkt seq now l).length = l.length := by
  induction l <;> first | grind [retransmitPkt] | grind (splits := 20) [retransmitPkt, Option.isSome]
theorem findPkt_gs (seq : Nat) (l : List RackPkt) (x : RackPkt) (h : findPkt seq l = some x) : x ∈ l ∧ (x.seq == seq) := by
  induction l <;> first | grind [findPkt] | grind (splits := 20) [findPkt, Option.isSome]
theorem findPkt_gn (seq : Nat) (l : List RackPkt) (h : findPkt seq l = none) : ∀ x ∈ l, ¬(x.seq == seq) := by
  induction l <;> first | grind [findPkt] | grind (splits := 20) [findPkt, Option.isSome]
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
theorem retransmitPkt_yw (seq0 now0 : Nat) (l : List RackPkt) (x : RackPkt) (h : x ∈ retransmitPkt seq0 now0 l) : x ∈ l ∨ ∃ y ∈ l, y.seq = seq0 ∧ x = (fun w1 : RackPkt => { w1 with xmitTs := now0, lost := false, retransmitted := true }) y := by
  induction l with
  | nil => simp [retransmitPkt] at h
  | cons a0 t ih => simp only [retransmitPkt] at h; grind
theorem retransmitPkt_yz_hh (seq0 now0 : Nat) (l : List RackPkt) (h : ∀ y ∈ l, y.seq ≠ seq0) : retransmitPkt seq0 now0 l = l := by
  induction l with
  | nil => simp [retransmitPkt]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [retransmitPkt, *]
theorem retransmitPkt_seq_yk_hh (seq0 now0 : Nat) (l : List RackPkt) (hf : ∀ y, ((fun w1 : RackPkt => { w1 with xmitTs := now0, lost := false, retransmitted := true }) y).seq = y.seq) (hn : (l.map (·.seq)).Nodup) (x : RackPkt) (h : x ∈ retransmitPkt seq0 now0 l) : (x ∈ l ∧ x.seq ≠ seq0) ∨ ∃ y ∈ l, y.seq = seq0 ∧ x = (fun w1 : RackPkt => { w1 with xmitTs := now0, lost := false, retransmitted := true }) y := by
  induction l with
  | nil => simp [retransmitPkt] at h
  | cons a0 t ih => have hz := retransmitPkt_yz_hh seq0 now0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [retransmitPkt] at h; grind
theorem retransmitPkt_findPkt_fs (seq0 now0 : Nat) (l : List RackPkt) (hf : ∀ y, ((fun w1 : RackPkt => { w1 with xmitTs := now0, lost := false, retransmitted := true }) y).seq = y.seq) : findPkt seq0 (retransmitPkt seq0 now0 l) = (findPkt seq0 l).map (fun w1 : RackPkt => { w1 with xmitTs := now0, lost := false, retransmitted := true }) := by
  induction l with
  | nil => simp [retransmitPkt, findPkt]
  | cons a0 t ih => by_cases c : a0.seq = seq0 <;> simp [retransmitPkt, findPkt, c, hf, ih]
theorem retransmitPkt_findPkt_fo (seq0 now0 : Nat) (l : List RackPkt) (j : Nat) (hf : ∀ y, ((fun w1 : RackPkt => { w1 with xmitTs := now0, lost := false, retransmitted := true }) y).seq = y.seq) (hj : j ≠ seq0) : findPkt j (retransmitPkt seq0 now0 l) = findPkt j l := by
  induction l with
  | nil => simp [retransmitPkt, findPkt]
  | cons a0 t ih => by_cases c : a0.seq = seq0 <;> by_cases c2 : a0.seq = j <;> first | (simp [retransmitPkt, findPkt, c, c2, hf, ih]; done) | (simp [retransmitPkt, findPkt, c, c2, hf, ih] <;> simp_all; done) | grind [retransmitPkt, findPkt]
theorem findPkt_pk_hh (seq0 : Nat) (l : List RackPkt) (e : RackPkt) (h : findPkt seq0 l = some e) : e ∈ l ∧ (e.seq == seq0) := by
  induction l generalizing e with
  | nil => simp [findPkt] at h
  | cons a0 t ih => first | grind [findPkt] | (simp only [findPkt] at h; (repeat' split at h) <;> grind)
grind_pattern findPkt_pk_hh => findPkt seq0 l, some e
theorem findPkt_pk (seq0 : Nat) (l : List RackPkt) (e : RackPkt) (h : findPkt seq0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPkt] at h
  | cons a0 t ih => first | grind [findPkt] | (simp only [findPkt] at h; (repeat' split at h) <;> grind)
theorem highestUnacked_pk_hh  (l : List RackPkt) (e : RackPkt) (h : highestUnacked  l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [highestUnacked] at h
  | cons a0 t ih => first | grind [highestUnacked] | (simp only [highestUnacked] at h; (repeat' split at h) <;> grind)
grind_pattern highestUnacked_pk_hh => highestUnacked  l, some e
theorem highestUnacked_pk  (l : List RackPkt) (e : RackPkt) (h : highestUnacked  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [highestUnacked] at h
  | cons a0 t ih => first | grind [highestUnacked] | (simp only [highestUnacked] at h; (repeat' split at h) <;> grind)
--auto
def G (now nx : Nat) (p : RackPkt) : Prop := 1 ≤ p.seq ∧ p.seq < nx ∧ p.xmitTs ≤ now ∧ (p.acked = true → p.lost = false)
theorem pv (now nx : Nat) (l : List RackPkt) : pktsValid now nx l ↔ (∀ p ∈ l, G now nx p) ∧ (l.map (·.seq)).Pairwise (· < ·) := by
  induction l with
  | nil => simp [pktsValid]
  | cons a t ih => cases t with
    | nil => simp [pktsValid, G]
    | cons b r =>
      constructor
      · intro h; have q := ih.1 h.2.2.2.2; refine ⟨fun p m => ?_, ?_⟩
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; have := (q.1 b (by simp)).2.1; exact ⟨h.1, Nat.lt_trans h.2.1 this, h.2.2.1, h.2.2.2.1⟩
          · exact q.1 p m
        · rw [List.map_cons, List.pairwise_cons]; refine ⟨fun y m => ?_, q.2⟩
          rcases List.mem_cons.1 m with m | m
          · rw [m]; exact h.2.1
          · have q2 := q.2; rw [List.map_cons, List.pairwise_cons] at q2; exact Nat.lt_trans h.2.1 (q2.1 y m)
      · rintro ⟨h, g⟩; rw [List.map_cons, List.pairwise_cons] at g; have k := h a (by simp)
        exact ⟨k.1, g.1 b.seq (by simp), k.2.2.1, k.2.2.2, ih.2 ⟨fun p m => h p (List.mem_cons_of_mem _ m), g.2⟩⟩
theorem mo (n n' x : Nat) (l : List RackPkt) (e : n ≤ n') (h : pktsValid n x l) : pktsValid n' x l := by
  rw [pv] at h ⊢; exact ⟨fun p m => have q := h.1 p m; ⟨q.1, q.2.1, Nat.le_trans q.2.2.1 e, q.2.2.2⟩, h.2⟩
theorem sn (n n' x : Nat) (l : List RackPkt) (e : n ≤ n') (o : 1 ≤ x) (h : pktsValid n x l) : pktsValid n' (x + 1) (l ++ [{ seq := x, xmitTs := n', acked := false, lost := false, retransmitted := false }]) := by
  rw [pv] at h ⊢; refine ⟨fun p m => ?_, ?_⟩
  · rcases List.mem_append.1 m with m | m
    · have q := h.1 p m; exact ⟨q.1, Nat.lt_succ_of_lt q.2.1, Nat.le_trans q.2.2.1 e, q.2.2.2⟩
    · rw [List.mem_singleton.1 m]; exact ⟨o, Nat.lt_succ_self _, Nat.le_refl _, fun _ => rfl⟩
  · rw [List.map_append, List.pairwise_append]; refine ⟨h.2, by simp, fun a m b k => ?_⟩
    obtain ⟨p, m, r⟩ := List.mem_map.1 m; have k : b = x := by simpa using k
    rw [k, ← r]; exact (h.1 p m).2.1
theorem ak (a xt es n w nw nw' x : Nat) (l : List RackPkt) (e : nw ≤ nw') (h : pktsValid nw x l) : pktsValid nw' x (applyAckAndLoss a xt es n w l) := by
  have M : ∀ l : List RackPkt, (applyAckAndLoss a xt es n w l).map (·.seq) = l.map (·.seq) := by
    intro l; induction l with
    | nil => rfl
    | cons p t ih => simp only [applyAckAndLoss, List.map_cons, ih]; congr 1; repeat' split
                     all_goals rfl
  have K : ∀ l : List RackPkt, (∀ p ∈ l, G nw x p) → ∀ p ∈ applyAckAndLoss a xt es n w l, G nw' x p := by
    intro l; induction l with
    | nil => intro _ p m; cases m
    | cons p t ih =>
      intro g q m; simp only [applyAckAndLoss] at m; rcases List.mem_cons.1 m with m | m
      · have k := g p (by simp); have k3 := Nat.le_trans k.2.2.1 e; rw [m]
        have k1 : G nw' x (if (p.seq == a) = true then { p with acked := true, lost := false } else p) := by
          split
          · exact ⟨k.1, k.2.1, k3, fun _ => rfl⟩
          · exact ⟨k.1, k.2.1, k3, k.2.2.2⟩
        generalize (if (p.seq == a) = true then { p with acked := true, lost := false } else p) = r at k1 ⊢
        split
        · rename_i z; refine ⟨k1.1, k1.2.1, k1.2.2.1, fun y => ?_⟩; have y : r.acked = true := y
          simp only [rackMarksLost, y] at z; cases z
        · exact k1
      · exact ih (fun p m => g p (List.mem_cons_of_mem _ m)) q m
  rw [pv] at h ⊢; exact ⟨K l h.1, by rw [M]; exact h.2⟩
theorem rt (a nw nw' x : Nat) (l : List RackPkt) (e : nw ≤ nw') (h : pktsValid nw x l) : pktsValid nw' x (retransmitPkt a nw' l) := by
  have M : ∀ l : List RackPkt, (retransmitPkt a nw' l).map (·.seq) = l.map (·.seq) := by
    intro l; induction l with
    | nil => rfl
    | cons p t ih => simp only [retransmitPkt]; split
                     · rfl
                     · simp only [List.map_cons, ih]
  have K : ∀ l : List RackPkt, (∀ p ∈ l, G nw x p) → ∀ p ∈ retransmitPkt a nw' l, G nw' x p := by
    intro l; induction l with
    | nil => intro _ p m; cases m
    | cons p t ih =>
      intro g q m; have W : ∀ q ∈ p :: t, G nw' x q := fun q m => have k := g q m; ⟨k.1, k.2.1, Nat.le_trans k.2.2.1 e, k.2.2.2⟩
      have k := g p (by simp); simp only [retransmitPkt] at m; split at m <;> rcases List.mem_cons.1 m with m | m
      · rw [m]; exact ⟨k.1, k.2.1, Nat.le_refl _, fun _ => rfl⟩
      · exact W q (List.mem_cons_of_mem _ m)
      · rw [m]; exact W p (by simp)
      · exact ih (fun p m => g p (List.mem_cons_of_mem _ m)) q m
  rw [pv] at h ⊢; exact ⟨K l h.1, by rw [M]; exact h.2⟩
theorem fp (a : Nat) (l : List RackPkt) (p : RackPkt) (h : findPkt a l = some p) : p ∈ l := by
  induction l with
  | nil => cases h
  | cons b t ih => simp only [findPkt] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem hu (l : List RackPkt) : ∀ p, highestUnacked l = some p → p ∈ l := by
  induction l with
  | nil => intro p h; cases h
  | cons b t ih => intro p h; simp only [highestUnacked] at h; split at h
                   · rename_i q e; cases h; exact List.mem_cons_of_mem _ (ih _ e)
                   · split at h
                     · cases h; simp
                     · cases h
--nohint G
--nohint pv
--nohint mo
--nohint sn
--nohint ak
--nohint rt
--nohint fp
--nohint hu

set_option maxHeartbeats 0 in
theorem step_ok (s : RackState) (op : RackOp) (h : ValidRack s) : ValidRack (stepRack s op) := by
  simp only [ValidRack] at h
  cases op <;> (try simp only [stepRack]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRack]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact sn _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.1 h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact mo _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i p e _ _; have q := ((pv _ _ _).1 h.2.2.2.2.2.1).1 p (fp _ _ _ e); exact Nat.le_trans q.2.2.1 (Nat.le_add_right _ _)
  · omega
  · exact ak _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · rename_i p e _ _; have q := ((pv _ _ _).1 h.2.2.2.2.2.1).1 p (fp _ _ _ e); exact Nat.le_trans q.2.2.1 (Nat.le_add_right _ _)
  · omega
  · exact ak _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ak _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ak _ _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [pktsValid]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact mo _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact mo _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact rt _ _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · rename_i p e _; have q := (((pv _ _ _).1 h.2.2.2.2.2.1).1 p (hu _ _ e)).1; exact ⟨fun _ => q, fun _ => trivial⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact mo _ _ _ _ (Nat.le_add_right _ _) h.2.2.2.2.2.1
  · omega
  · omega
theorem run_ok (ops : List RackOp) : ∀ s, ValidRack s → ValidRack (runRack s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initRtt : Nat) : ValidRack (initRack initRtt) := by
  first | (simp [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; done) | grind [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk] | (simp [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; omega)
theorem reach_ok (initRtt : Nat) (ops : List RackOp) : ValidRack (runRack (initRack initRtt) ops) := run_ok ops _ (init_ok initRtt)
grind_pattern reach_ok => runRack (initRack initRtt) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (simp_all [rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, initRack, stepRack, runRack, ValidRack, rackWitnessOps, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; done)
  · grind [ValidRack, stepRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]
  · grind [ValidRack, stepRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]
  · grind [ValidRack, stepRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]
  · (with_reducible apply run_ok; first | (simp [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; done) | grind [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk] | (simp [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; omega))
  · grind [ValidRack, stepRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRack]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRack]) <;> (repeat' split) <;> first | rfl | grind [rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | assumption | grind [runRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]
       | cons op t ih =>
         simp only [runRack] at *
         have h1 := ih (stepRack s op)
         cases op <;> simp only [stepRack] at * <;> (repeat' split at *) <;> first | omega | grind [ValidRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk])
  · (simp_all [rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, initRack, stepRack, runRack, ValidRack, rackWitnessOps, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; done)
  · (simp_all [rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, initRack, stepRack, runRack, ValidRack, rackWitnessOps, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; done)
  · (simp_all [rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, initRack, stepRack, runRack, ValidRack, rackWitnessOps, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; done)
  · (with_reducible apply run_ok; first | (simp [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; done) | grind [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk] | (simp [ValidRack, initRack, rackSentAfter, rackMarksLost, findPkt, highestUnacked, applyAckAndLoss, retransmitPkt, pktsValid, tlpPto, findPkt_mem, findPkt_none, findPkt_isNone, applyAckAndLoss_len_le, applyAckAndLoss_len_eq, retransmitPkt_len_le, retransmitPkt_len_eq, findPkt_gs, findPkt_gn, retransmitPkt_yw, retransmitPkt_findPkt_fs, retransmitPkt_findPkt_fo, findPkt_pk, highestUnacked_pk]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
