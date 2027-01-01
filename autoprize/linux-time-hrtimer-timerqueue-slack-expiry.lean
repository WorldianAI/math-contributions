/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-timerqueue-slack-expiry
  Accepted 2026-12-31, proof id 59724, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem insertSorted_ins_len (t : Hrtimer) (l : List Hrtimer) : (insertSorted t l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (t : Hrtimer) (l : List Hrtimer) (x : Hrtimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem SortedByHard_so (a : Hrtimer) (l : List Hrtimer) : SortedByHard (a :: l) ↔ (∀ x ∈ l, a.hardExpires ≤ x.hardExpires) ∧ SortedByHard l := by
  induction l generalizing a <;> first | grind [SortedByHard] | grind (splits := 20) [SortedByHard, Option.isSome]
theorem SortedByHard_st (a : Hrtimer) (l : List Hrtimer) (h : SortedByHard (a :: l)) : SortedByHard l := by
  induction l <;> first | grind [SortedByHard] | grind (splits := 20) [SortedByHard, Option.isSome]
theorem SortedByHard_sa (b : Hrtimer) (l : List Hrtimer) (h : SortedByHard l) (h2 : ∀ x ∈ l, x.hardExpires ≤ b.hardExpires) : SortedByHard (l ++ [b]) := by
  induction l <;> first | grind [SortedByHard, SortedByHard_so] | grind (splits := 20) [SortedByHard, SortedByHard_so, Option.isSome]
theorem insertSorted_mem (r x : Hrtimer) (l : List Hrtimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedByHard_si (r : Hrtimer) (l : List Hrtimer) (h : SortedByHard l) : SortedByHard (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedByHard, SortedByHard_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedByHard, SortedByHard_so, insertSorted_mem, Option.isSome]
theorem removeById_pm (k : Nat) (l : List Hrtimer) (x : Hrtimer) (h : x ∈ (removeById k l).1) : x ∈ l := by
  induction l <;> first | grind [removeById] | grind (splits := 20) [removeById, Option.isSome]
theorem removeById_pl (k : Nat) (l : List Hrtimer) (h : (removeById k l).2 = true) : (removeById k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeById] | grind (splits := 20) [removeById, Option.isSome]
theorem removeById_pf (k : Nat) (l : List Hrtimer) (h : (removeById k l).2 = false) : (removeById k l).1 = l := by
  induction l <;> first | grind [removeById] | grind (splits := 20) [removeById, Option.isSome]
theorem SortedByHard_removeById_pp (k : Nat) (l : List Hrtimer) (h : SortedByHard l) : SortedByHard (removeById k l).1 := by
  induction l <;> first | grind [removeById, SortedByHard, removeById_pm, SortedByHard_so] | grind (splits := 20) [removeById, SortedByHard, removeById_pm, SortedByHard_so, Option.isSome]
theorem sc (a : Hrtimer) (l : List Hrtimer) : SortedByHard (a :: l) ↔ (∀ x ∈ l, a.hardExpires ≤ x.hardExpires) ∧ SortedByHard l := by
  induction l generalizing a with
  | nil => simp [SortedByHard]
  | cons b r ih =>
    constructor
    · intro h; refine ⟨?_, h.2⟩; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact Nat.le_trans h.1 (((ih b).1 h.2).1 x hx)
    · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem sp (l : List Hrtimer) : SortedByHard l ↔ l.Pairwise (fun a b => a.hardExpires ≤ b.hardExpires) := by
  induction l with
  | nil => simp [SortedByHard]
  | cons a t ih => rw [sc, List.pairwise_cons, ih]
theorem ssub (a b : List Hrtimer) (h : a.Sublist b) (h2 : SortedByHard b) : SortedByHard a := by
  rw [sp] at *; exact h2.sublist h
theorem ipm (t : Hrtimer) (l : List Hrtimer) : (insertSorted t l).Perm (t :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a r ih => simp only [insertSorted]; split
                   · exact List.Perm.refl _
                   · exact (ih.cons a).trans (List.Perm.swap _ _ _)
theorem il (t : Hrtimer) (l : List Hrtimer) : (insertSorted t l).length = l.length + 1 := (ipm t l).length_eq
theorem imem (t x : Hrtimer) (l : List Hrtimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := (ipm t l).mem_iff.trans List.mem_cons
theorem iso (t : Hrtimer) (l : List Hrtimer) (h : SortedByHard l) : SortedByHard (insertSorted t l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    simp only [insertSorted]; split
    · rename_i c; try simp at c
      exact ⟨by omega, h⟩
    · rename_i c; try simp at c
      rw [sc] at h ⊢; refine ⟨?_, ih h.2⟩
      intro x hx; rcases List.mem_cons.1 ((ipm _ _).mem_iff.1 hx) with rfl | hx
      · omega
      · exact h.1 x hx
theorem rsub (x : Nat) (l : List Hrtimer) : (removeById x l).1.Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeById]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ a
theorem rl (x : Nat) (l : List Hrtimer) (h : (removeById x l).2 = true) : (removeById x l).1.length + 1 = l.length := by
  induction l with
  | nil => simp [removeById] at h
  | cons a t ih => simp only [removeById] at h ⊢; split at h
                   · rename_i c; simp [c]
                   · rename_i c; simp [c]; exact ih h
theorem rmem (x : Nat) (t : Hrtimer) (l : List Hrtimer) (h : t ∈ (removeById x l).1) : t ∈ l := (rsub x l).subset h
theorem rs (x : Nat) (l : List Hrtimer) (h : SortedByHard l) : SortedByHard (removeById x l).1 := ssub _ _ (rsub x l) h
theorem hd (l : List Hrtimer) (h : SortedByHard l) : ∀ t ∈ l, match nextHard l with | none => False | some e => e ≤ t.hardExpires := by
  intro t ht
  cases l with
  | nil => simp at ht
  | cons a r =>
    show a.hardExpires ≤ t.hardExpires
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Nat.le_refl _
    · exact ((sc _ _).1 h).1 t ht
theorem ed (n : Nat) (l : List Hrtimer) : (expireDue n l).1 ++ (expireDue n l).2 = l ∧ (∀ t ∈ (expireDue n l).1, t.softExpires ≤ n) ∧ (∀ a r, (expireDue n l).2 = a :: r → n < a.softExpires) := by
  induction l with
  | nil => simp [expireDue]
  | cons a t ih =>
    simp only [expireDue]; split
    · rename_i c; simp at c
      refine ⟨by simp [ih.1], ?_, ih.2.2⟩
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact c
      · exact ih.2.1 x hx
    · rename_i c; simp at c
      refine ⟨rfl, by simp, ?_⟩
      intro b r e; simp at e; rw [← e.1]; exact c
theorem es (n : Nat) (l : List Hrtimer) : (expireDue n l).2.Sublist l := by
  have h := (ed n l).1
  have h2 := List.sublist_append_right (expireDue n l).1 (expireDue n l).2
  rw [h] at h2; exact h2
theorem el (n : Nat) (l : List Hrtimer) : (expireDue n l).1.length + (expireDue n l).2.length = l.length := by
  rw [← List.length_append, (ed n l).1]
theorem mk (s : HrState) (h1 : SortedByHard s.queue) (h2 : ∀ t ∈ s.queue, t.softExpires ≤ t.hardExpires) (h3 : s.expiresNext = nextHard s.queue) (h4 : s.queue.length + s.firedTotal + s.canceledTotal = s.armedTotal) : ValidHr s := by
  refine ⟨h1, h2, h3, ?_, h4⟩
  rw [h3]; exact hd _ h1
theorem step_ok (s : HrState) (op : HrOp) (h : ValidHr s) : ValidHr (stepHr s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, _, h5⟩ := h
  cases op with
  | startRange i a b =>
    simp only [stepHr]; split
    · rename_i c; simp at c
      refine mk _ (iso _ _ h1) ?_ rfl ?_
      · intro t ht; rcases (imem _ _ _).1 ht with rfl | ht
        · exact c
        · exact h2 t ht
      · dsimp only; rw [il]; omega
    · exact h0
  | cancel i =>
    simp only [stepHr]; split
    · rename_i c
      refine mk _ (rs _ _ h1) (fun t ht => h2 t (rmem _ _ _ ht)) rfl ?_
      have := rl _ _ c; dsimp only; omega
    · exact h0
  | advanceAndRun d =>
    simp only [stepHr]
    refine mk _ (ssub _ _ (es _ _) h1) (fun t ht => h2 t ((es _ _).subset ht)) rfl ?_
    have := el (s.now + d) s.queue; dsimp only; omega
--nohint sc
--nohint sp
--nohint ssub
--nohint ipm
--nohint il
--nohint imem
--nohint iso
--nohint rsub
--nohint rl
--nohint rmem
--nohint rs
--nohint hd
--nohint ed
--nohint es
--nohint el
--nohint mk


theorem run_ok (ops : List HrOp) : ∀ s, ValidHr s → ValidHr (runHr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHr (initHr ) := by
  first | (simp [ValidHr, initHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]; done) | grind [ValidHr, initHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp] | (simp [ValidHr, initHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]; omega)
theorem reach_ok  (ops : List HrOp) : ValidHr (runHr (initHr ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHr (initHr ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHr, initHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]; done) | grind [ValidHr, initHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp] | (simp [ValidHr, initHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]; omega))
  · exact (ed _ _).2.1 _ ‹_›
  · rename_i ops d t ht
    have hv : ValidHr (runHr initHr ops) := reach_ok ops
    revert ht hv; generalize runHr initHr ops = s; intro ht hv
    have hs := ssub _ _ (es (s.now + d) s.queue) hv.1
    have h2 := fun t ht => hv.2.1 t ((es (s.now + d) s.queue).subset ht)
    have h3 := (ed (s.now + d) s.queue).2.2
    revert ht hs h2 h3; generalize (expireDue (s.now + d) s.queue).2 = q; intro ht hs h2 h3
    cases q with
    | nil => simp at ht
    | cons a r =>
      have h4 := h3 a r rfl
      have h5 := h2 a (by simp)
      rcases List.mem_cons.1 ht with rfl | ht
      · omega
      · have := ((sc _ _).1 hs).1 t ht; omega
  · grind [ValidHr, stepHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]
  · grind [ValidHr, stepHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]
  · grind [ValidHr, stepHr, insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [insertSorted, SortedByHard, removeById, expireDue, nextHard, insertSorted_ins_len, insertSorted_ins, SortedByHard_so, SortedByHard_st, SortedByHard_sa, insertSorted_mem, insertSorted_SortedByHard_si, removeById_pm, removeById_pl, removeById_pf, SortedByHard_removeById_pp]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
