/-
  AutoPrize (autoprize.org), problem linux-time-hrtimer-expiry-order-cancel-rearm
  Accepted 2026-12-31, proof id 59721, first solver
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
theorem insertSorted_ins_len (t : HrTimer) (l : List HrTimer) : (insertSorted t l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (t : HrTimer) (l : List HrTimer) (x : HrTimer) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem SortedExpires_so (a : HrTimer) (l : List HrTimer) : SortedExpires (a :: l) ↔ (∀ x ∈ l, a.expires ≤ x.expires) ∧ SortedExpires l := by
  induction l generalizing a <;> first | grind [SortedExpires] | grind (splits := 20) [SortedExpires, Option.isSome]
theorem SortedExpires_st (a : HrTimer) (l : List HrTimer) (h : SortedExpires (a :: l)) : SortedExpires l := by
  induction l <;> first | grind [SortedExpires] | grind (splits := 20) [SortedExpires, Option.isSome]
theorem SortedExpires_sa (b : HrTimer) (l : List HrTimer) (h : SortedExpires l) (h2 : ∀ x ∈ l, x.expires ≤ b.expires) : SortedExpires (l ++ [b]) := by
  induction l <;> first | grind [SortedExpires, SortedExpires_so] | grind (splits := 20) [SortedExpires, SortedExpires_so, Option.isSome]
theorem insertSorted_mem (r x : HrTimer) (l : List HrTimer) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_SortedExpires_si (r : HrTimer) (l : List HrTimer) (h : SortedExpires l) : SortedExpires (insertSorted r l) := by
  induction l <;> first | grind [insertSorted, SortedExpires, SortedExpires_so, insertSorted_mem] | grind (splits := 20) [insertSorted, SortedExpires, SortedExpires_so, insertSorted_mem, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem removeTimer_pm (k : Nat) (l : List HrTimer) (x : HrTimer) (h : x ∈ (removeTimer k l).1) : x ∈ l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pl (k : Nat) (l : List HrTimer) (h : (removeTimer k l).2 = true) : (removeTimer k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem removeTimer_pf (k : Nat) (l : List HrTimer) (h : (removeTimer k l).2 = false) : (removeTimer k l).1 = l := by
  induction l <;> first | grind [removeTimer] | grind (splits := 20) [removeTimer, Option.isSome]
theorem SortedExpires_removeTimer_pp (k : Nat) (l : List HrTimer) (h : SortedExpires l) : SortedExpires (removeTimer k l).1 := by
  induction l <;> first | grind [removeTimer, SortedExpires, removeTimer_pm, SortedExpires_so] | grind (splits := 20) [removeTimer, SortedExpires, removeTimer_pm, SortedExpires_so, Option.isSome]
theorem sc (a : HrTimer) (l : List HrTimer) : SortedExpires (a :: l) ↔ (∀ x ∈ l, a.expires ≤ x.expires) ∧ SortedExpires l := by
  induction l generalizing a with
  | nil => simp [SortedExpires]
  | cons b r ih =>
    constructor
    · intro h; refine ⟨?_, h.2⟩; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact Nat.le_trans h.1 (((ih b).1 h.2).1 x hx)
    · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem sp (l : List HrTimer) : SortedExpires l ↔ l.Pairwise (fun a b => a.expires ≤ b.expires) := by
  induction l with
  | nil => simp [SortedExpires]
  | cons a t ih => rw [sc, List.pairwise_cons, ih]
theorem ssub (a b : List HrTimer) (h : a.Sublist b) (h2 : SortedExpires b) : SortedExpires a := by
  rw [sp] at *; exact h2.sublist h
theorem ipm (t : HrTimer) (l : List HrTimer) : (insertSorted t l).Perm (t :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a r ih => simp only [insertSorted]; split
                   · exact List.Perm.refl _
                   · exact (ih.cons a).trans (List.Perm.swap _ _ _)
theorem il (t : HrTimer) (l : List HrTimer) : (insertSorted t l).length = l.length + 1 := (ipm t l).length_eq
theorem iso (t : HrTimer) (l : List HrTimer) (h : SortedExpires l) : SortedExpires (insertSorted t l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    simp only [insertSorted]; split
    · rename_i c; simp at c; exact ⟨by omega, h⟩
    · rename_i c; simp at c
      rw [sc] at h ⊢; refine ⟨?_, ih h.2⟩
      intro x hx; rcases List.mem_cons.1 ((ipm _ _).mem_iff.1 hx) with rfl | hx
      · omega
      · exact h.1 x hx
theorem rsub (x : Nat) (l : List HrTimer) : (removeTimer x l).1.Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeTimer]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ a
theorem rl (x : Nat) (l : List HrTimer) (h : (removeTimer x l).2 = true) : (removeTimer x l).1.length + 1 = l.length := by
  induction l with
  | nil => simp [removeTimer] at h
  | cons a t ih => simp only [removeTimer] at h ⊢; split at h
                   · rename_i c; simp [c]
                   · rename_i c; simp [c]; exact ih h
theorem rf (x : Nat) (l : List HrTimer) (h : ¬(removeTimer x l).2 = true) : (removeTimer x l).1 = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeTimer] at h ⊢; split at h
                   · exact absurd rfl h
                   · rename_i c; simp only [c, Bool.false_eq_true, if_false]; rw [ih h]
theorem rs (x : Nat) (l : List HrTimer) (h : SortedExpires l) : SortedExpires (removeTimer x l).1 := ssub _ _ (rsub x l) h
theorem np (l : List HrTimer) : NoDupNat (l.map (fun t => t.tid)) ↔ l.Pairwise (fun a b => a.tid ≠ b.tid) := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih =>
    simp only [List.map_cons, NoDupNat, List.pairwise_cons, ih, List.mem_map, not_exists, not_and]
    exact ⟨fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩, fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩⟩
theorem rn (x : Nat) (l : List HrTimer) (h : NoDupNat (l.map (fun t => t.tid))) : NoDupNat ((removeTimer x l).1.map (fun t => t.tid)) := by
  rw [np] at *; exact h.sublist (rsub x l)
theorem rnm (x : Nat) (l : List HrTimer) (h : l.Pairwise (fun a b => a.tid ≠ b.tid)) : ∀ t ∈ (removeTimer x l).1, t.tid ≠ x := by
  induction l with
  | nil => intro t ht; simp [removeTimer] at ht
  | cons a r ih =>
    rw [List.pairwise_cons] at h
    intro t ht; simp only [removeTimer] at ht; split at ht
    · rename_i c; simp at c; subst c; exact fun e => h.1 t ht e.symm
    · rename_i c; simp at c
      rcases List.mem_cons.1 ht with rfl | ht
      · exact c
      · exact ih h.2 t ht
theorem ind (t : HrTimer) (l : List HrTimer) (h : NoDupNat (l.map (fun t => t.tid))) (h2 : ∀ x ∈ l, x.tid ≠ t.tid) : NoDupNat ((insertSorted t l).map (fun t => t.tid)) := by
  rw [np] at *; refine ((ipm t l).pairwise_iff (fun h e => h e.symm)).2 ?_
  exact List.pairwise_cons.2 ⟨fun x hx e => h2 x hx e.symm, h⟩
theorem irn (t : HrTimer) (l : List HrTimer) (h : NoDupNat (l.map (fun t => t.tid))) : NoDupNat ((insertSorted t (removeTimer t.tid l).1).map (fun t => t.tid)) :=
  ind _ _ (rn _ _ h) (rnm _ _ ((np _).1 h))
theorem irn2 (x a b : Nat) (l : List HrTimer) (h : NoDupNat (l.map (fun t => t.tid))) : NoDupNat ((insertSorted { tid := x, expires := a, period := b } (removeTimer x l).1).map (fun t => t.tid)) := irn { tid := x, expires := a, period := b } l h
theorem fe (e p n : Nat) (h2 : 0 < p) : n < forwardExpiry e p n := by
  have h1 := Nat.div_add_mod (n - e) p
  have h3 := Nat.mod_lt (n - e) h2
  simp only [forwardExpiry]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((n - e) / p) p]; omega
theorem ed (n : Nat) (l : List HrTimer) (hs : SortedExpires l) (hn : NoDupNat (l.map (fun t => t.tid))) : SortedExpires (expireDue n l).1 ∧ NoDupNat ((expireDue n l).1.map (fun t => t.tid)) ∧ (expireDue n l).1.length + (expireDue n l).2.1 = l.length + (expireDue n l).2.2 ∧ (∀ x ∈ (expireDue n l).1, n < x.expires) ∧ ∀ x ∈ (expireDue n l).1, ∃ y ∈ l, y.tid = x.tid := by
  induction l with
  | nil => simp [expireDue, SortedExpires, NoDupNat]
  | cons a t ih =>
    have hs2 := (sc _ _).1 hs
    have i := ih hs2.2 hn.2
    simp only [expireDue]
    revert i; generalize expireDue n t = r; obtain ⟨r1, r2, r3⟩ := r; intro i
    split
    · split
      · refine ⟨i.1, i.2.1, ?_, i.2.2.2.1, fun x hx => ?_⟩
        · have := i.2.2.1; dsimp only at this ⊢; simp only [List.length_cons]; omega
        · obtain ⟨y, hy, e⟩ := i.2.2.2.2 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
      · rename_i c1 c2; simp at c2
        refine ⟨iso _ _ i.1, ind _ _ i.2.1 ?_, ?_, ?_, ?_⟩
        · intro x hx e; obtain ⟨y, hy, e2⟩ := i.2.2.2.2 x hx
          exact hn.1 (List.mem_map.2 ⟨y, hy, e2.trans e⟩)
        · have := i.2.2.1; dsimp only at this ⊢; rw [il]; simp only [List.length_cons]; omega
        · intro x hx; rcases List.mem_cons.1 ((ipm _ _).mem_iff.1 hx) with rfl | hx
          · exact fe _ _ _ (by omega)
          · exact i.2.2.2.1 x hx
        · intro x hx; rcases List.mem_cons.1 ((ipm _ _).mem_iff.1 hx) with rfl | hx
          · exact ⟨a, by simp, rfl⟩
          · obtain ⟨y, hy, e⟩ := i.2.2.2.2 x hx; exact ⟨y, List.mem_cons_of_mem _ hy, e⟩
    · rename_i c; simp at c
      refine ⟨hs, hn, rfl, ?_, fun x hx => ⟨x, hx, rfl⟩⟩
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact c
      · have := hs2.1 x hx; omega
--nohint irn
--nohint sc
--nohint sp
--nohint ssub
--nohint ipm
--nohint rsub
--nohint np
--nohint rnm
--nohint fe

theorem step_ok (s : HrState) (op : HrOp) (h : ValidHr s) : ValidHr (stepHr s op) := by
  simp only [ValidHr] at h
  cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHr]); (repeat' apply And.intro) <;> first | omega | grind [ValidHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed] | grind (splits := 20) [ValidHr, Option.isSome, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]) | ((skip) <;> grind [ValidHr, Option.isSome, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]) | (simp_all [Option.isSome]; grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]) | grind (splits := 25) (ematch := 10) [ValidHr, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]))
theorem run_ok (ops : List HrOp) : ∀ s, ValidHr s → ValidHr (runHr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidHr (initHr ) := by
  first | (simp [ValidHr, initHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]; done) | grind [ValidHr, initHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed] | (simp [ValidHr, initHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]; omega)
theorem reach_ok  (ops : List HrOp) : ValidHr (runHr (initHr ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runHr (initHr ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHr, initHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]; done) | grind [ValidHr, initHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed] | (simp [ValidHr, initHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]; omega))
  · grind [ValidHr, stepHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]
  · grind [ValidHr, stepHr, NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]
  · exact fe _ _ _ ‹_›
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHr]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, SortedExpires, insertSorted, removeTimer, forwardExpiry, expireDue, NoDupNat_append, insertSorted_ins_len, insertSorted_ins, NoDupNat_app, NoDupNat_cat, SortedExpires_so, SortedExpires_st, SortedExpires_sa, insertSorted_mem, insertSorted_SortedExpires_si, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeTimer_pm, removeTimer_pl, removeTimer_pf, SortedExpires_removeTimer_pp, il, iso, rl, rf, rs, rn, ind, irn2, ed]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
