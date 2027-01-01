/-
  AutoPrize (autoprize.org), problem linux-net-sctp-tsnmap-cumack-window-fsm
  Accepted 2026-12-31, proof id 59688, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem allInRange_gp (lo hi : Nat) (l : List Nat) : allInRange lo hi l ↔ ∀ x ∈ l, (lo ≤ x ∧ x ≤ hi) := by
  induction l <;> first | grind [allInRange] | grind (splits := 20) [allInRange, Option.isSome]
theorem strictlySorted_so (a : Nat) (l : List Nat) : strictlySorted (a :: l) ↔ (∀ x ∈ l, a < x) ∧ strictlySorted l := by
  induction l generalizing a <;> first | grind [strictlySorted] | grind (splits := 20) [strictlySorted, Option.isSome]
theorem strictlySorted_st (a : Nat) (l : List Nat) (h : strictlySorted (a :: l)) : strictlySorted l := by
  induction l <;> first | grind [strictlySorted] | grind (splits := 20) [strictlySorted, Option.isSome]
theorem strictlySorted_sa (b : Nat) (l : List Nat) (h : strictlySorted l) (h2 : ∀ x ∈ l, x < b) : strictlySorted (l ++ [b]) := by
  induction l <;> first | grind [strictlySorted, strictlySorted_so] | grind (splits := 20) [strictlySorted, strictlySorted_so, Option.isSome]
theorem insertSorted_mem (r x : Nat) (l : List Nat) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hn (x : Nat) (l : List Nat) : hasNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat, List.mem_cons]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih]; exact ⟨Or.inr, fun h => h.resolve_left (fun e => c e.symm)⟩
theorem hnf (x : Nat) (l : List Nat) : hasNat x l = false ↔ x ∉ l := by
  rw [← hn]; simp
theorem sc (a : Nat) (l : List Nat) : strictlySorted (a :: l) ↔ (∀ x ∈ l, a < x) ∧ strictlySorted l := by
  induction l generalizing a with
  | nil => simp [strictlySorted]
  | cons b r ih =>
    constructor
    · intro h; refine ⟨?_, h.2⟩; intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 (((ih b).1 h.2).1 x hx)
    · intro h; exact ⟨h.1 b (by simp), h.2⟩
theorem im (t x : Nat) (l : List Nat) : x ∈ insertSorted t l ↔ x = t ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons a r ih => simp only [insertSorted]; split
                   · simp
                   · split
                     · rename_i c; simp at c; subst c; simp
                     · simp only [List.mem_cons, ih]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
theorem is (t : Nat) (l : List Nat) (h : strictlySorted l) : strictlySorted (insertSorted t l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    simp only [insertSorted]; split
    · exact ⟨‹_›, h⟩
    · split
      · exact h
      · rename_i c1 c2; simp at c2
        rw [sc] at h ⊢; refine ⟨?_, ih h.2⟩
        intro x hx; rcases (im _ _ _).1 hx with rfl | hx
        · omega
        · exact h.1 x hx
theorem il (t : Nat) (l : List Nat) (h : t ∉ l) : (insertSorted t l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [insertSorted]; split
    · rfl
    · split
      · rename_i c; simp at c; exact absurd c h.1
      · simp only [List.length_cons, ih h.2]
theorem mo (b x : Nat) (l : List Nat) : maxOf b (x :: l) = maxOf x l := by
  induction l generalizing b x with
  | nil => rfl
  | cons a t ih => show maxOf b (a :: t) = maxOf x (a :: t); rw [ih b a, ih x a]
theorem ml (l : List Nat) : ∀ b, (∀ x ∈ l, b ≤ x) → strictlySorted l → b ≤ maxOf b l := by
  induction l with
  | nil => intro b _ _; exact Nat.le_refl _
  | cons a t ih =>
    intro b h h2; rw [mo]; rw [sc] at h2
    exact Nat.le_trans (h a (by simp)) (ih a (fun x hx => Nat.le_of_lt (h2.1 x hx)) h2.2)
theorem mi (t : Nat) (l : List Nat) : ∀ b, b ≤ t → strictlySorted l → maxOf b (insertSorted t l) = max (maxOf b l) t := by
  induction l with
  | nil => intro b h _; simp [insertSorted, maxOf]; omega
  | cons a r ih =>
    intro b h h2
    have h3 := (sc _ _).1 h2
    have h4 := ml r a (fun x hx => Nat.le_of_lt (h3.1 x hx)) h3.2
    simp only [insertSorted]; split
    · rw [mo, mo, mo]; omega
    · split
      · rename_i c; simp at c; subst c; rw [mo]; omega
      · rename_i c1 c2; simp at c2
        rw [mo, mo, ih a (by omega) h3.2]
theorem ad (l : List Nat) : ∀ c, strictlySorted l → (∀ x ∈ l, c < x) → c ≤ (advanceCumAck c l).1 ∧ (advanceCumAck c l).1 + (advanceCumAck c l).2.length = c + l.length ∧ strictlySorted (advanceCumAck c l).2 ∧ (∀ x ∈ (advanceCumAck c l).2, x ∈ l ∧ (advanceCumAck c l).1 + 2 ≤ x) ∧ maxOf (advanceCumAck c l).1 (advanceCumAck c l).2 = maxOf c l ∧ (c + 1 ∈ l → c + 1 ≤ (advanceCumAck c l).1) := by
  induction l with
  | nil => intro c _ _; simp [advanceCumAck, strictlySorted]
  | cons a t ih =>
    intro c h h2
    have h3 := (sc _ _).1 h
    simp only [advanceCumAck]; split
    · rename_i q; simp at q; subst q
      have i := ih (c + 1) h3.2 h3.1
      refine ⟨by omega, by simp only [List.length_cons]; omega, i.2.2.1, fun x hx => ⟨List.mem_cons_of_mem _ (i.2.2.2.1 x hx).1, (i.2.2.2.1 x hx).2⟩, ?_, fun _ => i.1⟩
      rw [mo]; exact i.2.2.2.2.1
    · rename_i q; simp at q
      have h4 := h2 a (by simp)
      refine ⟨Nat.le_refl _, rfl, h, ?_, rfl, ?_⟩
      · intro x hx; refine ⟨hx, ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · dsimp only; omega
        · have := h3.1 x hx; dsimp only; omega
      · intro hx; rcases List.mem_cons.1 hx with e | hx
        · exact absurd e.symm q
        · have := h3.1 _ hx; omega
theorem ar (a b : Nat) (l : List Nat) : allInRange a b l ↔ ∀ x ∈ l, a ≤ x ∧ x ≤ b := by
  induction l <;> simp_all [allInRange, and_assoc]
theorem step_ok (s : TsnMapState) (op : TsnOp) (h : ValidTsnMap s) : ValidTsnMap (stepTsn s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [ar] at h5
  cases op with
  | growWindow d =>
    refine ⟨by simp only [stepTsn]; omega, h2, h3, h4, ?_, h6, h7⟩
    rw [ar]; intro x hx; have := h5 x hx; simp only [stepTsn]; omega
  | recv t =>
    simp only [stepTsn]; split
    · exact h0
    · split
      · exact h0
      · split
        · exact h0
        · rename_i c1 c2 c3
          have m : t ∉ s.ooo := by rw [← hn]; exact c3
          have i := ad (insertSorted t s.ooo) s.cumAck (is _ _ h4) (by
            intro x hx; rcases (im _ _ _).1 hx with rfl | hx
            · omega
            · have := h5 x hx; omega)
          have i2 := mi t s.ooo s.cumAck (by omega) h4
          have i3 := il t s.ooo m
          have i4 := ml (advanceCumAck s.cumAck (insertSorted t s.ooo)).2 (advanceCumAck s.cumAck (insertSorted t s.ooo)).1 (fun x hx => by have := (i.2.2.2.1 x hx).2; omega) i.2.2.1
          refine ⟨h1, ?_, ?_, i.2.2.1, ?_, ?_, ?_⟩
          · dsimp only; omega
          · dsimp only; omega
          · rw [ar]; intro x hx; have q := i.2.2.2.1 x hx
            refine ⟨q.2, ?_⟩; dsimp only
            rcases (im _ _ _).1 q.1 with rfl | q
            · omega
            · have := h5 x q; omega
          · dsimp only; omega
          · dsimp only; omega
--nohint hn
--nohint hnf
--nohint sc
--nohint im
--nohint is
--nohint il
--nohint mo
--nohint ml
--nohint mi
--nohint ad
--nohint ar


theorem run_ok (ops : List TsnOp) : ∀ s, ValidTsnMap s → ValidTsnMap (runTsn s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (base win : Nat) : ValidTsnMap (initTsnMap base win) := by
  first | (simp [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]; done) | grind [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or] | (simp [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]; omega)
theorem reach_ok (base win : Nat) (ops : List TsnOp) : ValidTsnMap (runTsn (initTsnMap base win) ops) := run_ok ops _ (init_ok base win)
grind_pattern reach_ok => runTsn (initTsnMap base win) ops

theorem am (l : List Nat) : ∀ c, c ≤ (advanceCumAck c l).1 := by
  induction l with
  | nil => intro c; exact Nat.le_refl _
  | cons a t ih => intro c; simp only [advanceCumAck]; split <;> grind
theorem az16s (sz : TsnMapState) (op : TsnOp) (h : True) : (True) ∧ (sz.cumAck ≤ (stepTsn sz op).cumAck) := by
  refine ⟨trivial, ?_⟩
  cases op <;> simp only [stepTsn] <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact am _ _ | (dsimp only; omega)
theorem az16 (opsz : List TsnOp) : ∀ sz : TsnMapState, (True) → sz.cumAck ≤ (runTsn sz opsz).cumAck := by
  induction opsz with
  | nil => intro sz h; simp only [runTsn] at * <;> first | (simp_all; done) | omega | grind | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, initTsnMap, stepTsn, runTsn, ValidTsnMap, tsnWitnessOps]
  | cons op opsz ih =>
    intro sz h
    have h1 := az16s  sz op h
    have h2 := ih (stepTsn sz op) h1.1
    have h3 := h1.2
    simp only [runTsn] at *
    first | exact h2 | exact h2.trans h3 | exact Nat.le_trans h3 h2 | omega | grind
--nohint az16s
--nohint az16

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]; done) | grind [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or] | (simp [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]; omega))
  · (simp_all [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, initTsnMap, stepTsn, runTsn, ValidTsnMap, tsnWitnessOps, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]; done)
  · rename_i s h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    rw [ar] at h5
    have q : (s.cumAck + 1) ∉ s.ooo := fun hx => by have := h5 _ hx; omega
    have q2 := (hnf _ _).2 q
    have q3 : insertSorted (s.cumAck + 1) s.ooo = (s.cumAck + 1) :: s.ooo := by
      cases e : s.ooo with
      | nil => rfl
      | cons a t => have := h5 a (by rw [e]; simp); simp only [insertSorted]; rw [if_pos (by omega)]
    have q4 := am s.ooo (s.cumAck + 1)
    simp only [stepTsn, q2, q3, advanceCumAck]
    rw [if_neg (by omega), if_neg (by omega)]
    simp; exact q4
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · grind [ValidTsnMap, stepTsn, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]
  · exact az16 _ _ trivial
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | rfl | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | rfl | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | rfl | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | rfl | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTsn]) <;> (repeat' split) <;> first | rfl | grind [hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]))
  · (with_reducible apply run_ok; first | (simp [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]; done) | grind [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or] | (simp [ValidTsnMap, initTsnMap, hasNat, insertSorted, advanceCumAck, strictlySorted, allInRange, maxOf, hasNat_iff, hasNat_f, hasNat_app, allInRange_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
