/-
  AutoPrize (autoprize.org), problem linux-block-mq-reserved-tagset-fsm
  Accepted 2026-12-31, proof id 59783, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasTag_iff (k : Nat) (l : List Nat) : hasTag k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasTag] | grind (splits := 20) [hasTag, Option.isSome]
theorem hasTag_f (k : Nat) (l : List Nat) (h : hasTag k l = false) : k ∉ l := by
  induction l <;> first | grind [hasTag] | grind (splits := 20) [hasTag, Option.isSome]
theorem hasTag_app (k : Nat) (l m : List Nat) : hasTag k (l ++ m) = (hasTag k l || hasTag k m) := by
  induction l <;> first | grind [hasTag] | grind (splits := 20) [hasTag, Option.isSome]
theorem removeTag_hasTag_len (k : Nat) (l : List Nat) (h : hasTag k l = true) : (removeTag k l).length + 1 = l.length := by
  induction l <;> first | grind [hasTag, removeTag] | grind (splits := 20) [hasTag, removeTag, Option.isSome]
theorem removeTag_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeTag k l) : x ∈ l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem removeTag_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeTag k l).length + 1 = l.length := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem removeTag_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeTag k l = l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem removeTag_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeTag k l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem NoDupNat_removeTag (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeTag k l) := by
  induction l <;> first | grind [removeTag, NoDupNat, removeTag_mem, hasTag_iff] | grind (splits := 20) [removeTag, NoDupNat, removeTag_mem, hasTag_iff, Option.isSome]
theorem removeTag_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeTag k l := by
  induction l <;> first | grind [removeTag, NoDupNat, removeTag_mem, hasTag_iff] | grind (splits := 20) [removeTag, NoDupNat, removeTag_mem, hasTag_iff, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, hasTag_iff] | grind (splits := 20) [NoDupNat, hasTag_iff, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, hasTag_iff] | grind (splits := 20) [NoDupNat, hasTag_iff, Option.isSome]
theorem hasTag_gx (t : Nat) (l : List Nat) : hasTag t l = true ↔ ∃ x ∈ l, (x == t) := by
  induction l <;> first | grind [hasTag] | grind (splits := 20) [hasTag, Option.isSome]
theorem removeTag_gm (t : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeTag t l) : x ∈ l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem removeTag_gk (t : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == t)) : x ∈ removeTag t l := by
  induction l <;> first | grind [removeTag] | grind (splits := 20) [removeTag, Option.isSome]
theorem removeTag_hasTag_gl (t : Nat) (l : List Nat) (h : hasTag t l = true) : (removeTag t l).length + 1 = l.length := by
  induction l <;> first | grind [removeTag, hasTag] | grind (splits := 20) [removeTag, hasTag, Option.isSome]
theorem allBelow_ga (bound : Nat) (l : List Nat) : allBelow bound l = true ↔ ∀ x ∈ l, ((x < bound)) := by
  induction l <;> first | grind [allBelow] | grind (splits := 20) [allBelow, Option.isSome]
theorem AllInRange_gp (lo hi : Nat) (l : List Nat) : AllInRange lo hi l ↔ ∀ x ∈ l, (lo ≤ x ∧ x < hi) := by
  induction l <;> first | grind [AllInRange] | grind (splits := 20) [AllInRange, Option.isSome]
theorem hasTag_app_or (t : Nat) (l m : List Nat) : hasTag t (l ++ m) = (hasTag t l || hasTag t m) := by
  induction l <;> first | grind [hasTag] | grind (splits := 20) [hasTag, Option.isSome]
theorem allBelow_app_and (bound : Nat) (l m : List Nat) : allBelow bound (l ++ m) = (allBelow bound l && allBelow bound m) := by
  induction l <;> first | grind [allBelow] | grind (splits := 20) [allBelow, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
--w112
theorem ht (k : Nat) (l : List Nat) : hasTag k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [hasTag]
  | cons a t ih => simp only [hasTag]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, Ne.symm c]
theorem rm (k : Nat) (l : List Nat) : ∀ x ∈ removeTag k l, x ∈ l := by
  induction l with
  | nil => simp [removeTag]
  | cons a t ih => intro x hx; simp only [removeTag] at hx; split at hx <;> grind
theorem rl (k : Nat) (l : List Nat) (h : hasTag k l = true) : (removeTag k l).length + 1 = l.length := by
  induction l with
  | nil => simp [hasTag] at h
  | cons a t ih => simp only [hasTag] at h; simp only [removeTag]; split at h
                   · rename_i c; rw [if_pos c]; rfl
                   · rename_i c; rw [if_neg c]; simp [ih h]
theorem ai (a b : Nat) (l : List Nat) : AllInRange a b l ↔ ∀ x ∈ l, a ≤ x ∧ x < b := by
  induction l with
  | nil => simp [AllInRange]
  | cons c t ih => simp only [AllInRange, ih, List.forall_mem_cons, and_assoc]
theorem ab (b : Nat) (l : List Nat) (h : allBelow b l = true) : ∀ x ∈ l, x < b := by
  induction l with
  | nil => simp
  | cons c t ih => simp only [allBelow, Bool.and_eq_true, decide_eq_true_eq] at h; exact List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
theorem ra (a b k : Nat) (l : List Nat) (h : AllInRange a b l) : AllInRange a b (removeTag k l) := (ai _ _ _).2 fun x hx => (ai _ _ _).1 h x (rm _ _ x hx)
theorem ad (a b c : Nat) (l : List Nat) (h : AllInRange a b l) (h1 : allBelow c l = true) : AllInRange a c l := (ai _ _ _).2 fun x hx => ⟨((ai _ _ _).1 h x hx).1, ab _ _ h1 x hx⟩
theorem rn (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeTag k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeTag]; split
                   · exact h.2
                   · exact ⟨fun x hx => h.1 x (rm _ _ x hx), ih h.2⟩
theorem rx (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeTag k l := by
  induction l with
  | nil => simp [removeTag]
  | cons a t ih => simp only [removeTag]; split
                   · rename_i c; simp at c; subst c; exact fun q => h.1 _ q rfl
                   · rename_i c; simp at c; intro q; rcases List.mem_cons.1 q with g | g
                     · exact c g.symm
                     · exact ih h.2 g
theorem pn (a n : Nat) : ∀ l, NoDupNat l → (∀ x ∈ l, a ≤ x ∧ x < a + n) → l.length ≤ n := by
  induction n with
  | zero => intro l _ h; cases l with
    | nil => exact Nat.le_refl _
    | cons c t => have := h c (by simp); omega
  | succ n ih => intro l h h1; by_cases c : hasTag (a + n) l = true
                 · have := ih _ (rn (a + n) l h) (fun x hx => by
                     have q := h1 x (rm _ _ x hx); have : x ≠ a + n := fun e => rx _ l h (e ▸ hx)
                     omega)
                   have := rl _ l c; omega
                 · have := ih l h (fun x hx => by
                     have q := h1 x hx; have : x ≠ a + n := fun e => c ((ht _ _).2 (e ▸ hx))
                     omega)
                   omega
theorem pg (l : List Nat) (a b : Nat) (h : NoDupNat l) (h1 : AllInRange a b l) : l.length ≤ b - a :=
  pn a (b - a) l h fun x hx => by have := (ai _ _ _).1 h1 x hx; omega
--nohint pn
--nohint rx
theorem pu (s : TagSetState) (d : Nat) (h : ValidTagSet s) (h1 : allBelow d s.activeNorm = true) : s.activeNorm.length ≤ d - s.nrReserved := pg _ _ _ h.2.2.2.2.2.2.1 (ad _ _ _ _ h.2.2.2.2.1 h1)
--nohint ai
--nohint pg
--nohint ab

theorem pu2 (s : TagSetState) (d : Nat) (h : ValidTagSet s) (c : (decide (s.nrReserved < d) && decide (d ≤ s.nrTags) && allBelow d s.activeNorm) = true) : s.activeNorm.length ≤ d - s.nrReserved ∧ AllInRange s.nrReserved d s.activeNorm := by
  simp only [Bool.and_eq_true] at c; exact ⟨pu s d h c.2, ad _ _ _ _ h.2.2.2.2.1 c.2⟩
theorem rd (a b : List Nat) (k : Nat) (h : ∀ t, t ∈ a → t ∉ b) : (∀ t, t ∈ removeTag k a → t ∉ b) ∧ (∀ t, t ∈ a → t ∉ removeTag k b) := ⟨fun t q => h t (rm _ _ _ q), fun t q r => h t q (rm _ _ _ r)⟩
--nohint pu2
--stepalt exact (pu2 s _ hv0 (by assumption)).1
--stepalt exact (pu2 s _ hv0 (by assumption)).2

theorem step_ok (s : TagSetState) (op : TagSetOp) (h : ValidTagSet s) : ValidTagSet (stepTagSet s op) := by
  have hv0 := h
  simp only [ValidTagSet] at h
  cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTagSet]); (repeat' apply And.intro) <;> first | omega | (exact (pu2 s _ hv0 (by assumption)).1) | (exact (pu2 s _ hv0 (by assumption)).2) | grind [ValidTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu] | grind (splits := 20) [ValidTagSet, Option.isSome, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]) | ((skip) <;> grind [ValidTagSet, Option.isSome, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]) | (simp_all [Option.isSome]; grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]) | grind (splits := 25) (ematch := 10) [ValidTagSet, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
theorem run_ok (ops : List TagSetOp) : ∀ s, ValidTagSet s → ValidTagSet (runTagSet s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (total res : Nat) : ValidTagSet (initTagSet total res) := by
  first | (simp [ValidTagSet, initTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]; done) | grind [ValidTagSet, initTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu] | (simp [ValidTagSet, initTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]; omega)
theorem reach_ok (total res : Nat) (ops : List TagSetOp) : ValidTagSet (runTagSet (initTagSet total res) ops) := run_ok ops _ (init_ok total res)
grind_pattern reach_ok => runTagSet (initTagSet total res) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTagSet, initTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]; done) | grind [ValidTagSet, initTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu] | (simp [ValidTagSet, initTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTagSet]) <;> (repeat' split) <;> first | rfl | grind [hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]))
  · grind [ValidTagSet, stepTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]
  · grind [ValidTagSet, stepTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]
  · grind [ValidTagSet, stepTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]
  · (simp_all [hasTag, removeTag, allBelow, AllInRange, NoDupNat, initTagSet, stepTagSet, runTagSet, ValidTagSet, tagSetWitnessTrace, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]; done)
  · (simp_all [hasTag, removeTag, allBelow, AllInRange, NoDupNat, initTagSet, stepTagSet, runTagSet, ValidTagSet, tagSetWitnessTrace, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]; done)
  · (simp_all [hasTag, removeTag, allBelow, AllInRange, NoDupNat, initTagSet, stepTagSet, runTagSet, ValidTagSet, tagSetWitnessTrace, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]; done)
  · grind [ValidTagSet, stepTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]
  · grind [ValidTagSet, stepTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]
  · grind [ValidTagSet, stepTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]
  · grind [ValidTagSet, stepTagSet, hasTag, removeTag, allBelow, AllInRange, NoDupNat, hasTag_iff, hasTag_f, hasTag_app, removeTag_hasTag_len, removeTag_mem, removeTag_len, removeTag_len0, removeTag_memne, NoDupNat_removeTag, removeTag_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasTag_gx, removeTag_gm, removeTag_gk, removeTag_hasTag_gl, allBelow_ga, AllInRange_gp, hasTag_app_or, allBelow_app_and, ht, rm, rl, ra, ad, rn, pu]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
