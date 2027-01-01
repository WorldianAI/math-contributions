/-
  AutoPrize (autoprize.org), problem linux-fs-xfs-bmbt-extent-merge-contiguity-punch-split
  Accepted 2026-12-31, proof id 61186, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalBmbtBlocks_append (l m : List BmbtRec) : totalBmbtBlocks (l ++ m) = totalBmbtBlocks l + totalBmbtBlocks m := by
  induction l <;> first | grind [totalBmbtBlocks] | grind (splits := 20) [totalBmbtBlocks, Option.isSome]
theorem insertSortedBmbt_ins_len (e : BmbtRec) (l : List BmbtRec) : (insertSortedBmbt e l).length = l.length + 1 := by
  induction l <;> first | grind [insertSortedBmbt] | grind (splits := 20) [insertSortedBmbt, Option.isSome]
theorem insertSortedBmbt_ins (e : BmbtRec) (l : List BmbtRec) (x : BmbtRec) : x ∈ insertSortedBmbt e l ↔ x = e ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedBmbt] | grind (splits := 20) [insertSortedBmbt, Option.isSome]
theorem totalBmbtBlocks_insertSortedBmbt (e : BmbtRec) (l : List BmbtRec) : totalBmbtBlocks (insertSortedBmbt e l) = totalBmbtBlocks l + (e.brBlockcount) := by
  induction l <;> first | grind [insertSortedBmbt, totalBmbtBlocks] | grind (splits := 20) [insertSortedBmbt, totalBmbtBlocks, Option.isSome]
theorem totalBmbtBlocks_app_add  (l m : List BmbtRec) : totalBmbtBlocks  (l ++ m) = totalBmbtBlocks  l + totalBmbtBlocks  m := by
  induction l <;> first | grind [totalBmbtBlocks] | grind (splits := 20) [totalBmbtBlocks, Option.isSome]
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
theorem totalBmbtBlocks_ml_hh  (l : List BmbtRec) (e : BmbtRec) (h : e ∈ l) : totalBmbtBlocks  [e] ≤ totalBmbtBlocks  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalBmbtBlocks]; omega
                    · have := ih g; simp only [totalBmbtBlocks] at *; omega
grind_pattern totalBmbtBlocks_ml_hh => totalBmbtBlocks  l, e ∈ l
theorem insertSortedBmbt_ip_hh (e0 : BmbtRec) (l : List BmbtRec) : (insertSortedBmbt e0 l).Perm (e0 :: l) := by
  induction l with
  | nil => simp [insertSortedBmbt]
  | cons a0 t ih => simp only [insertSortedBmbt]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSortedBmbt_im_hh (e0 : BmbtRec) (l : List BmbtRec) (x : BmbtRec) : x ∈ insertSortedBmbt e0 l ↔ x = e0 ∨ x ∈ l := by
  rw [(insertSortedBmbt_ip_hh e0 l).mem_iff, List.mem_cons]
grind_pattern insertSortedBmbt_im_hh => x ∈ insertSortedBmbt e0 l
theorem insertSortedBmbt_il_hh (e0 : BmbtRec) (l : List BmbtRec) : (insertSortedBmbt e0 l).length = l.length + 1 := by
  rw [(insertSortedBmbt_ip_hh e0 l).length_eq, List.length_cons]
grind_pattern insertSortedBmbt_il_hh => (insertSortedBmbt e0 l).length
theorem totalBmbtBlocks_insertSortedBmbt_is_hh  (e0 : BmbtRec) (l : List BmbtRec) : totalBmbtBlocks  (insertSortedBmbt e0 l) = totalBmbtBlocks  l + totalBmbtBlocks  [e0] := by
  induction l with
  | nil => simp [insertSortedBmbt, totalBmbtBlocks]
  | cons a0 t ih => simp only [insertSortedBmbt]; split <;> simp only [totalBmbtBlocks] at * <;> omega
grind_pattern totalBmbtBlocks_insertSortedBmbt_is_hh => totalBmbtBlocks  (insertSortedBmbt e0 l)
--auto
theorem bq (a b : XfsExntState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem cb (a b : BmbtRec) : canBmbtMerge a b = true ↔ a.brStartoff + a.brBlockcount = b.brStartoff ∧ a.brStartblock + a.brBlockcount = b.brStartblock ∧ a.brState = b.brState := by
  simp only [canBmbtMerge, Bool.and_eq_true, beq_iff_eq, bq, decide_eq_true_eq, and_assoc]
def R (a b : BmbtRec) : Prop := a.brStartoff + a.brBlockcount ≤ b.brStartoff ∧ canBmbtMerge a b = false
def G (l : List BmbtRec) : Prop := (∀ x ∈ l, x.brBlockcount > 0) ∧ l.Pairwise R
theorem gp (a b : BmbtRec) (h : a.brStartoff + a.brBlockcount < b.brStartoff) : R a b := ⟨by omega, Bool.eq_false_iff.2 fun k => by have := ((cb _ _).1 k).1; omega⟩
theorem sg (l : List BmbtRec) : SortedBmbt l ↔ G l := by
  induction l with
  | nil => exact ⟨fun _ => ⟨fun x m => (by cases m), List.Pairwise.nil⟩, fun _ => trivial⟩
  | cons a t ih =>
    cases t with
    | nil => exact ⟨fun h => ⟨fun x m => by rw [List.mem_singleton.1 m]; exact h, List.pairwise_singleton _ _⟩, fun h => h.1 a (by simp)⟩
    | cons b u =>
      refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun h => ?_⟩
      · obtain ⟨g1, g2⟩ := ih.1 h4; refine ⟨fun x m => ?_, List.pairwise_cons.2 ⟨fun x m => ?_, g2⟩⟩
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact h1
          · exact g1 x m
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact ⟨h2, h3⟩
          · have := ((List.pairwise_cons.1 g2).1 x m).1; have := g1 b (by simp); exact gp _ _ (by omega)
      · have q := List.pairwise_cons.1 h.2; have r := q.1 b (by simp); exact ⟨h.1 a (by simp), r.1, r.2, ih.2 ⟨fun x m => h.1 x (List.mem_cons_of_mem _ m), q.2⟩⟩
def W (l : List BmbtRec) : Prop := (∀ x ∈ l, x.brBlockcount > 0) ∧ l.Pairwise (fun a b => a.brStartoff + a.brBlockcount ≤ b.brStartoff)
theorem im (e : BmbtRec) (l : List BmbtRec) : (insertSortedBmbt e l).Perm (e :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b t ih => simp only [insertSortedBmbt]; split
                   · exact List.Perm.refl _
                   · exact (ih.cons b).trans (List.Perm.swap _ _ _)
theorem tp (l r : List BmbtRec) (h : l.Perm r) : totalBmbtBlocks l = totalBmbtBlocks r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [totalBmbtBlocks, ih]
  | swap a b l => simp only [totalBmbtBlocks]; omega
  | trans _ _ a b => exact a.trans b
theorem iw (e : BmbtRec) (l : List BmbtRec) (p : e.brBlockcount > 0) (h : W l) (n : ∀ x ∈ l, overlapsBmbt e.brStartoff e.brBlockcount x ≠ true) : W (insertSortedBmbt e l) := by
  refine ⟨fun x m => ?_, ?_⟩
  · rcases List.mem_cons.1 ((im e l).mem_iff.1 m) with m | m
    · rw [m]; exact p
    · exact h.1 x m
  · induction l with
    | nil => exact List.pairwise_singleton _ _
    | cons b t ih =>
      have q := List.pairwise_cons.1 h.2; have hb := h.1 b (by simp); have nb := n b (by simp)
      simp only [overlapsBmbt, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at nb; simp only [insertSortedBmbt]; split
      · refine List.pairwise_cons.2 ⟨fun x m => ?_, h.2⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; omega
        · have := q.1 x m; omega
      · refine List.pairwise_cons.2 ⟨fun x m => ?_, ih ⟨fun x m => h.1 x (List.mem_cons_of_mem _ m), q.2⟩ (fun x m => n x (List.mem_cons_of_mem _ m))⟩; rcases List.mem_cons.1 ((im e t).mem_iff.1 m) with m | m
        · rw [m]; omega
        · exact q.1 x m
theorem cg (l : List BmbtRec) (h : W l) : G (coalesceBmbt l).1 ∧ totalBmbtBlocks (coalesceBmbt l).1 = totalBmbtBlocks l ∧ ∀ B, (∀ x ∈ l, B ≤ x.brStartoff) → ∀ x ∈ (coalesceBmbt l).1, B ≤ x.brStartoff := by
  induction l with
  | nil => exact ⟨⟨fun x m => (by cases m), List.Pairwise.nil⟩, rfl, fun B _ x m => (by cases m)⟩
  | cons e t ih =>
    have q := List.pairwise_cons.1 h.2; have pe := h.1 e (by simp)
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih ⟨fun x m => h.1 x (List.mem_cons_of_mem _ m), q.2⟩; have lb := a4 _ q.1
    simp only [coalesceBmbt]; revert a1 a2 a3 a4 lb; rcases coalesceBmbt t with ⟨c, m⟩; intro a1 a2 a3 a4 lb; dsimp only at a1 a2 a3 a4 lb ⊢
    cases c with
    | nil => refine ⟨⟨fun x m => by rw [List.mem_singleton.1 m]; exact pe, List.pairwise_singleton _ _⟩, by simp only [totalBmbtBlocks] at a3 ⊢; omega, fun B k x m => by rw [List.mem_singleton.1 m]; exact k e (by simp)⟩
    | cons b u =>
      have r := List.pairwise_cons.1 a2; have pb := a1 b (by simp); have lbb := lb b (by simp); dsimp only; split
      · rename_i z; have z := (cb _ _).1 z; refine ⟨⟨fun x m => ?_, List.pairwise_cons.2 ⟨fun x m => ?_, r.2⟩⟩, by simp only [totalBmbtBlocks, mergeBmbt] at a3 ⊢; omega, fun B k x m => ?_⟩
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; simp only [mergeBmbt]; omega
          · exact a1 x (List.mem_cons_of_mem _ m)
        · obtain ⟨w1, w2⟩ := r.1 x m; refine ⟨by simp only [mergeBmbt]; omega, Bool.eq_false_iff.2 fun k => Bool.eq_false_iff.1 w2 ((cb _ _).2 ?_)⟩
          obtain ⟨k1, k2, k3⟩ := (cb _ _).1 k; simp only [mergeBmbt] at k1 k2 k3; exact ⟨by omega, by omega, z.2.2.symm.trans k3⟩
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact k e (by simp)
          · exact a4 B (fun x m => k x (List.mem_cons_of_mem _ m)) x (List.mem_cons_of_mem _ m)
      · rename_i z; refine ⟨⟨fun x m => ?_, List.pairwise_cons.2 ⟨fun x m => ?_, a2⟩⟩, by simp only [totalBmbtBlocks] at a3 ⊢; omega, fun B k x m => ?_⟩
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact pe
          · exact a1 x m
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact ⟨lbb, Bool.eq_false_iff.2 z⟩
          · have := (r.1 x m).1; exact gp _ _ (by omega)
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact k e (by simp)
          · exact a4 B (fun x m => k x (List.mem_cons_of_mem _ m)) x m
def P (a x : BmbtRec) : Prop := x.brBlockcount > 0 ∧ a.brStartoff ≤ x.brStartoff ∧ x.brStartoff + x.brBlockcount ≤ a.brStartoff + a.brBlockcount ∧ x.brStartblock + a.brStartoff = a.brStartblock + x.brStartoff ∧ x.brState = a.brState
theorem pR (a b x y : BmbtRec) (h : R a b) (p : P a x) (q : P b y) : R x y := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨p1, p2, p3, p4, p5⟩ := p; obtain ⟨q1, q2, q3, q4, q5⟩ := q
  refine ⟨by omega, Bool.eq_false_iff.2 fun k => Bool.eq_false_iff.1 h2 ((cb _ _).2 ?_)⟩; obtain ⟨k1, k2, k3⟩ := (cb _ _).1 k; exact ⟨by omega, by omega, by rw [← p5, ← q5]; exact k3⟩
theorem po (o c : Nat) (hc : c > 0) (e : BmbtRec) (p : e.brBlockcount > 0) : (∀ x ∈ (punchOne o c e).1, P e x ∧ ∀ b, o ≤ b → b < o + c → ¬ (x.brStartoff ≤ b ∧ b < x.brStartoff + x.brBlockcount)) ∧ (punchOne o c e).1.Pairwise R ∧ totalBmbtBlocks (punchOne o c e).1 ≤ e.brBlockcount := by
  simp only [punchOne]; split
  · rename_i z; simp only [Bool.or_eq_true, decide_eq_true_eq] at z; refine ⟨fun x m => ?_, List.pairwise_singleton _ _, by simp [totalBmbtBlocks]⟩
    rw [List.mem_singleton.1 m]; exact ⟨⟨p, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩, fun b h1 h2 => by omega⟩
  · rename_i z; simp only [Bool.or_eq_true, decide_eq_true_eq] at z; split
    · rename_i y; simp only [Bool.and_eq_true, decide_eq_true_eq] at y; refine ⟨fun x m => ?_, List.pairwise_cons.2 ⟨fun x m => ?_, List.pairwise_singleton _ _⟩, by simp only [totalBmbtBlocks]; omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with m | m <;> rw [m] <;> refine ⟨⟨?_, ?_, ?_, ?_, rfl⟩, fun b h1 h2 => ?_⟩ <;> dsimp only <;> omega
      · rw [List.mem_singleton.1 m]; exact gp _ _ (by dsimp only; omega)
    · rename_i y; simp only [Bool.and_eq_true, decide_eq_true_eq] at y; by_cases a : e.brStartoff < o <;> by_cases b : o + c < e.brStartoff + e.brBlockcount
      · omega
      · simp only [if_pos a, if_neg b, List.append_nil]; refine ⟨fun x m => ?_, List.pairwise_singleton _ _, by simp only [totalBmbtBlocks]; omega⟩
        rw [List.mem_singleton.1 m]; refine ⟨⟨?_, ?_, ?_, ?_, rfl⟩, fun b h1 h2 => ?_⟩ <;> dsimp only <;> omega
      · simp only [if_neg a, if_pos b, List.nil_append]; refine ⟨fun x m => ?_, List.pairwise_singleton _ _, by simp only [totalBmbtBlocks]; omega⟩
        rw [List.mem_singleton.1 m]; refine ⟨⟨?_, ?_, ?_, ?_, rfl⟩, fun b h1 h2 => ?_⟩ <;> dsimp only <;> omega
      · simp only [if_neg a, if_neg b, List.append_nil]; exact ⟨fun x m => (by cases m), List.Pairwise.nil, Nat.zero_le _⟩
theorem ta (l r : List BmbtRec) : totalBmbtBlocks (l ++ r) = totalBmbtBlocks l + totalBmbtBlocks r := by
  induction l with
  | nil => simp [totalBmbtBlocks]
  | cons a t ih => simp only [List.cons_append, totalBmbtBlocks, ih]; omega
theorem pl (o c : Nat) (hc : c > 0) (l : List BmbtRec) (h : G l) : (∀ x ∈ (punchList o c l).1, (∃ e ∈ l, P e x) ∧ ∀ b, o ≤ b → b < o + c → ¬ (x.brStartoff ≤ b ∧ b < x.brStartoff + x.brBlockcount)) ∧ (punchList o c l).1.Pairwise R ∧ totalBmbtBlocks (punchList o c l).1 ≤ totalBmbtBlocks l := by
  induction l with
  | nil => exact ⟨fun x m => (by cases m), List.Pairwise.nil, Nat.le_refl _⟩
  | cons e t ih =>
    have q := List.pairwise_cons.1 h.2; obtain ⟨a1, a2, a3⟩ := po o c hc e (h.1 e (by simp)); obtain ⟨b1, b2, b3⟩ := ih ⟨fun x m => h.1 x (List.mem_cons_of_mem _ m), q.2⟩
    show (∀ x ∈ (punchOne o c e).1 ++ (punchList o c t).1, _) ∧ ((punchOne o c e).1 ++ (punchList o c t).1).Pairwise R ∧ totalBmbtBlocks ((punchOne o c e).1 ++ (punchList o c t).1) ≤ e.brBlockcount + totalBmbtBlocks t
    refine ⟨fun x m => ?_, List.pairwise_append.2 ⟨a2, b2, fun x m y n => ?_⟩, by rw [ta]; omega⟩
    · rcases List.mem_append.1 m with m | m
      · exact ⟨⟨e, by simp, (a1 x m).1⟩, (a1 x m).2⟩
      · obtain ⟨⟨d, d1, d2⟩, d3⟩ := b1 x m; exact ⟨⟨d, List.mem_cons_of_mem _ d1, d2⟩, d3⟩
    · obtain ⟨⟨d, d1, d2⟩, _⟩ := b1 y n; exact pR _ _ _ _ (q.1 d d1) (a1 x m).1 d2
theorem mn (b : Nat) (l : List BmbtRec) (h : ∀ x ∈ l, ¬ (x.brStartoff ≤ b ∧ b < x.brStartoff + x.brBlockcount)) : mapBlock b l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapBlock]; rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h a (by simp))]; exact ih fun x m => h x (List.mem_cons_of_mem _ m)
theorem step_ok (s : XfsBmapState) (o : BmapOp) (h : ValidBmbt s) : ValidBmbt (stepBmbt s o) := by
  have g := (sg _).1 h.1; have h2 := h.2
  cases o with
  | addExtent a b c t =>
    simp only [stepBmbt]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq, List.any_eq_true, not_exists, not_and] at z
      obtain ⟨a1, a2, -⟩ := cg _ (iw ⟨a, b, c, t⟩ _ (Nat.pos_of_ne_zero z.1) ⟨g.1, g.2.imp fun h => h.1⟩ z.2)
      refine ⟨(sg _).2 a1, ?_⟩; show s.nblocks + c = totalBmbtBlocks (coalesceBmbt _).1; rw [a2, tp _ _ (im _ _)]; simp only [totalBmbtBlocks]; omega
  | punchHole a c =>
    simp only [stepBmbt]; split
    · exact h
    · rename_i z; obtain ⟨a1, a2, a3⟩ := pl a c (Nat.pos_of_ne_zero (by simpa using z)) _ g
      refine ⟨(sg _).2 ⟨fun x m => ?_, a2⟩, ?_⟩
      · obtain ⟨⟨_, _, q⟩, _⟩ := a1 x m; exact q.1
      · show s.nblocks - (totalBmbtBlocks s.extents - totalBmbtBlocks (punchList a c s.extents).1) = totalBmbtBlocks (punchList a c s.extents).1; omega
theorem c7 (s : XfsBmapState) (o c : Nat) (h : ValidBmbt s) (p : c > 0) (b : Nat) (h1 : o ≤ b) (h2 : b < o + c) : mapBlock b (stepBmbt s (.punchHole o c)).extents = none := by
  simp only [stepBmbt]; rw [if_neg (by simp; omega)]; exact mn _ _ fun x m => ((pl o c p _ ((sg _).1 h.1)).1 x m).2 b h1 h2
--nohint bq
--nohint cb
--nohint R
--nohint G
--nohint gp
--nohint sg
--nohint W
--nohint im
--nohint tp
--nohint iw
--nohint cg
--nohint P
--nohint pR
--nohint po
--nohint ta
--nohint pl
--nohint mn
--nohint c7



theorem run_ok (ops : List BmapOp) : ∀ s, ValidBmbt s → ValidBmbt (runBmbt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBmbt (initBmbt ) := by
  first | (simp [ValidBmbt, initBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add]; done) | grind [ValidBmbt, initBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add] | (simp [ValidBmbt, initBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add]; omega)
theorem reach_ok  (ops : List BmapOp) : ValidBmbt (runBmbt (initBmbt ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBmbt (initBmbt ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBmbt, initBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add]; done) | grind [ValidBmbt, initBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add] | (simp [ValidBmbt, initBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add]; omega))
  · rfl
  · rfl
  · rfl
  · grind [ValidBmbt, stepBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add]
  · grind [ValidBmbt, stepBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add]
  · grind [ValidBmbt, stepBmbt, canBmbtMerge, mergeBmbt, overlapsBmbt, insertSortedBmbt, coalesceBmbt, punchOne, punchList, totalBmbtBlocks, mapBlock, SortedBmbt, totalBmbtBlocks_append, insertSortedBmbt_ins_len, insertSortedBmbt_ins, totalBmbtBlocks_insertSortedBmbt, totalBmbtBlocks_app_add]
  · rename_i a b c d e; exact c7 _ _ _ a b c d e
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
