/-
  AutoPrize (autoprize.org), problem linux-mm-vma-split-merge-compat-partition-nonzero
  Accepted 2026-12-31, proof id 60238, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalMappedPages_append (l m : List Vma) : totalMappedPages (l ++ m) = totalMappedPages l + totalMappedPages m := by
  induction l <;> first | grind [totalMappedPages] | grind (splits := 20) [totalMappedPages, Option.isSome]
theorem insertSortedVma_ins_len (v : Vma) (l : List Vma) : (insertSortedVma v l).length = l.length + 1 := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem insertSortedVma_ins (v : Vma) (l : List Vma) (x : Vma) : x ∈ insertSortedVma v l ↔ x = v ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem totalMappedPages_insertSortedVma (v : Vma) (l : List Vma) : totalMappedPages (insertSortedVma v l) = totalMappedPages l + ((v.vmEnd - v.vmStart)) := by
  induction l <;> first | grind [insertSortedVma, totalMappedPages] | grind (splits := 20) [insertSortedVma, totalMappedPages, Option.isSome]
theorem updFlagsList_len_le (sAddr eAddr newFlags : Nat) (l : List Vma) : (updFlagsList sAddr eAddr newFlags l).length ≤ l.length := by
  induction l <;> first | grind [updFlagsList] | grind (splits := 20) [updFlagsList, Option.isSome]
theorem updFlagsList_len_eq (sAddr eAddr newFlags : Nat) (l : List Vma) : (updFlagsList sAddr eAddr newFlags l).length = l.length := by
  induction l <;> first | grind [updFlagsList] | grind (splits := 20) [updFlagsList, Option.isSome]
theorem totalMappedPages_updFlagsList_eq (sAddr eAddr newFlags : Nat) (l : List Vma) : totalMappedPages (updFlagsList sAddr eAddr newFlags l) = totalMappedPages l := by
  induction l <;> first | grind [updFlagsList, totalMappedPages] | grind (splits := 20) [updFlagsList, totalMappedPages, Option.isSome]
theorem totalMappedPages_updFlagsList_le (sAddr eAddr newFlags : Nat) (l : List Vma) : totalMappedPages (updFlagsList sAddr eAddr newFlags l) ≤ totalMappedPages l := by
  induction l <;> first | grind [updFlagsList, totalMappedPages] | grind (splits := 20) [updFlagsList, totalMappedPages, Option.isSome]
theorem overlapsVma_gx (v : Vma) (l : List Vma) : overlapsVma v l = true ↔ ∃ x ∈ l, ((!(v.vmEnd ≤ x.vmStart || x.vmEnd ≤ v.vmStart))) := by
  induction l <;> first | grind [overlapsVma] | grind (splits := 20) [overlapsVma, Option.isSome]
theorem SortedDisjointVmas_st (a : Vma) (l : List Vma) (h : SortedDisjointVmas (a :: l)) : SortedDisjointVmas l := by
  induction l <;> first | grind [SortedDisjointVmas] | grind (splits := 20) [SortedDisjointVmas, Option.isSome]
theorem insertSortedVma_mem (r x : Vma) (l : List Vma) (h : x ∈ insertSortedVma r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedVma] | grind (splits := 20) [insertSortedVma, Option.isSome]
theorem overlapsVma_app_or (v : Vma) (l m : List Vma) : overlapsVma v (l ++ m) = (overlapsVma v l || overlapsVma v m) := by
  induction l <;> first | grind [overlapsVma] | grind (splits := 20) [overlapsVma, Option.isSome]
theorem totalMappedPages_app_add  (l m : List Vma) : totalMappedPages  (l ++ m) = totalMappedPages  l + totalMappedPages  m := by
  induction l <;> first | grind [totalMappedPages] | grind (splits := 20) [totalMappedPages, Option.isSome]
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
theorem totalMappedPages_ml_hh  (l : List Vma) (e : Vma) (h : e ∈ l) : totalMappedPages  [e] ≤ totalMappedPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalMappedPages]; omega
                    · have := ih g; simp only [totalMappedPages] at *; omega
grind_pattern totalMappedPages_ml_hh => totalMappedPages  l, e ∈ l
theorem totalMappedPages_updFlagsList_lx_hh  (sAddr0 eAddr0 newFlags0 : Nat) (l : List Vma) : totalMappedPages  (updFlagsList sAddr0 eAddr0 newFlags0 l) ≤ totalMappedPages  l := by
  induction l with
  | nil => simp [updFlagsList, totalMappedPages]
  | cons a0 t ih => simp only [updFlagsList, totalMappedPages]; (repeat' split) <;> simp_all [totalMappedPages] <;> omega
grind_pattern totalMappedPages_updFlagsList_lx_hh => totalMappedPages  (updFlagsList sAddr0 eAddr0 newFlags0 l)
theorem insertSortedVma_ip_hh (v0 : Vma) (l : List Vma) : (insertSortedVma v0 l).Perm (v0 :: l) := by
  induction l with
  | nil => simp [insertSortedVma]
  | cons a0 t ih => simp only [insertSortedVma]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSortedVma_im_hh (v0 : Vma) (l : List Vma) (x : Vma) : x ∈ insertSortedVma v0 l ↔ x = v0 ∨ x ∈ l := by
  rw [(insertSortedVma_ip_hh v0 l).mem_iff, List.mem_cons]
grind_pattern insertSortedVma_im_hh => x ∈ insertSortedVma v0 l
theorem insertSortedVma_il_hh (v0 : Vma) (l : List Vma) : (insertSortedVma v0 l).length = l.length + 1 := by
  rw [(insertSortedVma_ip_hh v0 l).length_eq, List.length_cons]
grind_pattern insertSortedVma_il_hh => (insertSortedVma v0 l).length
theorem totalMappedPages_insertSortedVma_is_hh  (v0 : Vma) (l : List Vma) : totalMappedPages  (insertSortedVma v0 l) = totalMappedPages  l + totalMappedPages  [v0] := by
  induction l with
  | nil => simp [insertSortedVma, totalMappedPages]
  | cons a0 t ih => simp only [insertSortedVma]; split <;> simp only [totalMappedPages] at * <;> omega
grind_pattern totalMappedPages_insertSortedVma_is_hh => totalMappedPages  (insertSortedVma v0 l)
--auto
def S (lo : Nat) : List Vma → Prop
  | [] => True
  | v :: r => lo ≤ v.vmStart ∧ v.vmStart < v.vmEnd ∧ S v.vmEnd r
theorem s1 (l : List Vma) : ∀ lo, S lo l → (∀ v ∈ l, lo ≤ v.vmStart ∧ v.vmStart < v.vmEnd) ∧ SortedDisjointVmas l := by
  induction l with
  | nil => exact fun _ _ => ⟨fun v m => (by cases m), trivial⟩
  | cons a t ih =>
    intro lo h; have q := ih _ h.2.2; have a1 := h.1; have a2 := h.2.1; refine ⟨fun v m => ?_, ?_⟩
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; exact ⟨a1, a2⟩
      · have := q.1 v m; omega
    · cases t with
      | nil => trivial
      | cons b r => exact ⟨h.2.2.1, q.2⟩
theorem s2 (l : List Vma) : ∀ lo, (∀ v ∈ l, v.vmStart < v.vmEnd) → SortedDisjointVmas l → (∀ a, l.head? = some a → lo ≤ a.vmStart) → S lo l := by
  induction l with
  | nil => intros; trivial
  | cons a t ih =>
    intro lo h g k; refine ⟨k a rfl, h a (by simp), ih _ (fun v m => h v (List.mem_cons_of_mem _ m)) ?_ ?_⟩
    · cases t with
      | nil => trivial
      | cons b r => exact g.2
    · intro b e; cases t with
      | nil => cases e
      | cons c r => cases e; exact g.1
theorem vs (s : VmaTreeState) (h : ValidVmaTree s) : S 0 s.vmas := s2 _ 0 h.1 h.2 (fun _ _ => Nat.zero_le _)
theorem sv (s : VmaTreeState) (h : S 0 s.vmas) : ValidVmaTree s := ⟨fun v m => ((s1 _ _ h).1 v m).2, (s1 _ _ h).2⟩
theorem si (v : Vma) (a : v.vmStart < v.vmEnd) (l : List Vma) : ∀ lo, lo ≤ v.vmStart → S lo l → overlapsVma v l = false → S lo (insertSortedVma v l) := by
  induction l with
  | nil => exact fun lo b _ _ => ⟨b, a, trivial⟩
  | cons x r ih =>
    intro lo b h o; simp only [overlapsVma, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at o
    have h1 := h.1; have h2 := h.2.1; simp only [insertSortedVma]; split
    · exact ⟨b, a, by rcases o.1 with o | o <;> omega, h.2⟩
    · exact ⟨h.1, h.2.1, ih _ (by rcases o.1 with o | o <;> omega) h.2.2 o.2⟩
theorem ss (c : Nat) (l : List Vma) : ∀ lo l', S lo l → splitVmaList c l = some l' → S lo l' ∧ l'.length = l.length + 1 ∧ totalMappedPages l' = totalMappedPages l ∧ ∀ x, mappedAt x l' = mappedAt x l := by
  induction l with
  | nil => intro lo l' h e; cases e
  | cons v r ih =>
    intro lo l' h e; simp only [splitVmaList] at e; split at e
    · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; cases e
      refine ⟨⟨h.1, z.1, Nat.le_refl _, z.2, h.2.2⟩, rfl, ?_, fun x => ?_⟩
      · simp only [totalMappedPages]; omega
      · simp only [mappedAt, Bool.and_eq_true, decide_eq_true_eq]
        by_cases x1 : v.vmStart ≤ x ∧ x < v.vmEnd
        · rw [if_pos x1]; by_cases x2 : x < c
          · rw [if_pos ⟨x1.1, x2⟩]
          · rw [if_neg (by omega), if_pos ⟨by omega, x1.2⟩, show v.vmPgoff + (c - v.vmStart) + (x - c) = v.vmPgoff + (x - v.vmStart) by omega]
        · rw [if_neg (by omega), if_neg (by omega), if_neg x1]
    · cases q : splitVmaList c r with
      | none => rw [q] at e; cases e
      | some r' => rw [q] at e; cases e; have q := ih _ _ h.2.2 q
                   exact ⟨⟨h.1, h.2.1, q.1⟩, congrArg (· + 1) q.2.1, by simp only [totalMappedPages, q.2.2.1], fun x => by simp only [mappedAt, q.2.2.2 x]⟩
theorem sm (c : Nat) (l : List Vma) : ∀ lo l', S lo l → mergeVmaList c l = some l' → (S lo l' ∧ l'.length + 1 = l.length ∧ totalMappedPages l' = totalMappedPages l ∧ ∀ x, mappedAt x l' = mappedAt x l) ∧ ∃ p ∈ l, ∃ q ∈ l, p.vmEnd = c ∧ q.vmStart = c ∧ vmaCompat p q = true := by
  induction l with
  | nil => intro lo l' h e; cases e
  | cons a t ih =>
    intro lo l' h e; cases t with
    | nil => cases e
    | cons b r =>
      simp only [mergeVmaList] at e; split at e
      · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq] at z; cases e
        have w := z.2; simp only [vmaCompat, Bool.and_eq_true, beq_iff_eq] at w; have h1 := h.2.1; have h2 := h.2.2.2.1
        refine ⟨⟨⟨h.1, by show a.vmStart < b.vmEnd; omega, h.2.2.2.2⟩, rfl, ?_, fun x => ?_⟩, a, by simp, b, by simp, z.1.1, z.1.2, z.2⟩
        · simp only [totalMappedPages]; omega
        · simp only [mappedAt, Bool.and_eq_true, decide_eq_true_eq]
          by_cases x1 : a.vmStart ≤ x ∧ x < b.vmEnd
          · rw [if_pos x1]; by_cases x2 : x < a.vmEnd
            · rw [if_pos ⟨x1.1, x2⟩]
            · rw [if_neg (by omega), if_pos ⟨by omega, x1.2⟩, w.1.1.2, w.1.2, ← w.2, show a.vmPgoff + (a.vmEnd - a.vmStart) + (x - b.vmStart) = a.vmPgoff + (x - a.vmStart) by omega]
          · rw [if_neg x1, if_neg (by omega), if_neg (by omega)]
      · cases q : mergeVmaList c (b :: r) with
        | none => rw [q] at e; cases e
        | some r' => rw [q] at e; cases e; obtain ⟨q, p1, m1, p2, m2, w⟩ := ih _ _ h.2.2 q
                     exact ⟨⟨⟨h.1, h.2.1, q.1⟩, congrArg (· + 1) q.2.1, by simp only [totalMappedPages] at q ⊢; rw [q.2.2.1], fun x => by have := q.2.2.2 x; simp only [mappedAt] at this ⊢; rw [this]⟩, p1, List.mem_cons_of_mem _ m1, p2, List.mem_cons_of_mem _ m2, w⟩
theorem su (a b f : Nat) (l : List Vma) : ∀ lo, S lo l → S lo (updFlagsList a b f l) := by
  induction l with
  | nil => exact fun _ h => h
  | cons v r ih => intro lo h; simp only [updFlagsList]; split
                   · exact h
                   · exact ⟨h.1, h.2.1, ih _ h.2.2⟩
theorem uq (l : List Vma) : ∀ lo, S lo l → ∀ p ∈ l, ∀ q ∈ l, p.vmEnd = q.vmEnd ∨ p.vmStart = q.vmStart → p = q := by
  induction l with
  | nil => intro _ _ p m; cases m
  | cons a t ih =>
    intro lo h p m q k e; have T := (s1 _ _ h.2.2).1; have h1 := h.2.1
    rcases List.mem_cons.1 m with m | m <;> rcases List.mem_cons.1 k with k | k
    · rw [m, k]
    · have := T q k; subst m; omega
    · have := T p m; subst k; omega
    · exact ih _ h.2.2 p m q k e
theorem step_ok (s : VmaTreeState) (op : VmaOp) (h : ValidVmaTree s) : ValidVmaTree (stepVmaTree s op) := by
  have g := vs s h; cases op with
  | insertVma v => simp only [stepVmaTree]; split
                   · exact h
                   · rename_i z; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at z
                     exact sv _ (si v (by omega) _ _ (Nat.zero_le _) g (Bool.eq_false_iff.2 z.2))
  | splitVma c => simp only [stepVmaTree]; split
                  · exact h
                  · rename_i e; exact sv _ (ss _ _ _ _ g e).1
  | mergeAdjacent c => simp only [stepVmaTree]; split
                       · exact h
                       · rename_i e; exact sv _ (sm _ _ _ _ g e).1.1
  | changeFlags a b f => exact sv _ (su _ _ _ _ _ g)
theorem k1 (s : VmaTreeState) (c : Nat) (l' : List Vma) (h : ValidVmaTree s) (e : splitVmaList c s.vmas = some l') : (stepVmaTree s (.splitVma c)).vmas.length = s.vmas.length + 1 ∧ totalMappedPages (stepVmaTree s (.splitVma c)).vmas = totalMappedPages s.vmas ∧ ∀ x, mappedAt x (stepVmaTree s (.splitVma c)).vmas = mappedAt x s.vmas := by
  simp only [stepVmaTree, e]; exact (ss _ _ _ _ (vs s h) e).2
theorem k2 (s : VmaTreeState) (c : Nat) (l' : List Vma) (h : ValidVmaTree s) (e : mergeVmaList c s.vmas = some l') : (stepVmaTree s (.mergeAdjacent c)).vmas.length + 1 = s.vmas.length ∧ totalMappedPages (stepVmaTree s (.mergeAdjacent c)).vmas = totalMappedPages s.vmas ∧ ∀ x, mappedAt x (stepVmaTree s (.mergeAdjacent c)).vmas = mappedAt x s.vmas := by
  simp only [stepVmaTree, e]; exact (sm _ _ _ _ (vs s h) e).1.2
theorem k3 (s : VmaTreeState) (a b : Vma) (c : Nat) (h : ValidVmaTree s) (ma : a ∈ s.vmas) (mb : b ∈ s.vmas) (e1 : a.vmEnd = c) (e2 : b.vmStart = c) (n : vmaCompat a b = false) : stepVmaTree s (.mergeAdjacent c) = { s with rejectCount := s.rejectCount + 1 } := by
  cases e : mergeVmaList c s.vmas with
  | none => simp only [stepVmaTree, e]
  | some l' => obtain ⟨_, p, mp, q, mq, w1, w2, w3⟩ := sm _ _ _ _ (vs s h) e
               rw [uq _ _ (vs s h) p mp a ma (Or.inl (w1.trans e1.symm)), uq _ _ (vs s h) q mq b mb (Or.inr (w2.trans e2.symm)), n] at w3; cases w3
--nohint S
--nohint s1
--nohint s2
--nohint vs
--nohint sv
--nohint si
--nohint ss
--nohint sm
--nohint su
--nohint uq
--nohint k1
--nohint k2
--nohint k3



theorem run_ok (ops : List VmaOp) : ∀ s, ValidVmaTree s → ValidVmaTree (runVmaTree s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidVmaTree (initVmaTree ) := by
  first | (simp [ValidVmaTree, initVmaTree, vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, SortedDisjointVmas, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add]; done) | grind [ValidVmaTree, initVmaTree, vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, SortedDisjointVmas, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add] | (simp [ValidVmaTree, initVmaTree, vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, SortedDisjointVmas, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add]; omega)
theorem reach_ok  (ops : List VmaOp) : ValidVmaTree (runVmaTree (initVmaTree ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runVmaTree (initVmaTree ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVmaTree, initVmaTree, vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, SortedDisjointVmas, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add]; done) | grind [ValidVmaTree, initVmaTree, vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, SortedDisjointVmas, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add] | (simp [ValidVmaTree, initVmaTree, vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, SortedDisjointVmas, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add]; omega))
  · (simp_all [vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, initVmaTree, stepVmaTree, runVmaTree, SortedDisjointVmas, ValidVmaTree, vmaWitnessTrace, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add]; done)
  · (simp_all [vmaCompat, overlapsVma, insertSortedVma, splitVmaList, mergeVmaList, updFlagsList, mappedAt, totalMappedPages, initVmaTree, stepVmaTree, runVmaTree, SortedDisjointVmas, ValidVmaTree, vmaWitnessTrace, totalMappedPages_append, insertSortedVma_ins_len, insertSortedVma_ins, totalMappedPages_insertSortedVma, updFlagsList_len_le, updFlagsList_len_eq, totalMappedPages_updFlagsList_eq, totalMappedPages_updFlagsList_le, overlapsVma_gx, SortedDisjointVmas_st, insertSortedVma_mem, overlapsVma_app_or, totalMappedPages_app_add]; done)
  · exact (k1 _ _ _ (by assumption) (by assumption)).1
  · exact (k1 _ _ _ (by assumption) (by assumption)).2.1
  · exact (k1 _ _ _ (by assumption) (by assumption)).2.2 _
  · exact (k2 _ _ _ (by assumption) (by assumption)).1
  · exact (k2 _ _ _ (by assumption) (by assumption)).2.1
  · exact (k2 _ _ _ (by assumption) (by assumption)).2.2 _
  · rename_i s a b c h ma mb e1 e2 n; rw [k3 s a b c h ma mb e1 e2 n]
  · rename_i s a b c h ma mb e1 e2 n; rw [k3 s a b c h ma mb e1 e2 n]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
