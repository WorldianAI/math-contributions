/-
  AutoPrize (autoprize.org), problem linux-mm-cma-bitmap-aligned-disjoint-release-conservation
  Accepted 2026-12-31, proof id 60237, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findAlloc_mem (k : Nat) (l : List CmaAlloc) (e : CmaAlloc) (h : findAlloc k l = some e) : e ∈ l ∧ e.allocId = k := by
  induction l <;> first | grind [findAlloc] | grind (splits := 20) [findAlloc, Option.isSome]
theorem findAlloc_none (k : Nat) (l : List CmaAlloc) (h : findAlloc k l = none) : ∀ e ∈ l, e.allocId ≠ k := by
  induction l <;> first | grind [findAlloc] | grind (splits := 20) [findAlloc, Option.isSome]
theorem findAlloc_isNone (k : Nat) (l : List CmaAlloc) (h : (findAlloc k l).isSome = false) : findAlloc k l = none := by
  induction l <;> first | grind [findAlloc, Option.isSome] | grind (splits := 20) [findAlloc, Option.isSome, Option.isSome]
theorem findAlloc_uniq (l : List CmaAlloc) (e : CmaAlloc) (hn : NoDupAllocs l) (h : e ∈ l) : findAlloc e.allocId l = some e := by
  induction l <;> first | grind [findAlloc, NoDupAllocs] | grind (splits := 20) [findAlloc, NoDupAllocs, Option.isSome]
theorem sumAllocBits_findAlloc_le (k : Nat) (l : List CmaAlloc) (e : CmaAlloc) (h : findAlloc k l = some e) : (e.count) ≤ sumAllocBits l := by
  induction l <;> first | grind [findAlloc, sumAllocBits] | grind (splits := 20) [findAlloc, sumAllocBits, Option.isSome]
theorem sumAllocBits_removeAlloc (k : Nat) (l : List CmaAlloc) (e : CmaAlloc) (h : findAlloc k l = some e) : sumAllocBits (removeAlloc k l) + (e.count) = sumAllocBits l := by
  induction l <;> first | grind [findAlloc, removeAlloc, sumAllocBits] | grind (splits := 20) [findAlloc, removeAlloc, sumAllocBits, Option.isSome]
theorem removeAlloc_len (k : Nat) (l : List CmaAlloc) (e : CmaAlloc) (h : findAlloc k l = some e) : (removeAlloc k l).length + 1 = l.length := by
  induction l <;> first | grind [findAlloc, removeAlloc] | grind (splits := 20) [findAlloc, removeAlloc, Option.isSome]
theorem removeAlloc_mem (k : Nat) (l : List CmaAlloc) (x : CmaAlloc) (h : x ∈ removeAlloc k l) : x ∈ l := by
  induction l <;> first | grind [removeAlloc] | grind (splits := 20) [removeAlloc, Option.isSome]
theorem NoDupAllocs_removeAlloc (k : Nat) (l : List CmaAlloc) (h : NoDupAllocs l) : NoDupAllocs (removeAlloc k l) := by
  induction l <;> first | grind [removeAlloc, NoDupAllocs, removeAlloc_mem] | grind (splits := 20) [removeAlloc, NoDupAllocs, removeAlloc_mem, Option.isSome]
theorem removeAlloc_ne (k : Nat) (l : List CmaAlloc) (x : CmaAlloc) (hn : NoDupAllocs l) (h : x ∈ removeAlloc k l) : x.allocId ≠ k := by
  induction l <;> first | grind [removeAlloc, NoDupAllocs, removeAlloc_mem] | grind (splits := 20) [removeAlloc, NoDupAllocs, removeAlloc_mem, Option.isSome]
theorem countFreeBits_append (l m : List Bool) : countFreeBits (l ++ m) = countFreeBits l + countFreeBits m := by
  induction l <;> first | grind [countFreeBits] | grind (splits := 20) [countFreeBits, Option.isSome]
theorem sumAllocBits_append (l m : List CmaAlloc) : sumAllocBits (l ++ m) = sumAllocBits l + sumAllocBits m := by
  induction l <;> first | grind [sumAllocBits] | grind (splits := 20) [sumAllocBits, Option.isSome]
theorem NoDupAllocs_append (l : List CmaAlloc) (a : CmaAlloc) (h : NoDupAllocs l) (h2 : ∀ x ∈ l, x.allocId ≠ a.allocId) : NoDupAllocs (l ++ [a]) := by
  induction l <;> first | grind [NoDupAllocs] | grind (splits := 20) [NoDupAllocs, Option.isSome]
theorem NoDupAllocs_cat_allocId (l m : List CmaAlloc) : NoDupAllocs (l ++ m) ↔ NoDupAllocs l ∧ NoDupAllocs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.allocId ≠ y.allocId := by
  induction l <;> first | grind [NoDupAllocs] | grind (splits := 20) [NoDupAllocs, Option.isSome]
theorem findAlloc_gs (aid : Nat) (l : List CmaAlloc) (x : CmaAlloc) (h : findAlloc aid l = some x) : x ∈ l ∧ (x.allocId == aid) := by
  induction l <;> first | grind [findAlloc] | grind (splits := 20) [findAlloc, Option.isSome]
theorem findAlloc_gn (aid : Nat) (l : List CmaAlloc) (h : findAlloc aid l = none) : ∀ x ∈ l, ¬(x.allocId == aid) := by
  induction l <;> first | grind [findAlloc] | grind (splits := 20) [findAlloc, Option.isSome]
theorem removeAlloc_gm (aid : Nat) (l : List CmaAlloc) (x : CmaAlloc) (h : x ∈ removeAlloc aid l) : x ∈ l := by
  induction l <;> first | grind [removeAlloc] | grind (splits := 20) [removeAlloc, Option.isSome]
theorem removeAlloc_gk (aid : Nat) (l : List CmaAlloc) (x : CmaAlloc) (h : x ∈ l) (hc : ¬(x.allocId == aid)) : x ∈ removeAlloc aid l := by
  induction l <;> first | grind [removeAlloc] | grind (splits := 20) [removeAlloc, Option.isSome]
theorem removeAlloc_findAlloc_gl (aid : Nat) (l : List CmaAlloc) (h : (findAlloc aid l).isSome = true) : (removeAlloc aid l).length + 1 = l.length := by
  induction l <;> first | grind [removeAlloc, findAlloc, Option.isSome] | grind (splits := 20) [removeAlloc, findAlloc, Option.isSome, Option.isSome]
theorem countFreeBits_app_add  (l m : List Bool) : countFreeBits  (l ++ m) = countFreeBits  l + countFreeBits  m := by
  induction l <;> first | grind [countFreeBits] | grind (splits := 20) [countFreeBits, Option.isSome]
theorem sumAllocBits_app_add  (l m : List CmaAlloc) : sumAllocBits  (l ++ m) = sumAllocBits  l + sumAllocBits  m := by
  induction l <;> first | grind [sumAllocBits] | grind (splits := 20) [sumAllocBits, Option.isSome]
theorem removeAlloc_idn (k : Nat) (l : List CmaAlloc) (h : ∀ e ∈ l, e.allocId ≠ k) : removeAlloc k l = l := by
  induction l <;> first | grind [removeAlloc] | grind (splits := 20) [removeAlloc, Option.isSome]
theorem removeAlloc_findAlloc_l (k : Nat) (l : List CmaAlloc) (e : CmaAlloc) (h : NoDupAllocs l) (h2 : findAlloc k l = some e) : (removeAlloc k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupAllocs, removeAlloc, findAlloc, removeAlloc_idn] | grind (splits := 20) [NoDupAllocs, removeAlloc, findAlloc, removeAlloc_idn, Option.isSome]
theorem NoDupAllocs_n_hh (l : List CmaAlloc) : (NoDupAllocs l) ↔ (l.map (·.allocId)).Nodup := by
  induction l with
  | nil => simp [NoDupAllocs]
  | cons a0 t ih => simp only [NoDupAllocs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupAllocs_ap_id (a : CmaAlloc) (l : List CmaAlloc) (h : NoDupAllocs l) (h2 : ∀ x ∈ l, x.allocId ≠ a.allocId) : NoDupAllocs (l ++ [a]) := by
  rw [NoDupAllocs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeAlloc_allocId_s_hh (aid : Nat) (l : List CmaAlloc) : ((removeAlloc aid l).map (·.allocId)).Sublist (l.map (·.allocId)) := by
  induction l with
  | nil => simp [removeAlloc]
  | cons a0 t ih =>
    simp only [removeAlloc, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupAllocs_removeAlloc_id (aid : Nat) (l : List CmaAlloc) (h : NoDupAllocs l) : NoDupAllocs (removeAlloc aid l) := by
  rw [NoDupAllocs_n_hh] at h ⊢; exact h.sublist (removeAlloc_allocId_s_hh aid l)
theorem sumAllocBits_findAlloc_fle  (k0 : Nat) (l0 : List CmaAlloc) (e0 : CmaAlloc) (h : findAlloc k0 l0 = some e0) : e0.count ≤ sumAllocBits l0 := by
  induction l0 with
  | nil => simp [findAlloc] at h
  | cons a0 t0 ih =>
    simp only [findAlloc] at h; split at h
    · cases h; simp only [sumAllocBits]; omega
    · have := ih h; simp only [sumAllocBits]; omega
theorem sumAllocBits_removeAlloc_frm  (k0 : Nat) (l0 : List CmaAlloc) (e0 : CmaAlloc) (h : findAlloc k0 l0 = some e0) : sumAllocBits (removeAlloc k0 l0) + e0.count = sumAllocBits l0 := by
  induction l0 with
  | nil => simp [findAlloc] at h
  | cons a0 t0 ih =>
    simp only [findAlloc] at h; simp only [removeAlloc]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumAllocBits]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumAllocBits]; omega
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
theorem NoDupAllocs_CmaAlloc_allocId_uq_hh (l : List CmaAlloc) (hn : NoDupAllocs l) (x y : CmaAlloc) (hx : x ∈ l) (hy : y ∈ l) (e : x.allocId = y.allocId) : x = y := by
  rw [NoDupAllocs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findAlloc_pk_hh (aid0 : Nat) (l : List CmaAlloc) (e : CmaAlloc) (h : findAlloc aid0 l = some e) : e ∈ l ∧ (e.allocId == aid0) := by
  induction l generalizing e with
  | nil => simp [findAlloc] at h
  | cons a0 t ih => first | grind [findAlloc] | (simp only [findAlloc] at h; (repeat' split at h) <;> grind)
grind_pattern findAlloc_pk_hh => findAlloc aid0 l, some e
theorem findAlloc_pk (aid0 : Nat) (l : List CmaAlloc) (e : CmaAlloc) (h : findAlloc aid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findAlloc] at h
  | cons a0 t ih => first | grind [findAlloc] | (simp only [findAlloc] at h; (repeat' split at h) <;> grind)
theorem countFreeBits_ml_hh  (l : List Bool) (e : Bool) (h : e ∈ l) : countFreeBits  [e] ≤ countFreeBits  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countFreeBits]; omega
                    · have := ih g; simp only [countFreeBits] at *; omega
grind_pattern countFreeBits_ml_hh => countFreeBits  l, e ∈ l
theorem sumAllocBits_ml_hh  (l : List CmaAlloc) (e : CmaAlloc) (h : e ∈ l) : sumAllocBits  [e] ≤ sumAllocBits  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumAllocBits]; omega
                    · have := ih g; simp only [sumAllocBits] at *; omega
grind_pattern sumAllocBits_ml_hh => sumAllocBits  l, e ∈ l
theorem removeAlloc_rz_hh (aid0 : Nat) (l : List CmaAlloc) (h : ∀ y ∈ l, y.allocId ≠ aid0) : removeAlloc aid0 l = l := by
  induction l with
  | nil => simp [removeAlloc]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeAlloc, *]
theorem removeAlloc_rk_hh (aid0 : Nat) (l : List CmaAlloc) (hn : (l.map (·.allocId)).Nodup) (x : CmaAlloc) : x ∈ removeAlloc aid0 l ↔ x ∈ l ∧ x.allocId ≠ aid0 := by
  induction l with
  | nil => simp [removeAlloc]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeAlloc_rz_hh aid0 t; have hm : ∀ y ∈ t, y.allocId ≠ a0.allocId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.allocId = aid0
    · have w := hz (by rw [← c]; exact hm); simp [removeAlloc, c, w]; grind
    · simp [removeAlloc, c, i]; grind
theorem sumAllocBits_removeAlloc_rm_hh  (aid0 : Nat) (l : List CmaAlloc) (e : CmaAlloc) (hn : (l.map (·.allocId)).Nodup) (hm : e ∈ l) (hk : e.allocId = aid0) : sumAllocBits  (removeAlloc aid0 l) + sumAllocBits  [e] = sumAllocBits  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeAlloc_rz_hh aid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeAlloc, sumAllocBits, w, hk]; try omega
    · have := i g; have c : ¬ (a0.allocId = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeAlloc, sumAllocBits, c] at *; omega
theorem List_length_removeAlloc_rm_hh  (aid0 : Nat) (l : List CmaAlloc) (e : CmaAlloc) (hn : (l.map (·.allocId)).Nodup) (hm : e ∈ l) (hk : e.allocId = aid0) : List.length  (removeAlloc aid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeAlloc_rz_hh aid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeAlloc, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.allocId = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeAlloc, List.length_cons, c] at *; omega
theorem removeAlloc_NoDupAllocs_ri (aid0 : Nat) (l : List CmaAlloc) (hn : NoDupAllocs l) (x : CmaAlloc) (h : x ∈ removeAlloc aid0 l) : x ∈ l ∧ x.allocId ≠ aid0 := by
  rw [NoDupAllocs_n_hh] at hn; exact (removeAlloc_rk_hh _ l hn x).1 h
theorem sumAllocBits_removeAlloc_NoDupAllocs_rp_hh  (aid0 : Nat) (l : List CmaAlloc) (e : CmaAlloc) (hn : NoDupAllocs l) (hm : e ∈ l) (hk : e.allocId = aid0) : sumAllocBits  (removeAlloc aid0 l) + sumAllocBits  [e] = sumAllocBits  l := by
  rw [NoDupAllocs_n_hh] at hn; exact sumAllocBits_removeAlloc_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumAllocBits_removeAlloc_NoDupAllocs_rp_hh => sumAllocBits  (removeAlloc aid0 l), e ∈ l
theorem List_length_removeAlloc_NoDupAllocs_rp_hh  (aid0 : Nat) (l : List CmaAlloc) (e : CmaAlloc) (hn : NoDupAllocs l) (hm : e ∈ l) (hk : e.allocId = aid0) : List.length  (removeAlloc aid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupAllocs_n_hh] at hn; exact List_length_removeAlloc_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeAlloc_NoDupAllocs_rp_hh => List.length  (removeAlloc aid0 l), e ∈ l
theorem sumAllocBits_removeAlloc_lx_hh  (aid0 : Nat) (l : List CmaAlloc) : sumAllocBits  (removeAlloc aid0 l) ≤ sumAllocBits  l := by
  induction l with
  | nil => simp [removeAlloc, sumAllocBits]
  | cons a0 t ih => simp only [removeAlloc, sumAllocBits]; (repeat' split) <;> simp_all [sumAllocBits] <;> omega
grind_pattern sumAllocBits_removeAlloc_lx_hh => sumAllocBits  (removeAlloc aid0 l)
theorem NoDupAllocs_pw_hh (l : List CmaAlloc) : NoDupAllocs l ↔ l.Pairwise (fun uu vv => uu.allocId ≠ vv.allocId) := by
  induction l with
  | nil => simp [NoDupAllocs]
  | cons a t ih => first | (simp only [NoDupAllocs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupAllocs]
    | cons c u =>
      simp only [NoDupAllocs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupAllocs_sl_hh (l m : List CmaAlloc) (h : m.Sublist l) (h2 : NoDupAllocs l) : NoDupAllocs m := by
  rw [NoDupAllocs_pw_hh] at *; exact h2.sublist h
theorem NoDupAllocs_tail_sq (l : List CmaAlloc) (h : NoDupAllocs l) : NoDupAllocs l.tail := NoDupAllocs_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupAllocs_dropLast_sq (l : List CmaAlloc) (h : NoDupAllocs l) : NoDupAllocs l.dropLast := NoDupAllocs_sl_hh _ _ (List.dropLast_sublist _) h
theorem PairwiseDisjointAllocs_pw_hh (l : List CmaAlloc) : PairwiseDisjointAllocs l ↔ l.Pairwise (fun uu vv => AllocsDisjoint uu vv) := by
  induction l with
  | nil => simp [PairwiseDisjointAllocs]
  | cons a t ih => first | (simp only [PairwiseDisjointAllocs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [PairwiseDisjointAllocs]
    | cons c u =>
      simp only [PairwiseDisjointAllocs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem PairwiseDisjointAllocs_sl_hh (l m : List CmaAlloc) (h : m.Sublist l) (h2 : PairwiseDisjointAllocs l) : PairwiseDisjointAllocs m := by
  rw [PairwiseDisjointAllocs_pw_hh] at *; exact h2.sublist h
theorem PairwiseDisjointAllocs_tail_sq (l : List CmaAlloc) (h : PairwiseDisjointAllocs l) : PairwiseDisjointAllocs l.tail := PairwiseDisjointAllocs_sl_hh _ _ (List.tail_sublist _) h
theorem PairwiseDisjointAllocs_dropLast_sq (l : List CmaAlloc) (h : PairwiseDisjointAllocs l) : PairwiseDisjointAllocs l.dropLast := PairwiseDisjointAllocs_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeAlloc_sb_hh (aid0 : Nat) (l : List CmaAlloc) : (removeAlloc aid0 l).Sublist l := by
  induction l with
  | nil => simp [removeAlloc]
  | cons a0 t ih => simp only [removeAlloc]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupAllocs_removeAlloc_sq (aid0 : Nat) (l : List CmaAlloc) (h : NoDupAllocs l) : NoDupAllocs (removeAlloc aid0 l) := NoDupAllocs_sl_hh _ _ (removeAlloc_sb_hh aid0 l) h
theorem PairwiseDisjointAllocs_removeAlloc_sq (aid0 : Nat) (l : List CmaAlloc) (h : PairwiseDisjointAllocs l) : PairwiseDisjointAllocs (removeAlloc aid0 l) := PairwiseDisjointAllocs_sl_hh _ _ (removeAlloc_sb_hh aid0 l) h
--auto
theorem gs (a b : Nat) (v : Bool) (l : List Bool) : ∀ p, (setRangeFrom p a b v l).length = l.length ∧ ∀ i, i < l.length → getBitAt i (setRangeFrom p a b v l) = if a ≤ p + i ∧ p + i < b then v else getBitAt i l := by
  induction l with
  | nil => exact fun p => ⟨rfl, fun i h => (by cases h)⟩
  | cons x t ih => intro p; refine ⟨congrArg (· + 1) (ih _).1, fun i h => ?_⟩; cases i with
    | zero => simp only [setRangeFrom, getBitAt, Bool.and_eq_true, decide_eq_true_eq, Nat.add_zero]
    | succ i => have q := (ih (p + 1)).2 i (Nat.lt_of_succ_lt_succ h); simp only [setRangeFrom, getBitAt]; rw [q, show p + 1 + i = p + (i + 1) by omega]
theorem fr (a b : Nat) (l : List Bool) : ∀ p, rangeAllFreeFrom p a b l = true ↔ ∀ i, i < l.length → a ≤ p + i → p + i < b → getBitAt i l = false := by
  induction l with
  | nil => exact fun p => ⟨fun _ i h => (by cases h), fun _ => rfl⟩
  | cons x t ih =>
    intro p; simp only [rangeAllFreeFrom, Bool.and_eq_true, decide_eq_true_eq, ih]; constructor
    · rintro ⟨h, g⟩ i l1 l2 l3; cases i with
      | zero => rw [if_pos ⟨l2, l3⟩] at h; simpa [getBitAt] using h
      | succ i => exact g i (Nat.lt_of_succ_lt_succ l1) (by omega) (by omega)
    · intro h; refine ⟨?_, fun i l1 l2 l3 => h (i + 1) (Nat.succ_lt_succ l1) (by omega) (by omega)⟩
      split
      · rename_i z; have := h 0 (Nat.succ_pos _) z.1 z.2; simpa [getBitAt] using this
      · rfl
theorem ex (l : List Bool) : ∀ m : List Bool, l.length = m.length → (∀ i, i < l.length → getBitAt i l = getBitAt i m) → l = m := by
  induction l with
  | nil => intro m h _; cases m with
    | nil => rfl
    | cons _ _ => cases h
  | cons x t ih => intro m h g; cases m with
    | nil => cases h
    | cons y r => have a := g 0 (Nat.succ_pos _); have a : x = y := a
                  rw [a, ih r (Nat.succ.inj h) (fun i k => g (i + 1) (Nat.succ_lt_succ k))]
theorem c1 (a b : Nat) (l : List Bool) : ∀ p, (∀ i, i < l.length → a ≤ p + i → p + i < b → getBitAt i l = false) → countFreeBits (setRangeFrom p a b true l) + (min b (p + l.length) - max a p) = countFreeBits l := by
  induction l with
  | nil => intro p _; simp only [setRangeFrom, countFreeBits, List.length_nil]; omega
  | cons x t ih =>
    intro p h; have q := ih (p + 1) (fun i l1 l2 l3 => h (i + 1) (Nat.succ_lt_succ l1) (by omega) (by omega))
    simp only [setRangeFrom, countFreeBits, List.length_cons, Bool.and_eq_true, decide_eq_true_eq]; by_cases z : a ≤ p ∧ p < b
    · have y : x = false := h 0 (Nat.succ_pos _) z.1 z.2
      subst y; rw [if_pos z]; simp only [if_true, Bool.false_eq_true, if_false]; omega
    · rw [if_neg z]; omega
theorem c0 (a b : Nat) (l : List Bool) : ∀ p, (∀ i, i < l.length → a ≤ p + i → p + i < b → getBitAt i l = true) → countFreeBits (setRangeFrom p a b false l) = countFreeBits l + (min b (p + l.length) - max a p) := by
  induction l with
  | nil => intro p _; simp only [setRangeFrom, countFreeBits, List.length_nil]; omega
  | cons x t ih =>
    intro p h; have q := ih (p + 1) (fun i l1 l2 l3 => h (i + 1) (Nat.succ_lt_succ l1) (by omega) (by omega))
    simp only [setRangeFrom, countFreeBits, List.length_cons, Bool.and_eq_true, decide_eq_true_eq]; by_cases z : a ≤ p ∧ p < b
    · have y : x = true := h 0 (Nat.succ_pos _) z.1 z.2
      subst y; rw [if_pos z]; simp only [if_true, Bool.false_eq_true, if_false]; omega
    · rw [if_neg z]; omega
theorem nd (l : List CmaAlloc) : NoDupAllocs l ↔ l.Pairwise (fun a b => a.allocId ≠ b.allocId) := by
  induction l with
  | nil => simp [NoDupAllocs]
  | cons a t ih => simp only [NoDupAllocs, List.pairwise_cons, ih]
theorem pd (l : List CmaAlloc) : PairwiseDisjointAllocs l ↔ l.Pairwise AllocsDisjoint := by
  induction l with
  | nil => simp [PairwiseDisjointAllocs]
  | cons a t ih => simp only [PairwiseDisjointAllocs, List.pairwise_cons, ih]
theorem sa (p q : List CmaAlloc) : sumAllocBits (p ++ q) = sumAllocBits p + sumAllocBits q := by
  induction p with
  | nil => simp [sumAllocBits]
  | cons a t ih => simp only [List.cons_append, sumAllocBits, ih, Nat.add_assoc]
theorem rd (i : Nat) (l : List CmaAlloc) (a : CmaAlloc) (h : findAlloc i l = some a) : ∃ p q, l = p ++ a :: q ∧ removeAlloc i l = p ++ q := by
  induction l with
  | nil => cases h
  | cons b t ih => simp only [findAlloc, removeAlloc] at h ⊢; split at h
                   · rename_i z; cases h; rw [if_pos z]; exact ⟨[], t, rfl, rfl⟩
                   · rename_i z; rw [if_neg z]; obtain ⟨p, q, e, f⟩ := ih h; exact ⟨b :: p, q, by rw [e]; rfl, by rw [f]; rfl⟩
theorem fn (i : Nat) (l : List CmaAlloc) (h : ¬ (findAlloc i l).isSome = true) : ∀ x ∈ l, i ≠ x.allocId := by
  induction l with
  | nil => intro x m; cases m
  | cons b t ih => simp only [findAlloc] at h; split at h
                   · exact (h rfl).elim
                   · rename_i z; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact fun e => z (by simp [e])
                     · exact ih h x m
theorem ii (n : Nat) : ValidCma (initCma n) := by
  have L : ∀ n, (mkEmptyBitmap n).length = n ∧ countFreeBits (mkEmptyBitmap n) = n ∧ ∀ i, getBitAt i (mkEmptyBitmap n) = false := by
    intro n; induction n with
    | zero => exact ⟨rfl, rfl, fun i => by simp [mkEmptyBitmap, getBitAt]⟩
    | succ n ih => refine ⟨congrArg (· + 1) ih.1, ?_, fun i => ?_⟩
                   · simp only [mkEmptyBitmap, countFreeBits, ih.2.1, Bool.false_eq_true, if_false]; omega
                   · cases i with
                     | zero => rfl
                     | succ i => exact ih.2.2 i
  refine ⟨(L n).1, trivial, fun a m => (by cases m), trivial, fun i _ => ⟨fun h => ?_, fun ⟨a, m, _⟩ => (by cases m)⟩, (L n).2.1, rfl⟩
  have h : getBitAt i (mkEmptyBitmap n) = true := h
  rw [(L n).2.2] at h; cases h
theorem step_ok (s : CmaState) (op : CmaOp) (h : ValidCma s) : ValidCma (stepCma s op) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases op with
  | cmaAlloc i a c o =>
    simp only [stepCma]; split
    · exact h0
    · rename_i z; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at z; split
      · exact h0
      · rename_i y; split
        · exact h0
        · rename_i x; have x : rangeAllFree s.bitmap a c = true := by simpa using x
          have F := (fr a (a + c) s.bitmap 0).1 x; simp only [Nat.zero_add] at F
          have g := gs a (a + c) true s.bitmap 0; simp only [Nat.zero_add] at g
          have C := c1 a (a + c) s.bitmap 0 (by simpa only [Nat.zero_add] using F); rw [h1] at C F g
          refine ⟨g.1, ⟨fn _ _ z.2, h2⟩, fun b m => ?_, ⟨fun b m => ?_, h4⟩, fun j l => ?_, ?_, ?_⟩
          · rcases List.mem_cons.1 m with m | m
            · subst m; exact ⟨by show 1 ≤ c; omega, by show a + c ≤ s.bitmapLen; omega, by simpa using y⟩
            · exact h3 b m
          · show a + c ≤ b.startBit ∨ b.startBit + b.count ≤ a
            have k := h3 b m; refine Decidable.byContradiction fun n => ?_
            have e := (h5 (max a b.startBit) (by omega)).2 ⟨b, m, by omega, by omega⟩
            rw [F _ (by omega) (by omega) (by omega)] at e; cases e
          · show getBitAt j (setRangeFrom 0 a (a + c) true s.bitmap) = true ↔ _; rw [g.2 j l]; split
            · rename_i w; exact ⟨fun _ => ⟨_, List.mem_cons_self, w.1, w.2⟩, fun _ => rfl⟩
            · rename_i w; rw [h5 j l]; constructor
              · rintro ⟨b, m, r⟩; exact ⟨b, List.mem_cons_of_mem _ m, r⟩
              · rintro ⟨b, m, r⟩; rcases List.mem_cons.1 m with m | m
                · subst m; exact absurd r w
                · exact ⟨b, m, r⟩
          · show countFreeBits (setRangeFrom 0 a (a + c) true s.bitmap) = s.freeBits - c; omega
          · show s.freeBits - c + (c + sumAllocBits s.allocs) = s.bitmapLen; omega
  | cmaRelease i =>
    simp only [stepCma]; split
    · exact h0
    · rename_i a e; obtain ⟨p, q, e1, e2⟩ := rd _ _ _ e
      have ma : a ∈ s.allocs := by rw [e1]; simp
      have D := (pd _).1 h4; rw [e1, List.pairwise_middle (show ∀ {x y}, AllocsDisjoint x y → AllocsDisjoint y x from fun r => Or.symm r), List.pairwise_cons] at D
      have N := (nd _).1 h2; rw [e1, List.pairwise_middle (show ∀ {x y : CmaAlloc}, x.allocId ≠ y.allocId → y.allocId ≠ x.allocId from fun r => Ne.symm r), List.pairwise_cons] at N
      have ka := h3 a ma
      have g := gs a.startBit (a.startBit + a.count) false s.bitmap 0; simp only [Nat.zero_add] at g
      have C := c0 a.startBit (a.startBit + a.count) s.bitmap 0 (fun j l l1 l2 => (h5 j (by omega)).2 ⟨a, ma, by omega, by omega⟩); rw [h1] at C g
      have S := h7; rw [e1, sa] at S; simp only [sumAllocBits] at S
      have B : ∀ b, b ∈ p ++ q → b ∈ s.allocs := by intro b m; rw [e1]; rcases List.mem_append.1 m with m | m <;> simp [m]
      refine ⟨g.1, ?_, ?_, ?_, fun j l => ?_, ?_, ?_⟩
      · show NoDupAllocs (removeAlloc i s.allocs); rw [e2, nd]; exact N.2
      · show ∀ b, b ∈ removeAlloc i s.allocs → _; rw [e2]; exact fun b m => h3 b (B b m)
      · show PairwiseDisjointAllocs (removeAlloc i s.allocs); rw [e2, pd]; exact D.2
      · show getBitAt j (setRangeFrom 0 a.startBit (a.startBit + a.count) false s.bitmap) = true ↔ ∃ b, b ∈ removeAlloc i s.allocs ∧ _
        rw [g.2 j l, e2]; split
        · rename_i w; refine ⟨fun y => (by cases y), fun ⟨b, m, r1, r2⟩ => ?_⟩; have := D.1 b m; unfold AllocsDisjoint at this; omega
        · rename_i w; rw [h5 j l]; constructor
          · rintro ⟨b, m, r⟩; rw [e1] at m; rcases List.mem_append.1 m with m | m
            · exact ⟨b, List.mem_append.2 (Or.inl m), r⟩
            · rcases List.mem_cons.1 m with m | m
              · subst m; exact absurd r w
              · exact ⟨b, List.mem_append.2 (Or.inr m), r⟩
          · rintro ⟨b, m, r⟩; exact ⟨b, B b m, r⟩
      · show countFreeBits (setRangeFrom 0 a.startBit (a.startBit + a.count) false s.bitmap) = s.freeBits + a.count; omega
      · show s.freeBits + a.count + sumAllocBits (removeAlloc i s.allocs) = s.bitmapLen; rw [e2, sa]; omega
theorem g1 (s : CmaState) (i a c : Nat) (p : 0 < c) (l : a + c ≤ s.bitmapLen) (f : findAlloc i s.allocs = none) : ¬ (c == 0 || decide (s.bitmapLen < a + c) || (findAlloc i s.allocs).isSome) = true := by
  rw [f]; intro w; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isSome_none, Bool.false_eq_true, or_false] at w; omega
theorem q3 (s : CmaState) (i a c o : Nat) (b : CmaAlloc) (h : ValidCma s) (p : 0 < c) (l : a + c ≤ s.bitmapLen) (f : findAlloc i s.allocs = none) (z : a % 2 ^ o = 0) (m : b ∈ s.allocs) (x : b.startBit < a + c) (y : a < b.startBit + b.count) : stepCma s (.cmaAlloc i a c o) = { s with busyRejectCount := s.busyRejectCount + 1 } := by
  have k := h.2.2.1 b m
  have e : rangeAllFree s.bitmap a c = false := by
    refine Bool.eq_false_iff.2 fun w => ?_
    have F := (fr a (a + c) s.bitmap 0).1 w (max a b.startBit) (by rw [h.1]; omega) (by omega) (by omega)
    rw [(h.2.2.2.2.1 (max a b.startBit) (by omega)).2 ⟨b, m, by omega, by omega⟩] at F; cases F
  simp only [stepCma]; rw [if_neg (g1 s i a c p l f), if_neg (by simp [z]), e]; rfl
theorem q4 (s : CmaState) (i a c o : Nat) (h : ValidCma s) (p : 0 < c) (l : a + c ≤ s.bitmapLen) (f : findAlloc i s.allocs = none) (z : a % 2 ^ o = 0) (e : rangeAllFree s.bitmap a c = true) : (stepCma (stepCma s (.cmaAlloc i a c o)) (.cmaRelease i)).bitmap = s.bitmap ∧ (stepCma (stepCma s (.cmaAlloc i a c o)) (.cmaRelease i)).freeBits = s.freeBits ∧ (stepCma (stepCma s (.cmaAlloc i a c o)) (.cmaRelease i)).allocs = s.allocs := by
  have F := (fr a (a + c) s.bitmap 0).1 e; have C := c1 a (a + c) s.bitmap 0 F; rw [h.1, h.2.2.2.2.2.1] at C
  have E : stepCma s (.cmaAlloc i a c o) = { s with bitmap := setRange s.bitmap a c true, allocs := { allocId := i, startBit := a, count := c, alignOrder := o } :: s.allocs, freeBits := s.freeBits - c, allocCount := s.allocCount + 1 } := by
    simp only [stepCma]; rw [if_neg (g1 s i a c p l f), if_neg (by simp [z]), e]; rfl
  rw [E]; simp only [stepCma, findAlloc, removeAlloc, beq_self_eq_true, if_true]
  refine ⟨?_, by omega, trivial⟩
  have A := gs a (a + c) true s.bitmap 0; have B := gs a (a + c) false (setRange s.bitmap a c true) 0
  refine ex _ _ (B.1.trans A.1) (fun j k => ?_)
  have k2 : j < s.bitmap.length := Nat.lt_of_lt_of_eq k (B.1.trans A.1)
  refine (B.2 j (by rw [show (setRange s.bitmap a c true).length = _ from A.1]; exact k2)).trans ?_; split
  · rename_i w; exact (F j k2 w.1 w.2).symm
  · rename_i w; refine (A.2 j k2).trans ?_; rw [if_neg w]
--nohint gs
--nohint fr
--nohint ex
--nohint c1
--nohint c0
--nohint nd
--nohint pd
--nohint sa
--nohint rd
--nohint fn
--nohint ii
--nohint g1
--nohint q3
--nohint q4



theorem run_ok (ops : List CmaOp) : ∀ s, ValidCma s → ValidCma (runCma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops; exact run_ok ops _ (ii n)
  · grind [ValidCma, stepCma, getBitAt, rangeAllFreeFrom, rangeAllFree, setRangeFrom, setRange, findAlloc, removeAlloc, countFreeBits, sumAllocBits, mkEmptyBitmap, NoDupAllocs, AllocsDisjoint, PairwiseDisjointAllocs, findAlloc_mem, findAlloc_none, findAlloc_isNone, findAlloc_uniq, sumAllocBits_findAlloc_le, sumAllocBits_removeAlloc, removeAlloc_len, removeAlloc_mem, NoDupAllocs_removeAlloc, removeAlloc_ne, countFreeBits_append, sumAllocBits_append, NoDupAllocs_append, NoDupAllocs_cat_allocId, findAlloc_gs, findAlloc_gn, removeAlloc_gm, removeAlloc_gk, removeAlloc_findAlloc_gl, countFreeBits_app_add, sumAllocBits_app_add, removeAlloc_idn, removeAlloc_findAlloc_l, NoDupAllocs_ap_id, NoDupAllocs_removeAlloc_id, sumAllocBits_findAlloc_fle, sumAllocBits_removeAlloc_frm, findAlloc_pk, removeAlloc_NoDupAllocs_ri, NoDupAllocs_tail_sq, NoDupAllocs_dropLast_sq, PairwiseDisjointAllocs_tail_sq, PairwiseDisjointAllocs_dropLast_sq, NoDupAllocs_removeAlloc_sq, PairwiseDisjointAllocs_removeAlloc_sq]
  · grind [ValidCma, stepCma, getBitAt, rangeAllFreeFrom, rangeAllFree, setRangeFrom, setRange, findAlloc, removeAlloc, countFreeBits, sumAllocBits, mkEmptyBitmap, NoDupAllocs, AllocsDisjoint, PairwiseDisjointAllocs, findAlloc_mem, findAlloc_none, findAlloc_isNone, findAlloc_uniq, sumAllocBits_findAlloc_le, sumAllocBits_removeAlloc, removeAlloc_len, removeAlloc_mem, NoDupAllocs_removeAlloc, removeAlloc_ne, countFreeBits_append, sumAllocBits_append, NoDupAllocs_append, NoDupAllocs_cat_allocId, findAlloc_gs, findAlloc_gn, removeAlloc_gm, removeAlloc_gk, removeAlloc_findAlloc_gl, countFreeBits_app_add, sumAllocBits_app_add, removeAlloc_idn, removeAlloc_findAlloc_l, NoDupAllocs_ap_id, NoDupAllocs_removeAlloc_id, sumAllocBits_findAlloc_fle, sumAllocBits_removeAlloc_frm, findAlloc_pk, removeAlloc_NoDupAllocs_ri, NoDupAllocs_tail_sq, NoDupAllocs_dropLast_sq, PairwiseDisjointAllocs_tail_sq, PairwiseDisjointAllocs_dropLast_sq, NoDupAllocs_removeAlloc_sq, PairwiseDisjointAllocs_removeAlloc_sq]
  · grind [ValidCma, stepCma, getBitAt, rangeAllFreeFrom, rangeAllFree, setRangeFrom, setRange, findAlloc, removeAlloc, countFreeBits, sumAllocBits, mkEmptyBitmap, NoDupAllocs, AllocsDisjoint, PairwiseDisjointAllocs, findAlloc_mem, findAlloc_none, findAlloc_isNone, findAlloc_uniq, sumAllocBits_findAlloc_le, sumAllocBits_removeAlloc, removeAlloc_len, removeAlloc_mem, NoDupAllocs_removeAlloc, removeAlloc_ne, countFreeBits_append, sumAllocBits_append, NoDupAllocs_append, NoDupAllocs_cat_allocId, findAlloc_gs, findAlloc_gn, removeAlloc_gm, removeAlloc_gk, removeAlloc_findAlloc_gl, countFreeBits_app_add, sumAllocBits_app_add, removeAlloc_idn, removeAlloc_findAlloc_l, NoDupAllocs_ap_id, NoDupAllocs_removeAlloc_id, sumAllocBits_findAlloc_fle, sumAllocBits_removeAlloc_frm, findAlloc_pk, removeAlloc_NoDupAllocs_ri, NoDupAllocs_tail_sq, NoDupAllocs_dropLast_sq, PairwiseDisjointAllocs_tail_sq, PairwiseDisjointAllocs_dropLast_sq, NoDupAllocs_removeAlloc_sq, PairwiseDisjointAllocs_removeAlloc_sq]
  · rw [q3 _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)]
  · rw [q3 _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)]
  · rw [q3 _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)]
  · exact (q4 _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).1
  · exact (q4 _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).2.1
  · exact (q4 _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
