/-
  AutoPrize (autoprize.org), problem linux-mm-maple-tree-vma-disjoint-max-gap-safety
  Accepted 2026-12-31, proof id 60227, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVmaStart_mem (k : Nat) (l : List VmaInterval) (e : VmaInterval) (h : findVmaStart k l = some e) : e ∈ l ∧ e.vmStart = k := by
  induction l <;> first | grind [findVmaStart] | grind (splits := 20) [findVmaStart, Option.isSome]
theorem findVmaStart_none (k : Nat) (l : List VmaInterval) (h : findVmaStart k l = none) : ∀ e ∈ l, e.vmStart ≠ k := by
  induction l <;> first | grind [findVmaStart] | grind (splits := 20) [findVmaStart, Option.isSome]
theorem findVmaStart_isNone (k : Nat) (l : List VmaInterval) (h : (findVmaStart k l).isSome = false) : findVmaStart k l = none := by
  induction l <;> first | grind [findVmaStart, Option.isSome] | grind (splits := 20) [findVmaStart, Option.isSome, Option.isSome]
theorem sumVmaBytes_findVmaStart_le (k : Nat) (l : List VmaInterval) (e : VmaInterval) (h : findVmaStart k l = some e) : ((e.vmEnd - e.vmStart)) ≤ sumVmaBytes l := by
  induction l <;> first | grind [findVmaStart, sumVmaBytes] | grind (splits := 20) [findVmaStart, sumVmaBytes, Option.isSome]
theorem sumVmaBytes_eraseByStart (k : Nat) (l : List VmaInterval) (e : VmaInterval) (h : findVmaStart k l = some e) : sumVmaBytes (eraseByStart k l) + ((e.vmEnd - e.vmStart)) = sumVmaBytes l := by
  induction l <;> first | grind [findVmaStart, eraseByStart, sumVmaBytes] | grind (splits := 20) [findVmaStart, eraseByStart, sumVmaBytes, Option.isSome]
theorem eraseByStart_len (k : Nat) (l : List VmaInterval) (e : VmaInterval) (h : findVmaStart k l = some e) : (eraseByStart k l).length + 1 = l.length := by
  induction l <;> first | grind [findVmaStart, eraseByStart] | grind (splits := 20) [findVmaStart, eraseByStart, Option.isSome]
theorem eraseByStart_mem (k : Nat) (l : List VmaInterval) (x : VmaInterval) (h : x ∈ eraseByStart k l) : x ∈ l := by
  induction l <;> first | grind [eraseByStart] | grind (splits := 20) [eraseByStart, Option.isSome]
theorem sumVmaBytes_append (l m : List VmaInterval) : sumVmaBytes (l ++ m) = sumVmaBytes l + sumVmaBytes m := by
  induction l <;> first | grind [sumVmaBytes] | grind (splits := 20) [sumVmaBytes, Option.isSome]
theorem insertSorted_ins_len (nv : VmaInterval) (l : List VmaInterval) : (insertSorted nv l).length = l.length + 1 := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem insertSorted_ins (nv : VmaInterval) (l : List VmaInterval) (x : VmaInterval) : x ∈ insertSorted nv l ↔ x = nv ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem sumVmaBytes_insertSorted (nv : VmaInterval) (l : List VmaInterval) : sumVmaBytes (insertSorted nv l) = sumVmaBytes l + ((nv.vmEnd - nv.vmStart)) := by
  induction l <;> first | grind [insertSorted, sumVmaBytes] | grind (splits := 20) [insertSorted, sumVmaBytes, Option.isSome]
theorem sumVmaBytes_splitByStart_eq (start splitAddr : Nat) (l : List VmaInterval) : sumVmaBytes (splitByStart start splitAddr l) = sumVmaBytes l := by
  induction l <;> first | grind [splitByStart, sumVmaBytes] | grind (splits := 20) [splitByStart, sumVmaBytes, Option.isSome]
theorem sumVmaBytes_splitByStart_le (start splitAddr : Nat) (l : List VmaInterval) : sumVmaBytes (splitByStart start splitAddr l) ≤ sumVmaBytes l := by
  induction l <;> first | grind [splitByStart, sumVmaBytes] | grind (splits := 20) [splitByStart, sumVmaBytes, Option.isSome]
theorem overlapsAny_gx (start endAddr : Nat) (l : List VmaInterval) : overlapsAny start endAddr l = true ↔ ∃ x ∈ l, ((start < x.vmEnd && x.vmStart < endAddr)) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem findVmaStart_gs (start : Nat) (l : List VmaInterval) (x : VmaInterval) (h : findVmaStart start l = some x) : x ∈ l ∧ (x.vmStart == start) := by
  induction l <;> first | grind [findVmaStart] | grind (splits := 20) [findVmaStart, Option.isSome]
theorem findVmaStart_gn (start : Nat) (l : List VmaInterval) (h : findVmaStart start l = none) : ∀ x ∈ l, ¬(x.vmStart == start) := by
  induction l <;> first | grind [findVmaStart] | grind (splits := 20) [findVmaStart, Option.isSome]
theorem eraseByStart_gm (start : Nat) (l : List VmaInterval) (x : VmaInterval) (h : x ∈ eraseByStart start l) : x ∈ l := by
  induction l <;> first | grind [eraseByStart] | grind (splits := 20) [eraseByStart, Option.isSome]
theorem eraseByStart_gk (start : Nat) (l : List VmaInterval) (x : VmaInterval) (h : x ∈ l) (hc : ¬(x.vmStart == start)) : x ∈ eraseByStart start l := by
  induction l <;> first | grind [eraseByStart] | grind (splits := 20) [eraseByStart, Option.isSome]
theorem eraseByStart_findVmaStart_gl (start : Nat) (l : List VmaInterval) (h : (findVmaStart start l).isSome = true) : (eraseByStart start l).length + 1 = l.length := by
  induction l <;> first | grind [eraseByStart, findVmaStart, Option.isSome] | grind (splits := 20) [eraseByStart, findVmaStart, Option.isSome, Option.isSome]
theorem sumVmaBytes_app_add  (l m : List VmaInterval) : sumVmaBytes  (l ++ m) = sumVmaBytes  l + sumVmaBytes  m := by
  induction l <;> first | grind [sumVmaBytes] | grind (splits := 20) [sumVmaBytes, Option.isSome]
theorem overlapsAny_app_or (start endAddr : Nat) (l m : List VmaInterval) : overlapsAny start endAddr (l ++ m) = (overlapsAny start endAddr l || overlapsAny start endAddr m) := by
  induction l <;> first | grind [overlapsAny] | grind (splits := 20) [overlapsAny, Option.isSome]
theorem sumVmaBytes_findVmaStart_fle  (k0 : Nat) (l0 : List VmaInterval) (e0 : VmaInterval) (h : findVmaStart k0 l0 = some e0) : (e0.vmEnd - e0.vmStart) ≤ sumVmaBytes l0 := by
  induction l0 with
  | nil => simp [findVmaStart] at h
  | cons a0 t0 ih =>
    simp only [findVmaStart] at h; split at h
    · cases h; simp only [sumVmaBytes]; omega
    · have := ih h; simp only [sumVmaBytes]; omega
theorem sumVmaBytes_eraseByStart_frm  (k0 : Nat) (l0 : List VmaInterval) (e0 : VmaInterval) (h : findVmaStart k0 l0 = some e0) : sumVmaBytes (eraseByStart k0 l0) + (e0.vmEnd - e0.vmStart) = sumVmaBytes l0 := by
  induction l0 with
  | nil => simp [findVmaStart] at h
  | cons a0 t0 ih =>
    simp only [findVmaStart] at h; simp only [eraseByStart]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumVmaBytes]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumVmaBytes]; omega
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
theorem findVmaStart_pk_hh (start0 : Nat) (l : List VmaInterval) (e : VmaInterval) (h : findVmaStart start0 l = some e) : e ∈ l ∧ (e.vmStart == start0) := by
  induction l generalizing e with
  | nil => simp [findVmaStart] at h
  | cons a0 t ih => first | grind [findVmaStart] | (simp only [findVmaStart] at h; (repeat' split at h) <;> grind)
grind_pattern findVmaStart_pk_hh => findVmaStart start0 l, some e
theorem findVmaStart_pk (start0 : Nat) (l : List VmaInterval) (e : VmaInterval) (h : findVmaStart start0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findVmaStart] at h
  | cons a0 t ih => first | grind [findVmaStart] | (simp only [findVmaStart] at h; (repeat' split at h) <;> grind)
theorem sumVmaBytes_ml_hh  (l : List VmaInterval) (e : VmaInterval) (h : e ∈ l) : sumVmaBytes  [e] ≤ sumVmaBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumVmaBytes]; omega
                    · have := ih g; simp only [sumVmaBytes] at *; omega
grind_pattern sumVmaBytes_ml_hh => sumVmaBytes  l, e ∈ l
theorem eraseByStart_rz_hh (start0 : Nat) (l : List VmaInterval) (h : ∀ y ∈ l, y.vmStart ≠ start0) : eraseByStart start0 l = l := by
  induction l with
  | nil => simp [eraseByStart]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [eraseByStart, *]
theorem eraseByStart_rk_hh (start0 : Nat) (l : List VmaInterval) (hn : (l.map (·.vmStart)).Nodup) (x : VmaInterval) : x ∈ eraseByStart start0 l ↔ x ∈ l ∧ x.vmStart ≠ start0 := by
  induction l with
  | nil => simp [eraseByStart]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := eraseByStart_rz_hh start0 t; have hm : ∀ y ∈ t, y.vmStart ≠ a0.vmStart := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.vmStart = start0
    · have w := hz (by rw [← c]; exact hm); simp [eraseByStart, c, w]; grind
    · simp [eraseByStart, c, i]; grind
theorem sumVmaBytes_eraseByStart_rm_hh  (start0 : Nat) (l : List VmaInterval) (e : VmaInterval) (hn : (l.map (·.vmStart)).Nodup) (hm : e ∈ l) (hk : e.vmStart = start0) : sumVmaBytes  (eraseByStart start0 l) + sumVmaBytes  [e] = sumVmaBytes  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := eraseByStart_rz_hh start0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [eraseByStart, sumVmaBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vmStart = start0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [eraseByStart, sumVmaBytes, c] at *; omega
theorem List_length_eraseByStart_rm_hh  (start0 : Nat) (l : List VmaInterval) (e : VmaInterval) (hn : (l.map (·.vmStart)).Nodup) (hm : e ∈ l) (hk : e.vmStart = start0) : List.length  (eraseByStart start0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := eraseByStart_rz_hh start0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [eraseByStart, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vmStart = start0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [eraseByStart, List.length_cons, c] at *; omega
theorem sumVmaBytes_eraseByStart_lx_hh  (start0 : Nat) (l : List VmaInterval) : sumVmaBytes  (eraseByStart start0 l) ≤ sumVmaBytes  l := by
  induction l with
  | nil => simp [eraseByStart, sumVmaBytes]
  | cons a0 t ih => simp only [eraseByStart, sumVmaBytes]; (repeat' split) <;> simp_all [sumVmaBytes] <;> omega
grind_pattern sumVmaBytes_eraseByStart_lx_hh => sumVmaBytes  (eraseByStart start0 l)
theorem sumVmaBytes_splitByStart_lx_hh  (start0 splitAddr0 : Nat) (l : List VmaInterval) : sumVmaBytes  (splitByStart start0 splitAddr0 l) ≤ sumVmaBytes  l := by
  induction l with
  | nil => simp [splitByStart, sumVmaBytes]
  | cons a0 t ih => simp only [splitByStart, sumVmaBytes]; (repeat' split) <;> simp_all [sumVmaBytes] <;> omega
grind_pattern sumVmaBytes_splitByStart_lx_hh => sumVmaBytes  (splitByStart start0 splitAddr0 l)
theorem insertSorted_ip_hh (nv0 : VmaInterval) (l : List VmaInterval) : (insertSorted nv0 l).Perm (nv0 :: l) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a0 t ih => simp only [insertSorted]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSorted_im_hh (nv0 : VmaInterval) (l : List VmaInterval) (x : VmaInterval) : x ∈ insertSorted nv0 l ↔ x = nv0 ∨ x ∈ l := by
  rw [(insertSorted_ip_hh nv0 l).mem_iff, List.mem_cons]
grind_pattern insertSorted_im_hh => x ∈ insertSorted nv0 l
theorem insertSorted_il_hh (nv0 : VmaInterval) (l : List VmaInterval) : (insertSorted nv0 l).length = l.length + 1 := by
  rw [(insertSorted_ip_hh nv0 l).length_eq, List.length_cons]
grind_pattern insertSorted_il_hh => (insertSorted nv0 l).length
theorem sumVmaBytes_insertSorted_is_hh  (nv0 : VmaInterval) (l : List VmaInterval) : sumVmaBytes  (insertSorted nv0 l) = sumVmaBytes  l + sumVmaBytes  [nv0] := by
  induction l with
  | nil => simp [insertSorted, sumVmaBytes]
  | cons a0 t ih => simp only [insertSorted]; split <;> simp only [sumVmaBytes] at * <;> omega
grind_pattern sumVmaBytes_insertSorted_is_hh => sumVmaBytes  (insertSorted nv0 l)
--auto
theorem wd (a b hi : Nat) (l : List VmaInterval) (e : a ≤ b) (h : SortedDisjoint b hi l) : SortedDisjoint a hi l := by
  cases l with
  | nil => exact Nat.le_trans e h
  | cons v r => exact ⟨Nat.le_trans e h.1, h.2⟩
theorem hh (hi : Nat) (l : List VmaInterval) : ∀ lo, SortedDisjoint lo hi l → lo + sumVmaBytes l ≤ hi ∧ gapsFrom lo hi l ≤ hi := by
  induction l with
  | nil => intro lo h; have h : lo ≤ hi := h; simp only [sumVmaBytes, gapsFrom]; omega
  | cons v r ih => intro lo h; have q := ih _ h.2.2.2; have a := h.1; have b := h.2.1; simp only [sumVmaBytes, gapsFrom]; omega
theorem is (n : VmaInterval) (hi : Nat) (a : n.vmStart < n.vmEnd) (b : n.vmEnd ≤ hi) (l : List VmaInterval) : ∀ lo, lo ≤ n.vmStart → SortedDisjoint lo hi l → overlapsAny n.vmStart n.vmEnd l = false → SortedDisjoint lo hi (insertSorted n l) ∧ sumVmaBytes (insertSorted n l) = sumVmaBytes l + (n.vmEnd - n.vmStart) := by
  induction l with
  | nil => intro lo c h _; exact ⟨⟨c, a, b, b⟩, by simp only [insertSorted, sumVmaBytes]; omega⟩
  | cons v r ih =>
    intro lo c h o; simp only [overlapsAny, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at o
    have h2 := h.2.1; simp only [insertSorted]; split
    · rename_i z; exact ⟨⟨c, a, b, z, h.2⟩, by simp only [sumVmaBytes]; omega⟩
    · rename_i z; have q := ih v.vmEnd (by rcases o.1 with o | o <;> omega) h.2.2.2 o.2
      exact ⟨⟨h.1, h.2.1, h.2.2.1, q.1⟩, by simp only [sumVmaBytes]; omega⟩
theorem er (i hi : Nat) (v : VmaInterval) (l : List VmaInterval) : ∀ lo, SortedDisjoint lo hi l → findVmaStart i l = some v → SortedDisjoint lo hi (eraseByStart i l) ∧ sumVmaBytes (eraseByStart i l) + (v.vmEnd - v.vmStart) = sumVmaBytes l := by
  induction l with
  | nil => intro lo h e; cases e
  | cons w r ih =>
    intro lo h e; simp only [findVmaStart, eraseByStart] at e ⊢; have h1 := h.1; have h2 := h.2.1; split at e
    · rename_i z; cases e; rw [if_pos z]; exact ⟨wd _ _ _ _ (by omega) h.2.2.2, by simp only [sumVmaBytes]; omega⟩
    · rename_i z; rw [if_neg z]; have q := ih _ h.2.2.2 e; exact ⟨⟨h.1, h.2.1, h.2.2.1, q.1⟩, by simp only [sumVmaBytes]; omega⟩
theorem sp (i p hi : Nat) (l : List VmaInterval) : ∀ lo, SortedDisjoint lo hi l → SortedDisjoint lo hi (splitByStart i p l) ∧ sumVmaBytes (splitByStart i p l) = sumVmaBytes l ∧ gapsFrom lo hi (splitByStart i p l) = gapsFrom lo hi l := by
  induction l with
  | nil => intro lo h; exact ⟨h, rfl, rfl⟩
  | cons w r ih =>
    intro lo h; simp only [splitByStart]; split
    · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; have h3 := h.2.2.1
      refine ⟨⟨h.1, z.1.2, by show p ≤ hi; omega, Nat.le_refl _, z.2, h.2.2⟩, ?_, ?_⟩
      · simp only [sumVmaBytes]; omega
      · simp only [gapsFrom, Nat.sub_self, Nat.zero_max, Nat.max_eq_right (Nat.zero_le _)]
    · have q := ih _ h.2.2.2; exact ⟨⟨h.1, h.2.1, h.2.2.1, q.1⟩, by simp only [sumVmaBytes, q.2.1], by simp only [gapsFrom, q.2.2]⟩
theorem mr (i hi : Nat) (l : List VmaInterval) : ∀ lo l', SortedDisjoint lo hi l → mergeAtStart i l = some l' → SortedDisjoint lo hi l' ∧ sumVmaBytes l' = sumVmaBytes l ∧ gapsFrom lo hi l' = gapsFrom lo hi l := by
  induction l with
  | nil => intro lo l' h e; cases e
  | cons w r ih =>
    intro lo l' h e; cases r with
    | nil => cases e
    | cons u r =>
      simp only [mergeAtStart] at e; split at e
      · split at e
        · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq] at z; cases e
          have a := h.2.1; have b := h.2.2.2.2.1
          refine ⟨⟨h.1, by show w.vmStart < u.vmEnd; omega, h.2.2.2.2.2⟩, ?_, ?_⟩
          · simp only [sumVmaBytes]; omega
          · simp only [gapsFrom, z.1, Nat.sub_self, Nat.zero_max, Nat.max_eq_right (Nat.zero_le _)]
        · cases e
      · cases q : mergeAtStart i (u :: r) with
        | none => rw [q] at e; cases e
        | some k => rw [q] at e; cases e; have q := ih _ _ h.2.2.2 q; exact ⟨⟨h.1, h.2.1, h.2.2.1, q.1⟩, by simp only [sumVmaBytes] at q ⊢; rw [q.2.1], by simp only [gapsFrom] at q ⊢; rw [q.2.2]⟩
theorem mk (s : MapleVmaState) (a : 1 ≤ s.addrLimit) (b : SortedDisjoint 0 s.addrLimit s.vmas) (c : s.mappedBytes = sumVmaBytes s.vmas) (d : s.maxGap = computeMaxGap s.addrLimit s.vmas) : ValidMaple s := by
  have q := hh _ _ _ b; exact ⟨a, b, c, by omega, d, by rw [d]; exact q.2⟩
theorem step_ok (s : MapleVmaState) (op : MapleOp) (h : ValidMaple s) : ValidMaple (stepMaple s op) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases op with
  | storeVma a b f =>
    simp only [stepMaple]; split
    · exact h0
    · rename_i z; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at z; split
      · exact h0
      · rename_i y; have q := is { vmStart := a, vmEnd := b, vmFlags := f } s.addrLimit (by show a < b; omega) (by show b ≤ s.addrLimit; omega) s.vmas 0 (Nat.zero_le _) h2 (Bool.eq_false_iff.2 y)
        exact mk _ h1 q.1 ((congrArg (· + (b - a)) h3).trans q.2.symm) rfl
  | eraseVma a =>
    simp only [stepMaple]; split
    · exact h0
    · rename_i v e; have q := er a _ v _ _ h2 e; exact mk _ h1 q.1 (by show s.mappedBytes - (v.vmEnd - v.vmStart) = sumVmaBytes (eraseByStart a s.vmas); omega) rfl
  | splitVma a p =>
    simp only [stepMaple]; split
    · exact h0
    · split
      · exact h0
      · have q := sp a p _ _ _ h2; exact mk _ h1 q.1 (h3.trans q.2.1.symm) rfl
  | mergeAdjacent a =>
    simp only [stepMaple]; split
    · exact h0
    · rename_i v e; have q := mr a _ _ _ _ h2 e; exact mk _ h1 q.1 (h3.trans q.2.1.symm) rfl
theorem c4 (s : MapleVmaState) (a p : Nat) (h : ValidMaple s) : (stepMaple s (.splitVma a p)).maxGap = s.maxGap := by
  simp only [stepMaple]; split
  · rfl
  · split
    · rfl
    · exact (sp a p _ _ _ h.2.1).2.2.trans h.2.2.2.2.1.symm
theorem c6 (s : MapleVmaState) (a : Nat) (h : ValidMaple s) : (stepMaple s (.mergeAdjacent a)).maxGap = s.maxGap := by
  simp only [stepMaple]; split
  · rfl
  · rename_i v e; exact (mr a _ _ _ _ h.2.1 e).2.2.trans h.2.2.2.2.1.symm
--nohint wd
--nohint hh
--nohint is
--nohint er
--nohint sp
--nohint mr
--nohint mk
--nohint c4
--nohint c6



theorem run_ok (ops : List MapleOp) : ∀ s, ValidMaple s → ValidMaple (runMaple s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMaple, initMaple, gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]; done) | grind [ValidMaple, initMaple, gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk] | (simp [ValidMaple, initMaple, gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]; omega))
  · grind [ValidMaple, stepMaple, gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]
  · grind [ValidMaple, stepMaple, gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]
  · grind [ValidMaple, stepMaple, gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]
  · exact c4 _ _ _ (by assumption)
  · grind [ValidMaple, stepMaple, gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]
  · exact c6 _ _ (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | rfl | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | rfl | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | rfl | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | rfl | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMaple]) <;> (repeat' split) <;> first | rfl | grind [gapsFrom, computeMaxGap, sumVmaBytes, overlapsAny, insertSorted, findVmaStart, eraseByStart, splitByStart, mergeAtStart, SortedDisjoint, findVmaStart_mem, findVmaStart_none, findVmaStart_isNone, sumVmaBytes_findVmaStart_le, sumVmaBytes_eraseByStart, eraseByStart_len, eraseByStart_mem, sumVmaBytes_append, insertSorted_ins_len, insertSorted_ins, sumVmaBytes_insertSorted, sumVmaBytes_splitByStart_eq, sumVmaBytes_splitByStart_le, overlapsAny_gx, findVmaStart_gs, findVmaStart_gn, eraseByStart_gm, eraseByStart_gk, eraseByStart_findVmaStart_gl, sumVmaBytes_app_add, overlapsAny_app_or, sumVmaBytes_findVmaStart_fle, sumVmaBytes_eraseByStart_frm, findVmaStart_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
