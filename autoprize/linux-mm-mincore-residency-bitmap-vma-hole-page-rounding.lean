/-
  AutoPrize (autoprize.org), problem linux-mm-mincore-residency-bitmap-vma-hole-page-rounding
  Accepted 2026-12-31, proof id 60164, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPte_mem (k : Nat) (l : List McPte) (e : McPte) (h : findPte k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem findPte_none (k : Nat) (l : List McPte) (h : findPte k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem findPte_isNone (k : Nat) (l : List McPte) (h : (findPte k l).isSome = false) : findPte k l = none := by
  induction l <;> first | grind [findPte, Option.isSome] | grind (splits := 20) [findPte, Option.isSome, Option.isSome]
theorem findPte_uniq (l : List McPte) (e : McPte) (hn : NoDupPtes l) (h : e ∈ l) : findPte e.pfn l = some e := by
  induction l <;> first | grind [findPte, NoDupPtes] | grind (splits := 20) [findPte, NoDupPtes, Option.isSome]
theorem NoDupPtes_append (l : List McPte) (a : McPte) (h : NoDupPtes l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPtes (l ++ [a]) := by
  induction l <;> first | grind [NoDupPtes] | grind (splits := 20) [NoDupPtes, Option.isSome]
theorem insertVmaSorted_ins_len (nv : McVma) (l : List McVma) : (insertVmaSorted nv l).length = l.length + 1 := by
  induction l <;> first | grind [insertVmaSorted] | grind (splits := 20) [insertVmaSorted, Option.isSome]
theorem insertVmaSorted_ins (nv : McVma) (l : List McVma) (x : McVma) : x ∈ insertVmaSorted nv l ↔ x = nv ∨ x ∈ l := by
  induction l <;> first | grind [insertVmaSorted] | grind (splits := 20) [insertVmaSorted, Option.isSome]
theorem removeVmaExact_len_le (lo hi : Nat) (l : List McVma) : (removeVmaExact lo hi l).length ≤ l.length := by
  induction l <;> first | grind [removeVmaExact] | grind (splits := 20) [removeVmaExact, Option.isSome]
theorem removeVmaExact_sub (lo hi : Nat) (l : List McVma) (x : McVma) (h : x ∈ removeVmaExact lo hi l) : x ∈ l := by
  induction l <;> first | grind [removeVmaExact] | grind (splits := 20) [removeVmaExact, Option.isSome]
theorem zapPteRange_len_le (lo hi : Nat) (l : List McPte) : (zapPteRange lo hi l).length ≤ l.length := by
  induction l <;> first | grind [zapPteRange] | grind (splits := 20) [zapPteRange, Option.isSome]
theorem zapPteRange_sub (lo hi : Nat) (l : List McPte) (x : McPte) (h : x ∈ zapPteRange lo hi l) : x ∈ l := by
  induction l <;> first | grind [zapPteRange] | grind (splits := 20) [zapPteRange, Option.isSome]
theorem zapPteRange_key (lo hi : Nat) (l : List McPte) (x : McPte) (h : x ∈ zapPteRange lo hi l) : ∃ y ∈ l, y.pfn = x.pfn := by
  induction l <;> first | grind [zapPteRange] | grind (splits := 20) [zapPteRange, Option.isSome]
theorem NoDupPtes_zapPteRange_p (lo hi : Nat) (l : List McPte) (h : NoDupPtes l) : NoDupPtes (zapPteRange lo hi l) := by
  induction l <;> first | grind [zapPteRange, NoDupPtes, zapPteRange_sub, zapPteRange_key] | grind (splits := 20) [zapPteRange, NoDupPtes, zapPteRange_sub, zapPteRange_key, Option.isSome]
theorem NoDupPtes_cat_pfn (l m : List McPte) : NoDupPtes (l ++ m) ↔ NoDupPtes l ∧ NoDupPtes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pfn ≠ y.pfn := by
  induction l <;> first | grind [NoDupPtes] | grind (splits := 20) [NoDupPtes, Option.isSome]
theorem findVma_gs (pfn : Nat) (l : List McVma) (x : McVma) (h : findVma pfn l = some x) : x ∈ l ∧ (x.startPfn ≤ pfn && pfn < x.endPfn) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_gn (pfn : Nat) (l : List McVma) (h : findVma pfn l = none) : ∀ x ∈ l, ¬(x.startPfn ≤ pfn && pfn < x.endPfn) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem rangeDisjoint_ga (lo hi : Nat) (l : List McVma) : rangeDisjoint lo hi l = true ↔ ∀ x ∈ l, ((x.endPfn ≤ lo || hi ≤ x.startPfn)) := by
  induction l <;> first | grind [rangeDisjoint] | grind (splits := 20) [rangeDisjoint, Option.isSome]
theorem removeVmaExact_gm (lo hi : Nat) (l : List McVma) (x : McVma) (h : x ∈ removeVmaExact lo hi l) : x ∈ l := by
  induction l <;> first | grind [removeVmaExact] | grind (splits := 20) [removeVmaExact, Option.isSome]
theorem removeVmaExact_gk (lo hi : Nat) (l : List McVma) (x : McVma) (h : x ∈ l) (hc : ¬(x.startPfn == lo && x.endPfn == hi)) : x ∈ removeVmaExact lo hi l := by
  induction l <;> first | grind [removeVmaExact] | grind (splits := 20) [removeVmaExact, Option.isSome]
theorem findPte_gs (pfn : Nat) (l : List McPte) (x : McPte) (h : findPte pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem findPte_gn (pfn : Nat) (l : List McPte) (h : findPte pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem zapPteRange_gm (lo hi : Nat) (l : List McPte) (x : McPte) (h : x ∈ zapPteRange lo hi l) : x ∈ l := by
  induction l <;> first | grind [zapPteRange] | grind (splits := 20) [zapPteRange, Option.isSome]
theorem zapPteRange_gi (lo hi : Nat) (l : List McPte) (x : McPte) : x ∈ zapPteRange lo hi l ↔ x ∈ l ∧ ¬(lo ≤ x.pfn && x.pfn < hi) := by
  induction l <;> first | grind [zapPteRange] | grind (splits := 20) [zapPteRange, Option.isSome]
theorem rangeDisjoint_app_and (lo hi : Nat) (l m : List McVma) : rangeDisjoint lo hi (l ++ m) = (rangeDisjoint lo hi l && rangeDisjoint lo hi m) := by
  induction l <;> first | grind [rangeDisjoint] | grind (splits := 20) [rangeDisjoint, Option.isSome]
theorem NoDupPtes_n_hh (l : List McPte) : (NoDupPtes l) ↔ (l.map (·.pfn)).Nodup := by
  induction l with
  | nil => simp [NoDupPtes]
  | cons a0 t ih => simp only [NoDupPtes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPtes_ap_id (a : McPte) (l : List McPte) (h : NoDupPtes l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPtes (l ++ [a]) := by
  rw [NoDupPtes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem zapPteRange_pfn_s_hh (lo hi : Nat) (l : List McPte) : ((zapPteRange lo hi l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [zapPteRange]
  | cons a0 t ih =>
    simp only [zapPteRange, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPtes_zapPteRange_id (lo hi : Nat) (l : List McPte) (h : NoDupPtes l) : NoDupPtes (zapPteRange lo hi l) := by
  rw [NoDupPtes_n_hh] at h ⊢; exact h.sublist (zapPteRange_pfn_s_hh lo hi l)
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
theorem NoDupPtes_McPte_pfn_uq_hh (l : List McPte) (hn : NoDupPtes l) (x y : McPte) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [NoDupPtes_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findVma_pk_hh (pfn0 : Nat) (l : List McVma) (e : McVma) (h : findVma pfn0 l = some e) : e ∈ l ∧ (e.startPfn ≤ pfn0 && pfn0 < e.endPfn) := by
  induction l generalizing e with
  | nil => simp [findVma] at h
  | cons a0 t ih => first | grind [findVma] | (simp only [findVma] at h; (repeat' split at h) <;> grind)
grind_pattern findVma_pk_hh => findVma pfn0 l, some e
theorem findVma_pk (pfn0 : Nat) (l : List McVma) (e : McVma) (h : findVma pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findVma] at h
  | cons a0 t ih => first | grind [findVma] | (simp only [findVma] at h; (repeat' split at h) <;> grind)
theorem findPte_pk_hh (pfn0 : Nat) (l : List McPte) (e : McPte) (h : findPte pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findPte] at h
  | cons a0 t ih => first | grind [findPte] | (simp only [findPte] at h; (repeat' split at h) <;> grind)
grind_pattern findPte_pk_hh => findPte pfn0 l, some e
theorem findPte_pk (pfn0 : Nat) (l : List McPte) (e : McPte) (h : findPte pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPte] at h
  | cons a0 t ih => first | grind [findPte] | (simp only [findPte] at h; (repeat' split at h) <;> grind)
theorem insertVmaSorted_ip_hh (nv0 : McVma) (l : List McVma) : (insertVmaSorted nv0 l).Perm (nv0 :: l) := by
  induction l with
  | nil => simp [insertVmaSorted]
  | cons a0 t ih => simp only [insertVmaSorted]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertVmaSorted_im_hh (nv0 : McVma) (l : List McVma) (x : McVma) : x ∈ insertVmaSorted nv0 l ↔ x = nv0 ∨ x ∈ l := by
  rw [(insertVmaSorted_ip_hh nv0 l).mem_iff, List.mem_cons]
grind_pattern insertVmaSorted_im_hh => x ∈ insertVmaSorted nv0 l
theorem insertVmaSorted_il_hh (nv0 : McVma) (l : List McVma) : (insertVmaSorted nv0 l).length = l.length + 1 := by
  rw [(insertVmaSorted_ip_hh nv0 l).length_eq, List.length_cons]
grind_pattern insertVmaSorted_il_hh => (insertVmaSorted nv0 l).length
theorem NoDupPtes_pw_hh (l : List McPte) : NoDupPtes l ↔ l.Pairwise (fun uu vv => uu.pfn ≠ vv.pfn) := by
  induction l with
  | nil => simp [NoDupPtes]
  | cons a t ih => first | (simp only [NoDupPtes, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupPtes]
    | cons c u =>
      simp only [NoDupPtes] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupPtes_sl_hh (l m : List McPte) (h : m.Sublist l) (h2 : NoDupPtes l) : NoDupPtes m := by
  rw [NoDupPtes_pw_hh] at *; exact h2.sublist h
theorem NoDupPtes_tail_sq (l : List McPte) (h : NoDupPtes l) : NoDupPtes l.tail := NoDupPtes_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPtes_dropLast_sq (l : List McPte) (h : NoDupPtes l) : NoDupPtes l.dropLast := NoDupPtes_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeVmaExact_sb_hh (lo0 hi0 : Nat) (l : List McVma) : (removeVmaExact lo0 hi0 l).Sublist l := by
  induction l with
  | nil => simp [removeVmaExact]
  | cons a0 t ih => simp only [removeVmaExact]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem zapPteRange_sb_hh (lo0 hi0 : Nat) (l : List McPte) : (zapPteRange lo0 hi0 l).Sublist l := by
  induction l with
  | nil => simp [zapPteRange]
  | cons a0 t ih => simp only [zapPteRange]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupPtes_zapPteRange_sq (lo0 hi0 : Nat) (l : List McPte) (h : NoDupPtes l) : NoDupPtes (zapPteRange lo0 hi0 l) := NoDupPtes_sl_hh _ _ (zapPteRange_sb_hh lo0 hi0 l) h
--auto
def SP (l : List McVma) : Prop := (∀ v ∈ l, v.startPfn < v.endPfn) ∧ l.Pairwise (fun a b => a.endPfn ≤ b.startPfn)
theorem sp (l : List McVma) : SortedDisjointVmas l ↔ SP l := by
  induction l with
  | nil => simp [SortedDisjointVmas, SP]
  | cons a t ih =>
    cases t with
    | nil => simp [SortedDisjointVmas, SP]
    | cons b r =>
      simp only [SortedDisjointVmas]; rw [ih]; unfold SP; rw [List.pairwise_cons (l := b :: r), List.forall_mem_cons (l := b :: r)]; constructor
      · intro ⟨h1, h2, h3, h4⟩; refine ⟨⟨h1, h3⟩, ?_, h4⟩; intro x hx; rcases List.mem_cons.1 hx with g | g
        · rw [g]; exact h2
        · have := (List.pairwise_cons.1 h4).1 x g; have := h3 b (by simp); omega
      · intro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨h1, h2 b (by simp), h3, h4⟩
theorem im (n : McVma) (l : List McVma) : ∀ x ∈ insertVmaSorted n l, x = n ∨ x ∈ l := by
  induction l with
  | nil => intro x h; exact Or.inl (List.mem_singleton.1 h)
  | cons a t ih =>
    intro x h; simp only [insertVmaSorted] at h; split at h
    · exact List.mem_cons.1 h
    · rcases List.mem_cons.1 h with g | g
      · exact Or.inr (by simp [g])
      · exact (ih x g).imp id (List.mem_cons_of_mem _)
theorem ip (n : McVma) (hn : n.startPfn < n.endPfn) (l : List McVma) (h : SP l) (d : rangeDisjoint n.startPfn n.endPfn l = true) : SP (insertVmaSorted n l) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases im n l x hx with g | g
    · rw [g]; exact hn
    · exact h.1 x g
  induction l with
  | nil => simp [insertVmaSorted]
  | cons a t ih =>
    have h' := List.pairwise_cons.1 h.2; have ha := h.1 a (by simp)
    simp only [rangeDisjoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at d; simp only [insertVmaSorted]; split
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, h.2⟩; rcases List.mem_cons.1 hx with g | g
      · rw [g]; omega
      · have := h'.1 x g; omega
    · refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih ⟨fun v hv => h.1 v (List.mem_cons_of_mem _ hv), h'.2⟩ d.2⟩; rcases im n t x hx with g | g
      · rw [g]; omega
      · exact h'.1 x g
theorem rx (a b : Nat) (l : List McVma) : (removeVmaExact a b l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons x t ih => simp only [removeVmaExact]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons _
theorem ue (n : McPte) (l : List McPte) : ∀ x ∈ upsertPte n l, x = n ∨ x ∈ l := by
  induction l with
  | nil => intro x h; exact Or.inl (List.mem_singleton.1 h)
  | cons a t ih =>
    intro x h; simp only [upsertPte] at h; split at h
    · exact (List.mem_cons.1 h).imp id (List.mem_cons_of_mem _)
    · rcases List.mem_cons.1 h with g | g
      · exact Or.inr (by simp [g])
      · exact (ih x g).imp id (List.mem_cons_of_mem _)
theorem ud (n : McPte) (l : List McPte) (h : NoDupPtes l) : NoDupPtes (upsertPte n l) := by
  induction l with
  | nil => exact ⟨fun q h => (by cases h), trivial⟩
  | cons a t ih =>
    simp only [upsertPte]; split
    · rename_i c; have c : a.pfn = n.pfn := by simpa using c
      exact ⟨fun q hq => c ▸ h.1 q hq, h.2⟩
    · rename_i c; refine ⟨fun q hq => ?_, ih h.2⟩; rcases ue n t q hq with g | g
      · rw [g]; simpa using c
      · exact h.1 q g
theorem vl (s : MincoreState) (n : Nat) : ∀ c, (mincoreVecAux s c n).length = n := by
  induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; simp only [mincoreVecAux, List.length_cons, ih]
theorem vg (s : MincoreState) (n : Nat) : ∀ c i, i < n → (mincoreVecAux s c n).getD i 0 = mincoreByte s (c + i) := by
  induction n with
  | zero => intro c i h; omega
  | succ n ih =>
    intro c i h; cases i with
    | zero => rfl
    | succ i => simp only [mincoreVecAux, List.getD_cons_succ]; rw [ih _ _ (by omega)]; congr 1; omega
theorem vh (s : MincoreState) (c n i : Nat) (h : i < n) : (mincoreVec s c n).getD i 0 = mincoreByte s (c + i) := vg s n c i h
theorem up (s : MincoreState) (h : ValidMincore s) (n : McPte) (hn : (findVma n.pfn s.vmas).isSome = true) : ∀ p, p ∈ upsertPte n s.ptes → p.present = true → (findVma p.pfn s.vmas).isSome = true := by
  intro p hp q; rcases ue _ _ p hp with g | g
  · rw [g]; exact hn
  · exact h.2.2 p g q
--nohint SP
--nohint sp
--nohint im
--nohint ip
--nohint rx
--nohint ue
--nohint ud
--nohint vl
--nohint vg
--nohint vh
--nohint up

set_option maxHeartbeats 0 in
theorem step_ok (s : MincoreState) (op : MincoreOp) (h : ValidMincore s) : ValidMincore (stepMincore s op) := by
  have hv0 := h
  simp only [ValidMincore] at h
  cases op <;> (try simp only [stepMincore]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMincore]); (repeat' apply And.intro)))
  · rename_i c; simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at c; exact (sp _).2 (ip _ (by dsimp only; omega) _ ((sp _).1 h.1) c.2)
  · grind [rangeDisjoint, NoDupPtes, NoDupPtes_append, NoDupPtes_cat_pfn, rangeDisjoint_ga, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq]
  · (simp_all [Option.isSome] <;> grind [findVma, rangeDisjoint, insertVmaSorted, insertVmaSorted_ins_len, insertVmaSorted_ins, findVma_gs, findVma_gn, rangeDisjoint_ga, rangeDisjoint_app_and, findVma_pk])
  · have q := (sp _).1 h.1; exact (sp _).2 ⟨fun v hv => q.1 v ((rx _ _ _).subset hv), q.2.sublist (rx _ _ _)⟩
  · grind [zapPteRange, NoDupPtes, NoDupPtes_append, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, zapPteRange_gm, zapPteRange_gi, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]
  · (simp_all [Option.isSome] <;> grind [findVma, removeVmaExact, zapPteRange, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, findVma_gs, findVma_gn, removeVmaExact_gm, removeVmaExact_gk, zapPteRange_gm, zapPteRange_gi, NoDupPtes_zapPteRange_id, findVma_pk, NoDupPtes_zapPteRange_sq])
  · grind [findVma, SortedDisjointVmas, findVma_gs, findVma_gn, findVma_pk]
  · exact ud _ _ h.2.1
  · rename_i e; exact up s h _ (by dsimp only; rw [e]; rfl)
  · grind [findVma, SortedDisjointVmas, findVma_gs, findVma_gn, findVma_pk]
  · exact ud _ _ h.2.1
  · rename_i e; exact up s h _ (by dsimp only; rw [e]; rfl)
  · grind [findVma, SortedDisjointVmas, findVma_gs, findVma_gn, findVma_pk]
  · exact ud _ _ h.2.1
  · rename_i e _; exact up s h _ (by dsimp only; rw [e]; rfl)
  · grind [SortedDisjointVmas]
  · grind [zapPteRange, NoDupPtes, NoDupPtes_append, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, zapPteRange_gm, zapPteRange_gi, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]
  · grind [findVma, zapPteRange, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, findVma_gs, findVma_gn, zapPteRange_gm, zapPteRange_gi, findVma_pk]
theorem run_ok (ops : List MincoreOp) : ∀ s, ValidMincore s → ValidMincore (runMincore s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMincore (initMincore ) := by
  first | (simp [ValidMincore, initMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]; done) | grind [ValidMincore, initMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq] | (simp [ValidMincore, initMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]; omega)
theorem reach_ok  (ops : List MincoreOp) : ValidMincore (runMincore (initMincore ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMincore (initMincore ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMincore, initMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]; done) | grind [ValidMincore, initMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq] | (simp [ValidMincore, initMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]; omega))
  · decide +kernel
  · grind [ValidMincore, stepMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]
  · grind [ValidMincore, stepMincore, pageSize, pageRoundUp, findVma, rangeDisjoint, insertVmaSorted, removeVmaExact, findPte, upsertPte, zapPteRange, pageResident, mincoreByte, mincoreVecAux, mincoreVec, SortedDisjointVmas, NoDupPtes, findPte_mem, findPte_none, findPte_isNone, findPte_uniq, NoDupPtes_append, insertVmaSorted_ins_len, insertVmaSorted_ins, removeVmaExact_len_le, removeVmaExact_sub, zapPteRange_len_le, zapPteRange_sub, zapPteRange_key, NoDupPtes_zapPteRange_p, NoDupPtes_cat_pfn, findVma_gs, findVma_gn, rangeDisjoint_ga, removeVmaExact_gm, removeVmaExact_gk, findPte_gs, findPte_gn, zapPteRange_gm, zapPteRange_gi, rangeDisjoint_app_and, NoDupPtes_ap_id, NoDupPtes_zapPteRange_id, findVma_pk, findPte_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_zapPteRange_sq]
  · exact vl _ _ _
  · rw [vh _ _ _ _ (by assumption)]; unfold mincoreByte; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [vh _ _ _ _ (by assumption)]; unfold mincoreByte; split <;> simp_all
  · rename_i e; rw [vh _ _ _ _ (by assumption)]; simp [mincoreByte, pageResident, e]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
