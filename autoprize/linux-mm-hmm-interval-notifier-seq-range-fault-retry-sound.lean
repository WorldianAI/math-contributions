/-
  AutoPrize (autoprize.org), problem linux-mm-hmm-interval-notifier-seq-range-fault-retry-sound
  Accepted 2026-12-31, proof id 60040, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCpuPte_mem (k : Nat) (l : List CpuPte) (e : CpuPte) (h : findCpuPte k l = some e) : e ∈ l ∧ e.vaddr = k := by
  induction l <;> first | grind [findCpuPte] | grind (splits := 20) [findCpuPte, Option.isSome]
theorem findCpuPte_none (k : Nat) (l : List CpuPte) (h : findCpuPte k l = none) : ∀ e ∈ l, e.vaddr ≠ k := by
  induction l <;> first | grind [findCpuPte] | grind (splits := 20) [findCpuPte, Option.isSome]
theorem findCpuPte_isNone (k : Nat) (l : List CpuPte) (h : (findCpuPte k l).isSome = false) : findCpuPte k l = none := by
  induction l <;> first | grind [findCpuPte, Option.isSome] | grind (splits := 20) [findCpuPte, Option.isSome, Option.isSome]
theorem findCpuPte_uniq (l : List CpuPte) (e : CpuPte) (hn : NoDupCpuPtes l) (h : e ∈ l) : findCpuPte e.vaddr l = some e := by
  induction l <;> first | grind [findCpuPte, NoDupCpuPtes] | grind (splits := 20) [findCpuPte, NoDupCpuPtes, Option.isSome]
theorem removeCpuPte_len (k : Nat) (l : List CpuPte) (e : CpuPte) (h : findCpuPte k l = some e) : (removeCpuPte k l).length + 1 = l.length := by
  induction l <;> first | grind [findCpuPte, removeCpuPte] | grind (splits := 20) [findCpuPte, removeCpuPte, Option.isSome]
theorem removeCpuPte_mem (k : Nat) (l : List CpuPte) (x : CpuPte) (h : x ∈ removeCpuPte k l) : x ∈ l := by
  induction l <;> first | grind [removeCpuPte] | grind (splits := 20) [removeCpuPte, Option.isSome]
theorem NoDupCpuPtes_removeCpuPte (k : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (removeCpuPte k l) := by
  induction l <;> first | grind [removeCpuPte, NoDupCpuPtes, removeCpuPte_mem] | grind (splits := 20) [removeCpuPte, NoDupCpuPtes, removeCpuPte_mem, Option.isSome]
theorem removeCpuPte_ne (k : Nat) (l : List CpuPte) (x : CpuPte) (hn : NoDupCpuPtes l) (h : x ∈ removeCpuPte k l) : x.vaddr ≠ k := by
  induction l <;> first | grind [removeCpuPte, NoDupCpuPtes, removeCpuPte_mem] | grind (splits := 20) [removeCpuPte, NoDupCpuPtes, removeCpuPte_mem, Option.isSome]
theorem NoDupCpuPtes_append (l : List CpuPte) (a : CpuPte) (h : NoDupCpuPtes l) (h2 : ∀ x ∈ l, x.vaddr ≠ a.vaddr) : NoDupCpuPtes (l ++ [a]) := by
  induction l <;> first | grind [NoDupCpuPtes] | grind (splits := 20) [NoDupCpuPtes, Option.isSome]
theorem downgradeCpuPte_len_le (va : Nat) (l : List CpuPte) : (downgradeCpuPte va l).length ≤ l.length := by
  induction l <;> first | grind [downgradeCpuPte] | grind (splits := 20) [downgradeCpuPte, Option.isSome]
theorem downgradeCpuPte_len_eq (va : Nat) (l : List CpuPte) : (downgradeCpuPte va l).length = l.length := by
  induction l <;> first | grind [downgradeCpuPte] | grind (splits := 20) [downgradeCpuPte, Option.isSome]
theorem downgradeCpuPte_key (va : Nat) (l : List CpuPte) (x : CpuPte) (h : x ∈ downgradeCpuPte va l) : ∃ y ∈ l, y.vaddr = x.vaddr := by
  induction l <;> first | grind [downgradeCpuPte] | grind (splits := 20) [downgradeCpuPte, Option.isSome]
theorem NoDupCpuPtes_downgradeCpuPte_p (va : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (downgradeCpuPte va l) := by
  induction l <;> first | grind [downgradeCpuPte, NoDupCpuPtes, downgradeCpuPte_key] | grind (splits := 20) [downgradeCpuPte, NoDupCpuPtes, downgradeCpuPte_key, Option.isSome]
theorem filterRangePtes_len_le (lo hi : Nat) (l : List CpuPte) : (filterRangePtes lo hi l).length ≤ l.length := by
  induction l <;> first | grind [filterRangePtes] | grind (splits := 20) [filterRangePtes, Option.isSome]
theorem filterRangePtes_sub (lo hi : Nat) (l : List CpuPte) (x : CpuPte) (h : x ∈ filterRangePtes lo hi l) : x ∈ l := by
  induction l <;> first | grind [filterRangePtes] | grind (splits := 20) [filterRangePtes, Option.isSome]
theorem filterRangePtes_key (lo hi : Nat) (l : List CpuPte) (x : CpuPte) (h : x ∈ filterRangePtes lo hi l) : ∃ y ∈ l, y.vaddr = x.vaddr := by
  induction l <;> first | grind [filterRangePtes] | grind (splits := 20) [filterRangePtes, Option.isSome]
theorem NoDupCpuPtes_filterRangePtes_p (lo hi : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (filterRangePtes lo hi l) := by
  induction l <;> first | grind [filterRangePtes, NoDupCpuPtes, filterRangePtes_sub, filterRangePtes_key] | grind (splits := 20) [filterRangePtes, NoDupCpuPtes, filterRangePtes_sub, filterRangePtes_key, Option.isSome]
theorem NoDupCpuPtes_cat_vaddr (l m : List CpuPte) : NoDupCpuPtes (l ++ m) ↔ NoDupCpuPtes l ∧ NoDupCpuPtes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.vaddr ≠ y.vaddr := by
  induction l <;> first | grind [NoDupCpuPtes] | grind (splits := 20) [NoDupCpuPtes, Option.isSome]
theorem findCpuPte_gs (va : Nat) (l : List CpuPte) (x : CpuPte) (h : findCpuPte va l = some x) : x ∈ l ∧ (x.vaddr == va) := by
  induction l <;> first | grind [findCpuPte] | grind (splits := 20) [findCpuPte, Option.isSome]
theorem findCpuPte_gn (va : Nat) (l : List CpuPte) (h : findCpuPte va l = none) : ∀ x ∈ l, ¬(x.vaddr == va) := by
  induction l <;> first | grind [findCpuPte] | grind (splits := 20) [findCpuPte, Option.isSome]
theorem removeCpuPte_gm (va : Nat) (l : List CpuPte) (x : CpuPte) (h : x ∈ removeCpuPte va l) : x ∈ l := by
  induction l <;> first | grind [removeCpuPte] | grind (splits := 20) [removeCpuPte, Option.isSome]
theorem removeCpuPte_gk (va : Nat) (l : List CpuPte) (x : CpuPte) (h : x ∈ l) (hc : ¬(x.vaddr == va)) : x ∈ removeCpuPte va l := by
  induction l <;> first | grind [removeCpuPte] | grind (splits := 20) [removeCpuPte, Option.isSome]
theorem removeCpuPte_findCpuPte_gl (va : Nat) (l : List CpuPte) (h : (findCpuPte va l).isSome = true) : (removeCpuPte va l).length + 1 = l.length := by
  induction l <;> first | grind [removeCpuPte, findCpuPte, Option.isSome] | grind (splits := 20) [removeCpuPte, findCpuPte, Option.isSome, Option.isSome]
theorem filterRangePtes_gm (lo hi : Nat) (l : List CpuPte) (x : CpuPte) (h : x ∈ filterRangePtes lo hi l) : x ∈ l := by
  induction l <;> first | grind [filterRangePtes] | grind (splits := 20) [filterRangePtes, Option.isSome]
theorem filterRangePtes_gi (lo hi : Nat) (l : List CpuPte) (x : CpuPte) : x ∈ filterRangePtes lo hi l ↔ x ∈ l ∧ (inRange lo hi x.vaddr) := by
  induction l <;> first | grind [filterRangePtes] | grind (splits := 20) [filterRangePtes, Option.isSome]
theorem removeCpuPte_idn (k : Nat) (l : List CpuPte) (h : ∀ e ∈ l, e.vaddr ≠ k) : removeCpuPte k l = l := by
  induction l <;> first | grind [removeCpuPte] | grind (splits := 20) [removeCpuPte, Option.isSome]
theorem removeCpuPte_findCpuPte_l (k : Nat) (l : List CpuPte) (e : CpuPte) (h : NoDupCpuPtes l) (h2 : findCpuPte k l = some e) : (removeCpuPte k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupCpuPtes, removeCpuPte, findCpuPte, removeCpuPte_idn] | grind (splits := 20) [NoDupCpuPtes, removeCpuPte, findCpuPte, removeCpuPte_idn, Option.isSome]
theorem downgradeCpuPte_idn (k : Nat) (l : List CpuPte) (h : ∀ e ∈ l, e.vaddr ≠ k) : downgradeCpuPte k l = l := by
  induction l <;> first | grind [downgradeCpuPte] | grind (splits := 20) [downgradeCpuPte, Option.isSome]
theorem NoDupCpuPtes_n_hh (l : List CpuPte) : (NoDupCpuPtes l) ↔ (l.map (·.vaddr)).Nodup := by
  induction l with
  | nil => simp [NoDupCpuPtes]
  | cons a0 t ih => simp only [NoDupCpuPtes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupCpuPtes_ap_id (a : CpuPte) (l : List CpuPte) (h : NoDupCpuPtes l) (h2 : ∀ x ∈ l, x.vaddr ≠ a.vaddr) : NoDupCpuPtes (l ++ [a]) := by
  rw [NoDupCpuPtes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeCpuPte_vaddr_s_hh (va : Nat) (l : List CpuPte) : ((removeCpuPte va l).map (·.vaddr)).Sublist (l.map (·.vaddr)) := by
  induction l with
  | nil => simp [removeCpuPte]
  | cons a0 t ih =>
    simp only [removeCpuPte, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupCpuPtes_removeCpuPte_id (va : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (removeCpuPte va l) := by
  rw [NoDupCpuPtes_n_hh] at h ⊢; exact h.sublist (removeCpuPte_vaddr_s_hh va l)
theorem downgradeCpuPte_vaddr_s_hh (va : Nat) (l : List CpuPte) : ((downgradeCpuPte va l).map (·.vaddr)).Sublist (l.map (·.vaddr)) := by
  induction l with
  | nil => simp [downgradeCpuPte]
  | cons a0 t ih =>
    simp only [downgradeCpuPte, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupCpuPtes_downgradeCpuPte_id (va : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (downgradeCpuPte va l) := by
  rw [NoDupCpuPtes_n_hh] at h ⊢; exact h.sublist (downgradeCpuPte_vaddr_s_hh va l)
theorem filterRangePtes_vaddr_s_hh (lo hi : Nat) (l : List CpuPte) : ((filterRangePtes lo hi l).map (·.vaddr)).Sublist (l.map (·.vaddr)) := by
  induction l with
  | nil => simp [filterRangePtes]
  | cons a0 t ih =>
    simp only [filterRangePtes, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupCpuPtes_filterRangePtes_id (lo hi : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (filterRangePtes lo hi l) := by
  rw [NoDupCpuPtes_n_hh] at h ⊢; exact h.sublist (filterRangePtes_vaddr_s_hh lo hi l)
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
theorem NoDupCpuPtes_CpuPte_vaddr_uq_hh (l : List CpuPte) (hn : NoDupCpuPtes l) (x y : CpuPte) (hx : x ∈ l) (hy : y ∈ l) (e : x.vaddr = y.vaddr) : x = y := by
  rw [NoDupCpuPtes_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findCpuPte_pk_hh (va0 : Nat) (l : List CpuPte) (e : CpuPte) (h : findCpuPte va0 l = some e) : e ∈ l ∧ (e.vaddr == va0) := by
  induction l generalizing e with
  | nil => simp [findCpuPte] at h
  | cons a0 t ih => first | grind [findCpuPte] | (simp only [findCpuPte] at h; (repeat' split at h) <;> grind)
grind_pattern findCpuPte_pk_hh => findCpuPte va0 l, some e
theorem findCpuPte_pk (va0 : Nat) (l : List CpuPte) (e : CpuPte) (h : findCpuPte va0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findCpuPte] at h
  | cons a0 t ih => first | grind [findCpuPte] | (simp only [findCpuPte] at h; (repeat' split at h) <;> grind)
theorem removeCpuPte_rz_hh (va0 : Nat) (l : List CpuPte) (h : ∀ y ∈ l, y.vaddr ≠ va0) : removeCpuPte va0 l = l := by
  induction l with
  | nil => simp [removeCpuPte]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeCpuPte, *]
theorem removeCpuPte_rk_hh (va0 : Nat) (l : List CpuPte) (hn : (l.map (·.vaddr)).Nodup) (x : CpuPte) : x ∈ removeCpuPte va0 l ↔ x ∈ l ∧ x.vaddr ≠ va0 := by
  induction l with
  | nil => simp [removeCpuPte]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeCpuPte_rz_hh va0 t; have hm : ∀ y ∈ t, y.vaddr ≠ a0.vaddr := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.vaddr = va0
    · have w := hz (by rw [← c]; exact hm); simp [removeCpuPte, c, w]; grind
    · simp [removeCpuPte, c, i]; grind
theorem List_length_removeCpuPte_rm_hh  (va0 : Nat) (l : List CpuPte) (e : CpuPte) (hn : (l.map (·.vaddr)).Nodup) (hm : e ∈ l) (hk : e.vaddr = va0) : List.length  (removeCpuPte va0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeCpuPte_rz_hh va0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeCpuPte, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vaddr = va0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeCpuPte, List.length_cons, c] at *; omega
theorem removeCpuPte_NoDupCpuPtes_ri (va0 : Nat) (l : List CpuPte) (hn : NoDupCpuPtes l) (x : CpuPte) (h : x ∈ removeCpuPte va0 l) : x ∈ l ∧ x.vaddr ≠ va0 := by
  rw [NoDupCpuPtes_n_hh] at hn; exact (removeCpuPte_rk_hh _ l hn x).1 h
theorem List_length_removeCpuPte_NoDupCpuPtes_rp_hh  (va0 : Nat) (l : List CpuPte) (e : CpuPte) (hn : NoDupCpuPtes l) (hm : e ∈ l) (hk : e.vaddr = va0) : List.length  (removeCpuPte va0 l) + List.length  [e] = List.length  l := by
  rw [NoDupCpuPtes_n_hh] at hn; exact List_length_removeCpuPte_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeCpuPte_NoDupCpuPtes_rp_hh => List.length  (removeCpuPte va0 l), e ∈ l
theorem NoDupCpuPtes_pw_hh (l : List CpuPte) : NoDupCpuPtes l ↔ l.Pairwise (fun uu vv => uu.vaddr ≠ vv.vaddr) := by
  induction l with
  | nil => simp [NoDupCpuPtes]
  | cons a t ih => first | (simp only [NoDupCpuPtes, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupCpuPtes]
    | cons c u =>
      simp only [NoDupCpuPtes] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupCpuPtes_sl_hh (l m : List CpuPte) (h : m.Sublist l) (h2 : NoDupCpuPtes l) : NoDupCpuPtes m := by
  rw [NoDupCpuPtes_pw_hh] at *; exact h2.sublist h
theorem NoDupCpuPtes_tail_sq (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes l.tail := NoDupCpuPtes_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupCpuPtes_dropLast_sq (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes l.dropLast := NoDupCpuPtes_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeCpuPte_sb_hh (va0 : Nat) (l : List CpuPte) : (removeCpuPte va0 l).Sublist l := by
  induction l with
  | nil => simp [removeCpuPte]
  | cons a0 t ih => simp only [removeCpuPte]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupCpuPtes_removeCpuPte_sq (va0 : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (removeCpuPte va0 l) := NoDupCpuPtes_sl_hh _ _ (removeCpuPte_sb_hh va0 l) h
theorem filterRangePtes_sb_hh (lo0 hi0 : Nat) (l : List CpuPte) : (filterRangePtes lo0 hi0 l).Sublist l := by
  induction l with
  | nil => simp [filterRangePtes]
  | cons a0 t ih => simp only [filterRangePtes]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupCpuPtes_filterRangePtes_sq (lo0 hi0 : Nat) (l : List CpuPte) (h : NoDupCpuPtes l) : NoDupCpuPtes (filterRangePtes lo0 hi0 l) := NoDupCpuPtes_sl_hh _ _ (filterRangePtes_sb_hh lo0 hi0 l) h
--auto
theorem fd (k va : Nat) (h : k ≠ va) (l : List CpuPte) : findCpuPte k (downgradeCpuPte va l) = findCpuPte k l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [downgradeCpuPte]; split <;> simp only [findCpuPte] <;> grind
theorem fm (lo hi : Nat) (l : List CpuPte) (e : CpuPte) (h : e ∈ filterRangePtes lo hi l) : e ∈ l ∧ lo ≤ e.vaddr ∧ e.vaddr < hi := by
  induction l with
  | nil => simp [filterRangePtes] at h
  | cons a t ih => simp only [filterRangePtes] at h; split at h <;> simp_all [inRange] <;> grind
theorem ff (l : List CpuPte) (hn : NoDupCpuPtes l) (e : CpuPte) (h : e ∈ l) : findCpuPte e.vaddr l = some e := by
  induction l with
  | nil => simp at h
  | cons a t ih => have q := NoDupCpuPtes_CpuPte_vaddr_uq_hh (a :: t) hn a e (by simp) h; simp only [findCpuPte]; have := ih hn.2; grind
--nohint fd
--nohint fm
--nohint ff

set_option maxHeartbeats 0 in
theorem step_ok (s : HmmState) (op : HmmOp) (h : ValidHmm s) : ValidHmm (stepHmm s op) := by
  simp only [ValidHmm] at h
  cases op <;> (try simp only [stepHmm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHmm]); (repeat' apply And.intro)))
  · omega
  · grind [findCpuPte, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_gs, findCpuPte_gn, findCpuPte_pk]
  · grind [findCpuPte, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, NoDupCpuPtes_ap_id, findCpuPte_pk, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · grind [findCpuPte, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_gs, findCpuPte_gn, findCpuPte_pk]
  · omega
  · grind [NoDupCpuPtes, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, NoDupCpuPtes_ap_id, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · grind [findCpuPte, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_gs, findCpuPte_gn, findCpuPte_pk]
  · omega
  · grind [inRange, removeCpuPte, NoDupCpuPtes, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq]
  · grind [inRange, findCpuPte, removeCpuPte, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, removeCpuPte_idn, removeCpuPte_findCpuPte_l, NoDupCpuPtes_removeCpuPte_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_removeCpuPte_sq]
  · omega
  · grind [inRange, downgradeCpuPte, NoDupCpuPtes, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, NoDupCpuPtes_cat_vaddr, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · have v := h.2.2; cases c : s.pendingSnap with
    | none => trivial
    | some sn => simp only [c] at v ⊢; refine ⟨v.1, v.2.1, fun a b e he => ?_⟩; have w := v.2.2 a b e he; refine ⟨w.1, w.2.1, ?_⟩; rw [fd _ _ ?_]; exact w.2.2; intro k; rw [k] at w; have z := v.2.1 b; exact ‹¬(inRange _ _ _ && _) = true› (by simp [inRange, w.1, w.2.1, z])
  · omega
  · grind [NoDupCpuPtes, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, NoDupCpuPtes_ap_id, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · grind [findCpuPte, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_gs, findCpuPte_gn, findCpuPte_pk]
  · omega
  · grind [NoDupCpuPtes, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, NoDupCpuPtes_ap_id, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · omega
  · grind []
  · grind [findCpuPte, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_gs, findCpuPte_gn, findCpuPte_pk]
  · omega
  · grind [NoDupCpuPtes, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, NoDupCpuPtes_ap_id, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · grind []
  · grind []
  · intro _ _ e he; have w := fm _ _ _ _ he; exact ⟨w.2.1, w.2.2, ff _ h.2.1 _ w.1⟩
  · omega
  · grind [NoDupCpuPtes, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, NoDupCpuPtes_ap_id, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · grind []
  · omega
  · grind [NoDupCpuPtes, NoDupCpuPtes_append, NoDupCpuPtes_cat_vaddr, NoDupCpuPtes_ap_id, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq]
  · grind []
theorem run_ok (ops : List HmmOp) : ∀ s, ValidHmm s → ValidHmm (runHmm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHmm, initHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]; done) | grind [ValidHmm, initHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq] | (simp [ValidHmm, initHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]; omega))
  · ((try simp only [stepHmm]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidHmm, stepHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq])
  · (simp_all [inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, initHmm, stepHmm, runHmm, NoDupCpuPtes, ValidHmm, hmmWitnessTrace, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]; done)
  · (simp_all [inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, initHmm, stepHmm, runHmm, NoDupCpuPtes, ValidHmm, hmmWitnessTrace, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]; done)
  · (simp_all [inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, initHmm, stepHmm, runHmm, NoDupCpuPtes, ValidHmm, hmmWitnessTrace, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]; done)
  · (simp_all [inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, initHmm, stepHmm, runHmm, NoDupCpuPtes, ValidHmm, hmmWitnessTrace, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]; done)
  · (simp_all [inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, initHmm, stepHmm, runHmm, NoDupCpuPtes, ValidHmm, hmmWitnessTrace, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]; done)
  · grind [ValidHmm, stepHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]
  · grind [ValidHmm, stepHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]
  · grind [ValidHmm, stepHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]
  · grind [ValidHmm, stepHmm, inRange, findCpuPte, removeCpuPte, downgradeCpuPte, filterRangePtes, NoDupCpuPtes, findCpuPte_mem, findCpuPte_none, findCpuPte_isNone, findCpuPte_uniq, removeCpuPte_len, removeCpuPte_mem, NoDupCpuPtes_removeCpuPte, removeCpuPte_ne, NoDupCpuPtes_append, downgradeCpuPte_len_le, downgradeCpuPte_len_eq, downgradeCpuPte_key, NoDupCpuPtes_downgradeCpuPte_p, filterRangePtes_len_le, filterRangePtes_sub, filterRangePtes_key, NoDupCpuPtes_filterRangePtes_p, NoDupCpuPtes_cat_vaddr, findCpuPte_gs, findCpuPte_gn, removeCpuPte_gm, removeCpuPte_gk, removeCpuPte_findCpuPte_gl, filterRangePtes_gm, filterRangePtes_gi, removeCpuPte_idn, removeCpuPte_findCpuPte_l, downgradeCpuPte_idn, NoDupCpuPtes_ap_id, NoDupCpuPtes_removeCpuPte_id, NoDupCpuPtes_downgradeCpuPte_id, NoDupCpuPtes_filterRangePtes_id, findCpuPte_pk, removeCpuPte_NoDupCpuPtes_ri, NoDupCpuPtes_tail_sq, NoDupCpuPtes_dropLast_sq, NoDupCpuPtes_removeCpuPte_sq, NoDupCpuPtes_filterRangePtes_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
