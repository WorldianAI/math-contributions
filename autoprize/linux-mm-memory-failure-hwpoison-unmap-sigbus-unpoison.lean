/-
  AutoPrize (autoprize.org), problem linux-mm-memory-failure-hwpoison-unmap-sigbus-unpoison
  Accepted 2026-12-31, proof id 60142, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPage_mem (k : Nat) (l : List HwPage) (e : HwPage) (h : findPage k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_none (k : Nat) (l : List HwPage) (h : findPage k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_isNone (k : Nat) (l : List HwPage) (h : (findPage k l).isSome = false) : findPage k l = none := by
  induction l <;> first | grind [findPage, Option.isSome] | grind (splits := 20) [findPage, Option.isSome, Option.isSome]
theorem findPage_uniq (l : List HwPage) (e : HwPage) (hn : NoDupPages l) (h : e ∈ l) : findPage e.pfn l = some e := by
  induction l <;> first | grind [findPage, NoDupPages] | grind (splits := 20) [findPage, NoDupPages, Option.isSome]
theorem updPage_mem (k : Nat) (fn : HwPage → HwPage) (l : List HwPage) (x : HwPage) (h : x ∈ updPage k fn l) : x ∈ l ∨ ∃ e, findPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPage, updPage] | grind (splits := 20) [findPage, updPage, Option.isSome]
theorem updPage_same (k : Nat) (fn : HwPage → HwPage) (l : List HwPage) (hf : ∀ e, (fn e).pfn = e.pfn) : findPage k (updPage k fn l) = (findPage k l).map fn := by
  induction l <;> first | grind [findPage, updPage] | grind (splits := 20) [findPage, updPage, Option.isSome]
theorem updPage_other (k j : Nat) (fn : HwPage → HwPage) (l : List HwPage) (hf : ∀ e, (fn e).pfn = e.pfn) (h : j ≠ k) : findPage j (updPage k fn l) = findPage j l := by
  induction l <;> first | grind [findPage, updPage] | grind (splits := 20) [findPage, updPage, Option.isSome]
theorem updPage_memk (k : Nat) (fn : HwPage → HwPage) (l : List HwPage) (x : HwPage) (hf : ∀ e, (fn e).pfn = e.pfn) (hn : NoDupPages l) (h : x ∈ updPage k fn l) : (x ∈ l ∧ x.pfn ≠ k) ∨ ∃ e, findPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPage, updPage, NoDupPages, updPage_mem, findPage_mem] | grind (splits := 20) [findPage, updPage, NoDupPages, updPage_mem, findPage_mem, Option.isSome]
theorem countQuarantined_updPage (k : Nat) (fn : HwPage → HwPage) (l : List HwPage) (e : HwPage) (h : findPage k l = some e) : countQuarantined (updPage k fn l) + ((if e.state == .quarantined then 1 else 0)) = countQuarantined l + ((if (fn e).state == .quarantined then 1 else 0)) := by
  induction l <;> first | grind [findPage, updPage, countQuarantined] | grind (splits := 20) [findPage, updPage, countQuarantined, Option.isSome]
theorem countQuarantined_findPage_le (k : Nat) (l : List HwPage) (e : HwPage) (h : findPage k l = some e) : ((if e.state == .quarantined then 1 else 0)) ≤ countQuarantined l := by
  induction l <;> first | grind [findPage, countQuarantined] | grind (splits := 20) [findPage, countQuarantined, Option.isSome]
theorem updPage_length (k : Nat) (fn : HwPage → HwPage) (l : List HwPage) : (updPage k fn l).length = l.length := by
  induction l <;> first | grind [updPage] | grind (splits := 20) [updPage, Option.isSome]
theorem NoDupPages_updPage (k : Nat) (fn : HwPage → HwPage) (l : List HwPage) (hf : ∀ e, (fn e).pfn = e.pfn) (h : NoDupPages l) : NoDupPages (updPage k fn l) := by
  induction l <;> first | grind [updPage, NoDupPages, findPage_mem, updPage_mem] | grind (splits := 20) [updPage, NoDupPages, findPage_mem, updPage_mem, Option.isSome]
theorem removePtesFor_mem (k : Nat) (l : List PteEntry) (x : PteEntry) (h : x ∈ removePtesFor k l) : x ∈ l := by
  induction l <;> first | grind [removePtesFor] | grind (splits := 20) [removePtesFor, Option.isSome]
theorem countQuarantined_append (l m : List HwPage) : countQuarantined (l ++ m) = countQuarantined l + countQuarantined m := by
  induction l <;> first | grind [countQuarantined] | grind (splits := 20) [countQuarantined, Option.isSome]
theorem NoDupPages_append (l : List HwPage) (a : HwPage) (h : NoDupPages l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPages (l ++ [a]) := by
  induction l <;> first | grind [NoDupPages] | grind (splits := 20) [NoDupPages, Option.isSome]
theorem NoDupPages_cat_pfn (l m : List HwPage) : NoDupPages (l ++ m) ↔ NoDupPages l ∧ NoDupPages m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pfn ≠ y.pfn := by
  induction l <;> first | grind [NoDupPages] | grind (splits := 20) [NoDupPages, Option.isSome]
theorem findPage_gs (pfn : Nat) (l : List HwPage) (x : HwPage) (h : findPage pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem findPage_gn (pfn : Nat) (l : List HwPage) (h : findPage pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem hasPte_gx (pid pfn : Nat) (l : List PteEntry) : hasPte pid pfn l = true ↔ ∃ x ∈ l, ((x.pid == pid && x.pfn == pfn)) := by
  induction l <;> first | grind [hasPte] | grind (splits := 20) [hasPte, Option.isSome]
theorem removePtesFor_gm (pfn : Nat) (l : List PteEntry) (x : PteEntry) (h : x ∈ removePtesFor pfn l) : x ∈ l := by
  induction l <;> first | grind [removePtesFor] | grind (splits := 20) [removePtesFor, Option.isSome]
theorem removePtesFor_gi (pfn : Nat) (l : List PteEntry) (x : PteEntry) : x ∈ removePtesFor pfn l ↔ x ∈ l ∧ ¬(x.pfn == pfn) := by
  induction l <;> first | grind [removePtesFor] | grind (splits := 20) [removePtesFor, Option.isSome]
theorem hasPte_app_or (pid pfn : Nat) (l m : List PteEntry) : hasPte pid pfn (l ++ m) = (hasPte pid pfn l || hasPte pid pfn m) := by
  induction l <;> first | grind [hasPte] | grind (splits := 20) [hasPte, Option.isSome]
theorem countPtesFor_app_add (pfn : Nat) (l m : List PteEntry) : countPtesFor pfn (l ++ m) = countPtesFor pfn l + countPtesFor pfn m := by
  induction l <;> first | grind [countPtesFor] | grind (splits := 20) [countPtesFor, Option.isSome]
theorem countQuarantined_app_add  (l m : List HwPage) : countQuarantined  (l ++ m) = countQuarantined  l + countQuarantined  m := by
  induction l <;> first | grind [countQuarantined] | grind (splits := 20) [countQuarantined, Option.isSome]
theorem NoDupPages_n_hh (l : List HwPage) : (NoDupPages l) ↔ (l.map (·.pfn)).Nodup := by
  induction l with
  | nil => simp [NoDupPages]
  | cons a0 t ih => simp only [NoDupPages, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPages_ap_id (a : HwPage) (l : List HwPage) (h : NoDupPages l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPages (l ++ [a]) := by
  rw [NoDupPages_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updPage_pfn_s_hh (pfn : Nat) (fn : HwPage → HwPage) (l : List HwPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) : ((updPage pfn fn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updPage]
  | cons a0 t ih =>
    simp only [updPage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPages_updPage_id (pfn : Nat) (fn : HwPage → HwPage) (l : List HwPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) (h : NoDupPages l) : NoDupPages (updPage pfn fn l) := by
  rw [NoDupPages_n_hh] at h ⊢; exact h.sublist (updPage_pfn_s_hh pfn fn l hf_fn)
theorem countQuarantined_findPage_fle  (k0 : Nat) (l0 : List HwPage) (e0 : HwPage) (h : findPage k0 l0 = some e0) : (if e0.state == .quarantined then 1 else 0) ≤ countQuarantined l0 := by
  induction l0 with
  | nil => simp [findPage] at h
  | cons a0 t0 ih =>
    simp only [findPage] at h; split at h
    · cases h; simp only [countQuarantined]; omega
    · have := ih h; simp only [countQuarantined]; omega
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
theorem NoDupPages_HwPage_pfn_uq_hh (l : List HwPage) (hn : NoDupPages l) (x y : HwPage) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [NoDupPages_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updPage_yw (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (x : HwPage) (h : x ∈ updPage pfn0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPage] at h
  | cons a0 t ih => simp only [updPage] at h; grind
theorem updPage_yz_hh (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : updPage pfn0 fn0 l = l := by
  induction l with
  | nil => simp [updPage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updPage, *]
theorem updPage_pfn_yk_hh (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : (l.map (·.pfn)).Nodup) (x : HwPage) (h : x ∈ updPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPage] at h
  | cons a0 t ih => have hz := updPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updPage] at h; grind
theorem countQuarantined_updPage_ym_hh  (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (e : HwPage) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countQuarantined  (updPage pfn0 fn0 l) + countQuarantined  [e] = countQuarantined  l + countQuarantined  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updPage, countQuarantined, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updPage, countQuarantined, c] at *; omega
theorem countQuarantined_updPage_NoDupPages_yp_hh  (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (e : HwPage) (hn : NoDupPages l) (hm : e ∈ l) (hk : e.pfn = pfn0) : countQuarantined  (updPage pfn0 fn0 l) + countQuarantined  [e] = countQuarantined  l + countQuarantined  [fn0 e] := by
  rw [NoDupPages_n_hh] at hn; exact countQuarantined_updPage_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countQuarantined_updPage_NoDupPages_yp_hh => countQuarantined  (updPage pfn0 fn0 l), e ∈ l
theorem updPage_findPage_fs (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) : findPage pfn0 (updPage pfn0 fn0 l) = (findPage pfn0 l).map fn0 := by
  induction l with
  | nil => simp [updPage, findPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> simp [updPage, findPage, c, hf, ih]
theorem updPage_findPage_fo (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (j : Nat) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hj : j ≠ pfn0) : findPage j (updPage pfn0 fn0 l) = findPage j l := by
  induction l with
  | nil => simp [updPage, findPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> by_cases c2 : a0.pfn = j <;> first | (simp [updPage, findPage, c, c2, hf, ih]; done) | (simp [updPage, findPage, c, c2, hf, ih] <;> simp_all; done) | grind [updPage, findPage]
theorem updPage_NoDupPages_yi_hh (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (y : HwPage) (hn : NoDupPages l) (h : y ∈ l) : (y ∈ updPage pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updPage pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [NoDupPages_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updPage_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updPage, c], c⟩
      · exact Or.inl ⟨by simp [updPage, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updPage, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updPage, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updPage, c, q.1], q.2⟩
grind_pattern updPage_NoDupPages_yi_hh => updPage pfn0 fn0 l, y ∈ l
theorem updPage_NoDupPages_ye_hh (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (e x : HwPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPages l) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupPages_n_hh] at q
  rcases updPage_pfn_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupPages_HwPage_pfn_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updPage_NoDupPages_ye_hh => x ∈ updPage pfn0 fn0 l, e ∈ l
theorem updPage_NoDupPages_yk (pfn0 : Nat) (fn0 : HwPage → HwPage) (l : List HwPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPages l) (x : HwPage) (h : x ∈ updPage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [NoDupPages_n_hh] at hn; exact updPage_pfn_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findPage_pk_hh (pfn0 : Nat) (l : List HwPage) (e : HwPage) (h : findPage pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findPage] at h
  | cons a0 t ih => first | grind [findPage] | (simp only [findPage] at h; (repeat' split at h) <;> grind)
grind_pattern findPage_pk_hh => findPage pfn0 l, some e
theorem findPage_pk (pfn0 : Nat) (l : List HwPage) (e : HwPage) (h : findPage pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPage] at h
  | cons a0 t ih => first | grind [findPage] | (simp only [findPage] at h; (repeat' split at h) <;> grind)
theorem countPtesFor_ml_hh (pfn0 : Nat) (l : List PteEntry) (e : PteEntry) (h : e ∈ l) : countPtesFor pfn0 [e] ≤ countPtesFor pfn0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPtesFor]; omega
                    · have := ih g; simp only [countPtesFor] at *; omega
grind_pattern countPtesFor_ml_hh => countPtesFor pfn0 l, e ∈ l
theorem countQuarantined_ml_hh  (l : List HwPage) (e : HwPage) (h : e ∈ l) : countQuarantined  [e] ≤ countQuarantined  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countQuarantined]; omega
                    · have := ih g; simp only [countQuarantined] at *; omega
grind_pattern countQuarantined_ml_hh => countQuarantined  l, e ∈ l
theorem removePtesFor_rz_hh (pfn0 : Nat) (l : List PteEntry) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : removePtesFor pfn0 l = l := by
  induction l with
  | nil => simp [removePtesFor]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removePtesFor, *]
theorem removePtesFor_rk_hh (pfn0 : Nat) (l : List PteEntry) (hn : (l.map (·.pfn)).Nodup) (x : PteEntry) : x ∈ removePtesFor pfn0 l ↔ x ∈ l ∧ x.pfn ≠ pfn0 := by
  induction l with
  | nil => simp [removePtesFor]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removePtesFor_rz_hh pfn0 t; have hm : ∀ y ∈ t, y.pfn ≠ a0.pfn := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.pfn = pfn0
    · have w := hz (by rw [← c]; exact hm); simp [removePtesFor, c, w]; grind
    · simp [removePtesFor, c, i]; grind
theorem countPtesFor_removePtesFor_rm_hh (pfn0 : Nat) (pfn0 : Nat) (l : List PteEntry) (e : PteEntry) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countPtesFor pfn0 (removePtesFor pfn0 l) + countPtesFor pfn0 [e] = countPtesFor pfn0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removePtesFor_rz_hh pfn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removePtesFor, countPtesFor, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removePtesFor, countPtesFor, c] at *; omega
theorem List_length_removePtesFor_rm_hh  (pfn0 : Nat) (l : List PteEntry) (e : PteEntry) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : List.length  (removePtesFor pfn0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removePtesFor_rz_hh pfn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removePtesFor, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removePtesFor, List.length_cons, c] at *; omega
theorem countPtesFor_removePtesFor_cc_hh (pfn0 : Nat) (l : List PteEntry) : (removePtesFor pfn0 l).length + countPtesFor pfn0 l = l.length := by
  induction l with
  | nil => simp [removePtesFor, countPtesFor]
  | cons a0 t ih => simp only [removePtesFor, countPtesFor]; (repeat' split) <;> simp_all [countPtesFor] <;> omega
grind_pattern countPtesFor_removePtesFor_cc_hh => (removePtesFor pfn0 l).length
theorem countPtesFor_removePtesFor_lx_hh (pfn1 : Nat) (pfn0 : Nat) (l : List PteEntry) : countPtesFor pfn1 (removePtesFor pfn0 l) ≤ countPtesFor pfn1 l := by
  induction l with
  | nil => simp [removePtesFor, countPtesFor]
  | cons a0 t ih => simp only [removePtesFor, countPtesFor]; (repeat' split) <;> simp_all [countPtesFor] <;> omega
grind_pattern countPtesFor_removePtesFor_lx_hh => countPtesFor pfn1 (removePtesFor pfn0 l)
theorem NoDupPages_pw_hh (l : List HwPage) : NoDupPages l ↔ l.Pairwise (fun uu vv => uu.pfn ≠ vv.pfn) := by
  induction l with
  | nil => simp [NoDupPages]
  | cons a t ih => first | (simp only [NoDupPages, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupPages]
    | cons c u =>
      simp only [NoDupPages] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupPages_sl_hh (l m : List HwPage) (h : m.Sublist l) (h2 : NoDupPages l) : NoDupPages m := by
  rw [NoDupPages_pw_hh] at *; exact h2.sublist h
theorem NoDupPages_tail_sq (l : List HwPage) (h : NoDupPages l) : NoDupPages l.tail := NoDupPages_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPages_dropLast_sq (l : List HwPage) (h : NoDupPages l) : NoDupPages l.dropLast := NoDupPages_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupPtes_pw_hh (l : List PteEntry) : NoDupPtes l ↔ l.Pairwise (fun uu vv => uu ≠ vv) := by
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
theorem NoDupPtes_sl_hh (l m : List PteEntry) (h : m.Sublist l) (h2 : NoDupPtes l) : NoDupPtes m := by
  rw [NoDupPtes_pw_hh] at *; exact h2.sublist h
theorem NoDupPtes_tail_sq (l : List PteEntry) (h : NoDupPtes l) : NoDupPtes l.tail := NoDupPtes_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPtes_dropLast_sq (l : List PteEntry) (h : NoDupPtes l) : NoDupPtes l.dropLast := NoDupPtes_sl_hh _ _ (List.dropLast_sublist _) h
theorem removePtesFor_sb_hh (pfn0 : Nat) (l : List PteEntry) : (removePtesFor pfn0 l).Sublist l := by
  induction l with
  | nil => simp [removePtesFor]
  | cons a0 t ih => simp only [removePtesFor]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupPtes_removePtesFor_sq (pfn0 : Nat) (l : List PteEntry) (h : NoDupPtes l) : NoDupPtes (removePtesFor pfn0 l) := NoDupPtes_sl_hh _ _ (removePtesFor_sb_hh pfn0 l) h
--auto
theorem fs (k : Nat) (l : List HwPage) (c : HwPage) (h : findPage k l = some c) : c ∈ l ∧ c.pfn = k := by
  induction l with
  | nil => simp [findPage] at h
  | cons a t ih => simp only [findPage] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem fn (k : Nat) (l : List HwPage) (h : ¬ (findPage k l).isSome = true) : ∀ x ∈ l, x.pfn ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findPage] at h; split at h
                   · simp at h
                   · rename_i d; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; simpa using d
                     · exact ih h x g
theorem uq (l : List HwPage) (n : NoDupPages l) (x y : HwPage) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
                   · rw [p, q]
                   · subst p; exact absurd e (n.1 y q)
                   · subst q; exact absurd e.symm (n.1 x p)
                   · exact ih n.2 p q
theorem um (k : Nat) (f : HwPage → HwPage) (l : List HwPage) (n : NoDupPages l) (x : HwPage) (h : x ∈ updPage k f l) : (∃ y ∈ l, y.pfn = k ∧ x = f y) ∨ (x ∈ l ∧ x.pfn ≠ k) := by
  induction l with
  | nil => simp [updPage] at h
  | cons a t ih => simp only [updPage] at h; split at h
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inl ⟨a, by simp, d, g⟩
                     · exact Or.inr ⟨by simp [g], fun e => n.1 x g (by rw [d, e])⟩
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inr ⟨by simp [g], by rw [g]; exact d⟩
                     · rcases ih n.2 g with ⟨y, y1, y2⟩ | q
                       · exact Or.inl ⟨y, by simp [y1], y2⟩
                       · exact Or.inr ⟨by simp [q.1], q.2⟩
theorem un (k : Nat) (f : HwPage → HwPage) (hf : ∀ x, (f x).pfn = x.pfn) (l : List HwPage) (n : NoDupPages l) : NoDupPages (updPage k f l) := by
  induction l with
  | nil => exact n
  | cons a t ih => simp only [updPage]; split
                   · refine ⟨fun x hx => ?_, n.2⟩; rw [hf]; exact n.1 x hx
                   · refine ⟨fun x hx => ?_, ih n.2⟩; rcases um k f t n.2 x hx with ⟨y, y1, _, y3⟩ | q
                     · rw [y3, hf]; exact n.1 y y1
                     · exact n.1 x q.1
theorem uf (k : Nat) (f : HwPage → HwPage) (hf : ∀ x, (f x).pfn = x.pfn) (l : List HwPage) (j : Nat) : findPage j (updPage k f l) = if j = k then (findPage j l).map f else findPage j l := by
  induction l with
  | nil => simp [updPage, findPage]
  | cons a t ih => simp only [updPage]; split
                   · rename_i d; simp at d; simp only [findPage, hf, d]; by_cases g : j = k
                     · subst g; simp
                     · simp [g, Ne.symm g]
                   · rename_i d; simp only [findPage, ih]; split
                     · rename_i d2; simp at d d2; rw [if_neg (by rw [← d2]; exact d)]
                     · rfl
theorem c0 (k : Nat) (l : List PteEntry) (h : ∀ x ∈ l, x.pfn ≠ k) : countPtesFor k l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countPtesFor, ih (fun x hx => h x (by simp [hx]))]; simp [h a (by simp)]
theorem cr (j k : Nat) (l : List PteEntry) : countPtesFor j (removePtesFor k l) = if j = k then 0 else countPtesFor j l := by
  induction l with
  | nil => simp [removePtesFor, countPtesFor]
  | cons a t ih => simp only [removePtesFor]; split
                   · rename_i c; simp at c; rw [ih]; split
                     · rfl
                     · rename_i d; simp only [countPtesFor]; rw [if_neg (show ¬ (a.pfn == j) = true by simp; omega)]; omega
                   · rename_i c; simp at c; simp only [countPtesFor, ih]; by_cases d : j = k
                     · have : ¬ a.pfn = j := by omega
                       simp [d, c]
                     · simp [d]
theorem sl (k : Nat) (l : List PteEntry) : (sigbusForPfn k l).length = countPtesFor k l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sigbusForPfn, countPtesFor]; split <;> simp only [List.length_cons, ih] <;> omega
theorem sb (k : Nat) (l : List PteEntry) (e : PteEntry) (h : e ∈ l) (he : e.pfn = k) : { pid := e.pid, pfn := k, actionRequired := true } ∈ sigbusForPfn k l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [sigbusForPfn]; rcases List.mem_cons.1 h with g | g
                   · subst g; rw [if_pos (by simpa using he)]; simp
                   · split
                     · exact List.mem_cons_of_mem _ (ih g)
                     · exact ih g
theorem mf (s : MemFailState) (k : Nat) (p : HwPage) (e : findPage k s.pages = some p) (n : p.state = .normal) : (stepMemFail s (.memoryFailure k)).ptes = removePtesFor k s.ptes ∧ (stepMemFail s (.memoryFailure k)).sigbusLog = s.sigbusLog ++ sigbusForPfn k s.ptes ∧ (stepMemFail s (.memoryFailure k)).pages = updPage k (fun x => { x with refcount := x.refcount - countPtesFor k s.ptes, state := .isolating, hwpoison := true }) s.pages := by
  simp [stepMemFail, e, n]
--nohint fs
--nohint fn
--nohint uq
--nohint um
--nohint un
--nohint uf
--nohint c0
--nohint cr
--nohint sl
--nohint sb
--nohint mf

set_option maxHeartbeats 0 in
theorem step_ok (s : MemFailState) (op : MemFailOp) (h : ValidMemFail s) : ValidMemFail (stepMemFail s op) := by
  simp only [ValidMemFail] at h
  cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMemFail]); (repeat' apply And.intro)))
  · grind [findPage, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, findPage_pk]
  · grind [findPage, NoDupPages, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, NoDupPages_ap_id, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq]
  · grind [findPage, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, findPage_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq]
  · grind [findPage, countQuarantined, findPage_mem, findPage_none, findPage_isNone, countQuarantined_append, findPage_gs, findPage_gn, countQuarantined_app_add, findPage_pk]
  · rename_i k c; intro x hx; rcases List.mem_cons.1 hx with g | g
    · have z : countPtesFor k s.ptes = 0 := c0 _ _ (fun e he q => by
        obtain ⟨p, p1, p2, _⟩ := h.2.2.2.2 e he; exact fn _ _ c p p1 (by rw [p2, q]))
      rw [g]; refine ⟨?_, by simp, by simp⟩; show 1 + countPtesFor k s.ptes ≤ 1; omega
    · exact h.2.2.2.1 x g
  · grind [findPage, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, findPage_pk]
  · grind [findPage, updPage, hasPte, NoDupPages, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, updPage_length, NoDupPages_updPage, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, hasPte_app_or, NoDupPages_ap_id, NoDupPages_updPage_id, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq]
  · grind [findPage, hasPte, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, hasPte_gx, hasPte_app_or, findPage_pk]
  · grind [findPage, hasPte, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, hasPte_gx, hasPte_app_or, findPage_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq]
  · grind [findPage, updPage, hasPte, countQuarantined, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, countQuarantined_append, findPage_gs, findPage_gn, hasPte_gx, hasPte_app_or, countQuarantined_app_add, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, hasPte, countPtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, hasPte_gx, hasPte_app_or, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, hasPte, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, hasPte_gx, hasPte_app_or, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, NoDupPages, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, updPage_length, NoDupPages_updPage, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, NoDupPages_ap_id, NoDupPages_updPage_id, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq]
  · grind [findPage, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, findPage_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq]
  · grind [findPage, updPage, countQuarantined, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, countQuarantined_append, findPage_gs, findPage_gn, countQuarantined_app_add, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, NoDupPages, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, updPage_length, NoDupPages_updPage, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, countPtesFor_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq]
  · grind [findPage, countPtesFor, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, countPtesFor_app_add, findPage_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq]
  · grind [findPage, updPage, countPtesFor, countQuarantined, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, countQuarantined_append, findPage_gs, findPage_gn, countPtesFor_app_add, countQuarantined_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, NoDupPages, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, updPage_length, NoDupPages_updPage, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, countPtesFor_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq]
  · grind [findPage, removePtesFor, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, removePtesFor_mem, findPage_gs, findPage_gn, removePtesFor_gm, removePtesFor_gi, findPage_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · grind [findPage, updPage, countPtesFor, countQuarantined, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, countQuarantined_append, findPage_gs, findPage_gn, countPtesFor_app_add, countQuarantined_app_add, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · intro x hx; rcases um _ _ _ h.1 x hx with ⟨y, y1, y2, y3⟩ | g
    · have v := h.2.2.2.1 y y1; subst y3; rw [y2] at v; simp only [y2, cr, if_true]; refine ⟨by omega, by simp, by simp⟩
    · have v := h.2.2.2.1 x g.1; rw [cr, if_neg g.2]; exact v
  · grind [findPage, updPage, countPtesFor, removePtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, removePtesFor_mem, findPage_gs, findPage_gn, removePtesFor_gm, removePtesFor_gi, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, NoDupPages, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, updPage_length, NoDupPages_updPage, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, countPtesFor_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq]
  · grind [findPage, countPtesFor, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, countPtesFor_app_add, findPage_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq]
  · grind [findPage, updPage, countPtesFor, countQuarantined, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, countQuarantined_append, findPage_gs, findPage_gn, countPtesFor_app_add, countQuarantined_app_add, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, NoDupPages, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, updPage_length, NoDupPages_updPage, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, NoDupPages_ap_id, NoDupPages_updPage_id, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq]
  · grind [findPage, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_gs, findPage_gn, findPage_pk, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq]
  · grind [findPage, updPage, countQuarantined, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, countQuarantined_append, findPage_gs, findPage_gn, countQuarantined_app_add, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, countPtesFor, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, countPtesFor_app_add, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
  · grind [findPage, updPage, findPage_mem, findPage_none, findPage_isNone, updPage_mem, updPage_same, updPage_other, updPage_length, findPage_gs, findPage_gn, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, findPage_pk]
theorem run_ok (ops : List MemFailOp) : ∀ s, ValidMemFail s → ValidMemFail (runMemFail s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMemFail (initMemFail ) := by
  first | (simp [ValidMemFail, initMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]; done) | grind [ValidMemFail, initMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq] | (simp [ValidMemFail, initMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]; omega)
theorem reach_ok  (ops : List MemFailOp) : ValidMemFail (runMemFail (initMemFail ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMemFail (initMemFail ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMemFail, initMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]; done) | grind [ValidMemFail, initMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq] | (simp [ValidMemFail, initMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]; omega))
  · rename_i s k p v e n; rw [(mf s k p e n).1, cr, if_pos rfl]
  · rename_i s k p v e n; rw [(mf s k p e n).2.1, List.length_append, sl]
  · rename_i s k p v e n x h1 h2; rw [(mf s k p e n).2.1]; exact List.mem_append_right _ (sb _ _ _ h1 h2)
  · rename_i s k p v e n; rw [(mf s k p e n).2.2, uf _ _ (by intro x; rfl), if_pos rfl, e]; exact ⟨_, rfl, rfl, rfl⟩
  · grind [ValidMemFail, stepMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · (simp_all [findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, initMemFail, stepMemFail, runMemFail, NoDupPages, NoDupPtes, ValidMemFail, memFailWitnessTrace, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]; done)
  · grind [ValidMemFail, stepMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · grind [ValidMemFail, stepMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · grind [ValidMemFail, stepMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · grind [ValidMemFail, stepMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · grind [ValidMemFail, stepMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · grind [ValidMemFail, stepMemFail, findPage, updPage, hasPte, countPtesFor, removePtesFor, sigbusForPfn, countQuarantined, NoDupPages, NoDupPtes, findPage_mem, findPage_none, findPage_isNone, findPage_uniq, updPage_mem, updPage_same, updPage_other, updPage_memk, countQuarantined_updPage, countQuarantined_findPage_le, updPage_length, NoDupPages_updPage, removePtesFor_mem, countQuarantined_append, NoDupPages_append, NoDupPages_cat_pfn, findPage_gs, findPage_gn, hasPte_gx, removePtesFor_gm, removePtesFor_gi, hasPte_app_or, countPtesFor_app_add, countQuarantined_app_add, NoDupPages_ap_id, NoDupPages_updPage_id, countQuarantined_findPage_fle, updPage_yw, updPage_findPage_fs, updPage_findPage_fo, updPage_NoDupPages_yk, findPage_pk, NoDupPages_tail_sq, NoDupPages_dropLast_sq, NoDupPtes_tail_sq, NoDupPtes_dropLast_sq, NoDupPtes_removePtesFor_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
