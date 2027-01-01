/-
  AutoPrize (autoprize.org), problem linux-mm-memory-failure-hwpoison-soft-offline-safety
  Accepted 2026-12-31, proof id 61024, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPfn_mem (k : Nat) (l : List PfnEntry) (e : PfnEntry) (h : findPfn k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findPfn] | grind (splits := 20) [findPfn, Option.isSome]
theorem findPfn_none (k : Nat) (l : List PfnEntry) (h : findPfn k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findPfn] | grind (splits := 20) [findPfn, Option.isSome]
theorem findPfn_isNone (k : Nat) (l : List PfnEntry) (h : (findPfn k l).isSome = false) : findPfn k l = none := by
  induction l <;> first | grind [findPfn, Option.isSome] | grind (splits := 20) [findPfn, Option.isSome, Option.isSome]
theorem findPfn_uniq (l : List PfnEntry) (e : PfnEntry) (hn : NoDupPfns l) (h : e ∈ l) : findPfn e.pfn l = some e := by
  induction l <;> first | grind [findPfn, NoDupPfns] | grind (splits := 20) [findPfn, NoDupPfns, Option.isSome]
theorem updPfn_mem (k : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (x : PfnEntry) (h : x ∈ updPfn k fn l) : x ∈ l ∨ ∃ e, findPfn k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPfn, updPfn] | grind (splits := 20) [findPfn, updPfn, Option.isSome]
theorem updPfn_same (k : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (hf : ∀ e, (fn e).pfn = e.pfn) : findPfn k (updPfn k fn l) = (findPfn k l).map fn := by
  induction l <;> first | grind [findPfn, updPfn] | grind (splits := 20) [findPfn, updPfn, Option.isSome]
theorem updPfn_other (k j : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (hf : ∀ e, (fn e).pfn = e.pfn) (h : j ≠ k) : findPfn j (updPfn k fn l) = findPfn j l := by
  induction l <;> first | grind [findPfn, updPfn] | grind (splits := 20) [findPfn, updPfn, Option.isSome]
theorem updPfn_memk (k : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (x : PfnEntry) (hf : ∀ e, (fn e).pfn = e.pfn) (hn : NoDupPfns l) (h : x ∈ updPfn k fn l) : (x ∈ l ∧ x.pfn ≠ k) ∨ ∃ e, findPfn k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPfn, updPfn, NoDupPfns, updPfn_mem, findPfn_mem] | grind (splits := 20) [findPfn, updPfn, NoDupPfns, updPfn_mem, findPfn_mem, Option.isSome]
theorem sumMappedPtes_updPfn (k : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (e : PfnEntry) (h : findPfn k l = some e) : sumMappedPtes (updPfn k fn l) + (e.mappedPtes) = sumMappedPtes l + ((fn e).mappedPtes) := by
  induction l <;> first | grind [findPfn, updPfn, sumMappedPtes] | grind (splits := 20) [findPfn, updPfn, sumMappedPtes, Option.isSome]
theorem sumMappedPtes_findPfn_le (k : Nat) (l : List PfnEntry) (e : PfnEntry) (h : findPfn k l = some e) : (e.mappedPtes) ≤ sumMappedPtes l := by
  induction l <;> first | grind [findPfn, sumMappedPtes] | grind (splits := 20) [findPfn, sumMappedPtes, Option.isSome]
theorem updPfn_length (k : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) : (updPfn k fn l).length = l.length := by
  induction l <;> first | grind [updPfn] | grind (splits := 20) [updPfn, Option.isSome]
theorem NoDupPfns_updPfn (k : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (hf : ∀ e, (fn e).pfn = e.pfn) (h : NoDupPfns l) : NoDupPfns (updPfn k fn l) := by
  induction l <;> first | grind [updPfn, NoDupPfns, findPfn_mem, updPfn_mem] | grind (splits := 20) [updPfn, NoDupPfns, findPfn_mem, updPfn_mem, Option.isSome]
theorem sumMappedPtes_append (l m : List PfnEntry) : sumMappedPtes (l ++ m) = sumMappedPtes l + sumMappedPtes m := by
  induction l <;> first | grind [sumMappedPtes] | grind (splits := 20) [sumMappedPtes, Option.isSome]
theorem NoDupPfns_append (l : List PfnEntry) (a : PfnEntry) (h : NoDupPfns l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPfns (l ++ [a]) := by
  induction l <;> first | grind [NoDupPfns] | grind (splits := 20) [NoDupPfns, Option.isSome]
theorem NoDupPfns_cat_pfn (l m : List PfnEntry) : NoDupPfns (l ++ m) ↔ NoDupPfns l ∧ NoDupPfns m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pfn ≠ y.pfn := by
  induction l <;> first | grind [NoDupPfns] | grind (splits := 20) [NoDupPfns, Option.isSome]
theorem findPfn_gs (pfn : Nat) (l : List PfnEntry) (x : PfnEntry) (h : findPfn pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findPfn] | grind (splits := 20) [findPfn, Option.isSome]
theorem findPfn_gn (pfn : Nat) (l : List PfnEntry) (h : findPfn pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findPfn] | grind (splits := 20) [findPfn, Option.isSome]
theorem countPfnStatus_app_add (st : PfnStatus) (l m : List PfnEntry) : countPfnStatus st (l ++ m) = countPfnStatus st l + countPfnStatus st m := by
  induction l <;> first | grind [countPfnStatus] | grind (splits := 20) [countPfnStatus, Option.isSome]
theorem sumMappedPtes_app_add  (l m : List PfnEntry) : sumMappedPtes  (l ++ m) = sumMappedPtes  l + sumMappedPtes  m := by
  induction l <;> first | grind [sumMappedPtes] | grind (splits := 20) [sumMappedPtes, Option.isSome]
theorem countPfnStatus_updPfn (st : PfnStatus) (k : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (e : PfnEntry) (h : findPfn k l = some e) : countPfnStatus st (updPfn k fn l) + ((if e.status == st then 1 else 0)) = countPfnStatus st l + ((if (fn e).status == st then 1 else 0)) := by
  induction l <;> first | grind [findPfn, updPfn, countPfnStatus] | grind (splits := 20) [findPfn, updPfn, countPfnStatus, Option.isSome]
theorem countPfnStatus_findPfn_ge (st : PfnStatus) (k : Nat) (l : List PfnEntry) (e : PfnEntry) (h : findPfn k l = some e) : ((if e.status == st then 1 else 0)) ≤ countPfnStatus st l := by
  induction l <;> first | grind [findPfn, countPfnStatus] | grind (splits := 20) [findPfn, countPfnStatus, Option.isSome]
theorem NoDupPfns_n_hh (l : List PfnEntry) : (NoDupPfns l) ↔ (l.map (·.pfn)).Nodup := by
  induction l with
  | nil => simp [NoDupPfns]
  | cons a0 t ih => simp only [NoDupPfns, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupPfns_ap_id (a : PfnEntry) (l : List PfnEntry) (h : NoDupPfns l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupPfns (l ++ [a]) := by
  rw [NoDupPfns_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updPfn_pfn_s_hh (pfn : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (hf_fn : ∀ x, (fn x).pfn = x.pfn) : ((updPfn pfn fn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updPfn]
  | cons a0 t ih =>
    simp only [updPfn, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupPfns_updPfn_id (pfn : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) (hf_fn : ∀ x, (fn x).pfn = x.pfn) (h : NoDupPfns l) : NoDupPfns (updPfn pfn fn l) := by
  rw [NoDupPfns_n_hh] at h ⊢; exact h.sublist (updPfn_pfn_s_hh pfn fn l hf_fn)
theorem countPfnStatus_findPfn_fle (st : PfnStatus) (k0 : Nat) (l0 : List PfnEntry) (e0 : PfnEntry) (h : findPfn k0 l0 = some e0) : (if e0.status == st then 1 else 0) ≤ countPfnStatus st l0 := by
  induction l0 with
  | nil => simp [findPfn] at h
  | cons a0 t0 ih =>
    simp only [findPfn] at h; split at h
    · cases h; simp only [countPfnStatus]; omega
    · have := ih h; simp only [countPfnStatus]; omega
theorem sumMappedPtes_findPfn_fle  (k0 : Nat) (l0 : List PfnEntry) (e0 : PfnEntry) (h : findPfn k0 l0 = some e0) : e0.mappedPtes ≤ sumMappedPtes l0 := by
  induction l0 with
  | nil => simp [findPfn] at h
  | cons a0 t0 ih =>
    simp only [findPfn] at h; split at h
    · cases h; simp only [sumMappedPtes]; omega
    · have := ih h; simp only [sumMappedPtes]; omega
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
theorem NoDupPfns_PfnEntry_pfn_uq_hh (l : List PfnEntry) (hn : NoDupPfns l) (x y : PfnEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [NoDupPfns_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updPfn_yw (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (x : PfnEntry) (h : x ∈ updPfn pfn0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPfn] at h
  | cons a0 t ih => simp only [updPfn] at h; grind
theorem updPfn_yz_hh (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : updPfn pfn0 fn0 l = l := by
  induction l with
  | nil => simp [updPfn]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updPfn, *]
theorem updPfn_pfn_yk_hh (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : (l.map (·.pfn)).Nodup) (x : PfnEntry) (h : x ∈ updPfn pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updPfn] at h
  | cons a0 t ih => have hz := updPfn_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updPfn] at h; grind
theorem countPfnStatus_updPfn_ym_hh (st0 : PfnStatus) (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (e : PfnEntry) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countPfnStatus st0 (updPfn pfn0 fn0 l) + countPfnStatus st0 [e] = countPfnStatus st0 l + countPfnStatus st0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updPfn_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updPfn, countPfnStatus, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updPfn, countPfnStatus, c] at *; omega
theorem countPfnStatus_updPfn_NoDupPfns_yp_hh (st0 : PfnStatus) (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (e : PfnEntry) (hn : NoDupPfns l) (hm : e ∈ l) (hk : e.pfn = pfn0) : countPfnStatus st0 (updPfn pfn0 fn0 l) + countPfnStatus st0 [e] = countPfnStatus st0 l + countPfnStatus st0 [fn0 e] := by
  rw [NoDupPfns_n_hh] at hn; exact countPfnStatus_updPfn_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countPfnStatus_updPfn_NoDupPfns_yp_hh => countPfnStatus st0 (updPfn pfn0 fn0 l), e ∈ l
theorem sumMappedPtes_updPfn_ym_hh  (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (e : PfnEntry) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : sumMappedPtes  (updPfn pfn0 fn0 l) + sumMappedPtes  [e] = sumMappedPtes  l + sumMappedPtes  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updPfn_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updPfn, sumMappedPtes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updPfn, sumMappedPtes, c] at *; omega
theorem sumMappedPtes_updPfn_NoDupPfns_yp_hh  (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (e : PfnEntry) (hn : NoDupPfns l) (hm : e ∈ l) (hk : e.pfn = pfn0) : sumMappedPtes  (updPfn pfn0 fn0 l) + sumMappedPtes  [e] = sumMappedPtes  l + sumMappedPtes  [fn0 e] := by
  rw [NoDupPfns_n_hh] at hn; exact sumMappedPtes_updPfn_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumMappedPtes_updPfn_NoDupPfns_yp_hh => sumMappedPtes  (updPfn pfn0 fn0 l), e ∈ l
theorem updPfn_findPfn_fs (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (hf : ∀ y, (fn0 y).pfn = y.pfn) : findPfn pfn0 (updPfn pfn0 fn0 l) = (findPfn pfn0 l).map fn0 := by
  induction l with
  | nil => simp [updPfn, findPfn]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> simp [updPfn, findPfn, c, hf, ih]
theorem updPfn_findPfn_fo (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (j : Nat) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hj : j ≠ pfn0) : findPfn j (updPfn pfn0 fn0 l) = findPfn j l := by
  induction l with
  | nil => simp [updPfn, findPfn]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> by_cases c2 : a0.pfn = j <;> first | (simp [updPfn, findPfn, c, c2, hf, ih]; done) | (simp [updPfn, findPfn, c, c2, hf, ih] <;> simp_all; done) | grind [updPfn, findPfn]
theorem updPfn_NoDupPfns_yi_hh (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (y : PfnEntry) (hn : NoDupPfns l) (h : y ∈ l) : (y ∈ updPfn pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updPfn pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [NoDupPfns_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updPfn_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updPfn, c], c⟩
      · exact Or.inl ⟨by simp [updPfn, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updPfn, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updPfn, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updPfn, c, q.1], q.2⟩
grind_pattern updPfn_NoDupPfns_yi_hh => updPfn pfn0 fn0 l, y ∈ l
theorem updPfn_NoDupPfns_ye_hh (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (e x : PfnEntry) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPfns l) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updPfn pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupPfns_n_hh] at q
  rcases updPfn_pfn_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupPfns_PfnEntry_pfn_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updPfn_NoDupPfns_ye_hh => x ∈ updPfn pfn0 fn0 l, e ∈ l
theorem updPfn_NoDupPfns_yk (pfn0 : Nat) (fn0 : PfnEntry → PfnEntry) (l : List PfnEntry) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupPfns l) (x : PfnEntry) (h : x ∈ updPfn pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [NoDupPfns_n_hh] at hn; exact updPfn_pfn_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findPfn_pk_hh (pfn0 : Nat) (l : List PfnEntry) (e : PfnEntry) (h : findPfn pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findPfn] at h
  | cons a0 t ih => first | grind [findPfn] | (simp only [findPfn] at h; (repeat' split at h) <;> grind)
grind_pattern findPfn_pk_hh => findPfn pfn0 l, some e
theorem findPfn_pk (pfn0 : Nat) (l : List PfnEntry) (e : PfnEntry) (h : findPfn pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPfn] at h
  | cons a0 t ih => first | grind [findPfn] | (simp only [findPfn] at h; (repeat' split at h) <;> grind)
theorem countPfnStatus_ml_hh (st0 : PfnStatus) (l : List PfnEntry) (e : PfnEntry) (h : e ∈ l) : countPfnStatus st0 [e] ≤ countPfnStatus st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPfnStatus]; omega
                    · have := ih g; simp only [countPfnStatus] at *; omega
grind_pattern countPfnStatus_ml_hh => countPfnStatus st0 l, e ∈ l
theorem sumMappedPtes_ml_hh  (l : List PfnEntry) (e : PfnEntry) (h : e ∈ l) : sumMappedPtes  [e] ≤ sumMappedPtes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMappedPtes]; omega
                    · have := ih g; simp only [sumMappedPtes] at *; omega
grind_pattern sumMappedPtes_ml_hh => sumMappedPtes  l, e ∈ l
theorem NoDupPfns_pw_hh (l : List PfnEntry) : NoDupPfns l ↔ l.Pairwise (fun uu vv => uu.pfn ≠ vv.pfn) := by
  induction l with
  | nil => simp [NoDupPfns]
  | cons a t ih => first | (simp only [NoDupPfns, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupPfns]
    | cons c u =>
      simp only [NoDupPfns] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupPfns_sl_hh (l m : List PfnEntry) (h : m.Sublist l) (h2 : NoDupPfns l) : NoDupPfns m := by
  rw [NoDupPfns_pw_hh] at *; exact h2.sublist h
theorem NoDupPfns_tail_sq (l : List PfnEntry) (h : NoDupPfns l) : NoDupPfns l.tail := NoDupPfns_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupPfns_dropLast_sq (l : List PfnEntry) (h : NoDupPfns l) : NoDupPfns l.dropLast := NoDupPfns_sl_hh _ _ (List.dropLast_sublist _) h
--auto
def A (st : PfnStatus) (b : PfnEntry) : Nat := if b.status == st then 1 else 0
def P (m : Nat) (p : PfnEntry) : Prop := p.pfn < m ∧ (p.status ≠ .inUse → p.mappedPtes = 0) ∧ (p.status = .inUse → 0 < p.mappedPtes)
theorem bq (a b : PfnStatus) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def cn (g : PfnEntry → Nat) : List PfnEntry → Nat | [] => 0 | b :: r => g b + cn g r
theorem fnone (i : Nat) (l : List PfnEntry) (h : findPfn i l = none) : ∀ x ∈ l, x.pfn ≠ i := by
  induction l with
  | nil => intro x m; cases m
  | cons a r ih => simp only [findPfn] at h; split at h
                   · cases h
                   · rename_i z; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; intro e; exact z (by simp [e])
                     · exact ih h x m
theorem fm (i : Nat) (l : List PfnEntry) (p : PfnEntry) (h : findPfn i l = some p) : p ∈ l ∧ p.pfn = i := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findPfn] at h; split at h
                   · rename_i z; cases h; exact ⟨by simp, by simpa using z⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem mf (l : List PfnEntry) (h : NoDupPfns l) (p : PfnEntry) (m : p ∈ l) : findPfn p.pfn l = some p := by
  induction l with
  | nil => cases m
  | cons a r ih => simp only [findPfn]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by have := h.1 p m; simp only [beq_iff_eq]; intro e; first | exact this e | exact this e.symm)]; exact ih h.2 m
theorem up (i : Nat) (fn : PfnEntry → PfnEntry) (g : PfnEntry → Nat) (l : List PfnEntry) (p : PfnEntry) (h : findPfn i l = some p) : cn g (updPfn i fn l) + g p = cn g l + g (fn p) ∧ g p ≤ cn g l := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findPfn] at h; simp only [updPfn]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [cn]; omega
                   · rename_i z; rw [if_neg z]; have := ih h; simp only [cn]; omega
theorem pr (i : Nat) (fn : PfnEntry → PfnEntry) (P : PfnEntry → Prop) (l : List PfnEntry) (p : PfnEntry) (h : findPfn i l = some p) (a : ∀ x ∈ l, P x) (q : P (fn p)) : ∀ x ∈ updPfn i fn l, P x := by
  induction l with
  | nil => cases h
  | cons c r ih => simp only [findPfn] at h; simp only [updPfn]; split at h
                   · rename_i z; cases h; rw [if_pos z]; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact q
                     · exact a x (List.mem_cons_of_mem _ m)
                   · rename_i z; rw [if_neg z]; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact a c (by simp)
                     · exact ih h (fun x m => a x (List.mem_cons_of_mem _ m)) x m
theorem mi (i : Nat) (fn : PfnEntry → PfnEntry) (hi : ∀ x, (fn x).pfn = x.pfn) (l : List PfnEntry) : ∀ x ∈ updPfn i fn l, ∃ y ∈ l, y.pfn = x.pfn ∧ (x = y ∨ (y.pfn = i ∧ x = fn y)) := by
  induction l with
  | nil => intro x m; cases m
  | cons c r ih => simp only [updPfn]; split
                   · rename_i z; intro x m; rcases List.mem_cons.1 m with m | m
                     · exact ⟨c, by simp, by rw [m, hi], Or.inr ⟨by simpa using z, m⟩⟩
                     · exact ⟨x, List.mem_cons_of_mem _ m, rfl, Or.inl rfl⟩
                   · intro x m; rcases List.mem_cons.1 m with m | m
                     · exact ⟨c, by simp, by rw [m], Or.inl m⟩
                     · obtain ⟨y, a, e⟩ := ih x m; exact ⟨y, List.mem_cons_of_mem _ a, e⟩
theorem ndu (i : Nat) (fn : PfnEntry → PfnEntry) (hi : ∀ x, (fn x).pfn = x.pfn) (l : List PfnEntry) (h : NoDupPfns l) : NoDupPfns (updPfn i fn l) := by
  induction l with
  | nil => trivial
  | cons c r ih => simp only [updPfn]; split
                   · exact ⟨fun x m => by rw [hi]; exact h.1 x m, h.2⟩
                   · refine ⟨fun x m => ?_, ih h.2⟩; obtain ⟨y, a, e, _⟩ := mi i fn hi r x m; rw [← e]; exact h.1 y a
theorem fo (i j : Nat) (n : j ≠ i) (fn : PfnEntry → PfnEntry) (hi : ∀ x, (fn x).pfn = x.pfn) (l : List PfnEntry) : findPfn j (updPfn i fn l) = findPfn j l := by
  induction l with
  | nil => rfl
  | cons c r ih => simp only [updPfn]; split
                   · rename_i z; have z : c.pfn = i := by simpa using z
                     simp only [findPfn, hi]; rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by simp only [beq_iff_eq]; omega)]
                   · simp only [findPfn, ih]
theorem lu (i : Nat) (fn : PfnEntry → PfnEntry) (l : List PfnEntry) : (updPfn i fn l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c r ih => simp only [updPfn]; split
                   · rfl
                   · simp only [List.length_cons, ih]
def C (l : List PfnEntry) (w : Nat) (n0 n1 n2 n3 n4 : Nat) : Prop := NoDupPfns l ∧ (∀ x ∈ l, P w x) ∧ n0 = cn (A .free) l ∧ n1 = cn (A .inUse) l ∧ n2 = cn (A .softOfflined) l ∧ n3 = cn (A .hwPoisoned) l ∧ n4 = cn (fun x => x.mappedPtes) l
theorem U {l : List PfnEntry} {w : Nat} {n0 n1 n2 n3 n4 m0 m1 m2 m3 m4 : Nat} {i : Nat} {fn : PfnEntry → PfnEntry} {p : PfnEntry} (h : C l w n0 n1 n2 n3 n4) (e : findPfn i l = some p) (hi : ∀ x, (fn x).pfn = x.pfn) (q : P w (fn p)) (c0 : m0 + (A .free) p = n0 + (A .free) (fn p)) (c1 : m1 + (A .inUse) p = n1 + (A .inUse) (fn p)) (c2 : m2 + (A .softOfflined) p = n2 + (A .softOfflined) (fn p)) (c3 : m3 + (A .hwPoisoned) p = n3 + (A .hwPoisoned) (fn p)) (c4 : m4 + (p.mappedPtes) = n4 + ((fn p).mappedPtes)) : C (updPfn i fn l) w m0 m1 m2 m3 m4 := by
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := h
  refine ⟨ndu _ _ hi _ a, pr _ _ _ _ _ e b q, ?_, ?_, ?_, ?_, ?_⟩
  · have := (up i fn (A .free) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (A .inUse) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (A .softOfflined) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (A .hwPoisoned) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (fun x => x.mappedPtes) l p e).1; try dsimp only at this
    omega
theorem K {l : List PfnEntry} {w : Nat} {n0 n1 n2 n3 n4 : Nat} {i : Nat} {p : PfnEntry} (h : C l w n0 n1 n2 n3 n4) (e : findPfn i l = some p) : P w p ∧ (A .free) p ≤ n0 ∧ (A .inUse) p ≤ n1 ∧ (A .softOfflined) p ≤ n2 ∧ (A .hwPoisoned) p ≤ n3 ∧ (p.mappedPtes) ≤ n4 := by
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := h
  exact ⟨b p (fm _ _ _ e).1, by rw [h0]; exact (up i id (A .free) l p e).2, by rw [h1]; exact (up i id (A .inUse) l p e).2, by rw [h2]; exact (up i id (A .softOfflined) l p e).2, by rw [h3]; exact (up i id (A .hwPoisoned) l p e).2, by rw [h4]; exact (up i id (fun x => x.mappedPtes) l p e).2⟩
theorem N {l : List PfnEntry} {w w1 : Nat} {n0 n1 n2 n3 n4 m0 m1 m2 m3 m4 : Nat} {p : PfnEntry} (h : C l w n0 n1 n2 n3 n4) (e : ∀ x ∈ l, x.pfn ≠ p.pfn) (mo : ∀ x, P w x → P w1 x) (q : P w1 p) (c0 : m0 = n0 + (A .free) p) (c1 : m1 = n1 + (A .inUse) p) (c2 : m2 = n2 + (A .softOfflined) p) (c3 : m3 = n3 + (A .hwPoisoned) p) (c4 : m4 = n4 + (p.mappedPtes)) : C (p :: l) w1 m0 m1 m2 m3 m4 := by
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := h
  refine ⟨⟨fun x m => (e x m).symm, a⟩, fun x m => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 m with m | m
    · rw [m]; exact q
    · exact mo x (b x m)
  · simp only [cn]; omega
  · simp only [cn]; omega
  · simp only [cn]; omega
  · simp only [cn]; omega
  · simp only [cn]; omega
theorem e0 (l : List PfnEntry) : countPfnStatus .free l = cn (A .free) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countPfnStatus, cn, ih] <;> rfl
theorem e1 (l : List PfnEntry) : countPfnStatus .inUse l = cn (A .inUse) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countPfnStatus, cn, ih] <;> rfl
theorem e2 (l : List PfnEntry) : countPfnStatus .softOfflined l = cn (A .softOfflined) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countPfnStatus, cn, ih] <;> rfl
theorem e3 (l : List PfnEntry) : countPfnStatus .hwPoisoned l = cn (A .hwPoisoned) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countPfnStatus, cn, ih] <;> rfl
theorem e4 (l : List PfnEntry) : sumMappedPtes l = cn (fun x => x.mappedPtes) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumMappedPtes, cn, ih] <;> rfl
theorem len (l : List PfnEntry) : cn (A .free) l + cn (A .inUse) l + cn (A .softOfflined) l + cn (A .hwPoisoned) l = l.length := by
  induction l with
  | nil => rfl
  | cons p r ih =>
    have : A .free p + A .inUse p + A .softOfflined p + A .hwPoisoned p = 1 := by simp only [A]; cases p.status <;> rfl
    simp only [cn, List.length_cons]; omega
theorem vk (s : MemFailState) : ValidMemFail s ↔ C s.pages s.nextPfn s.freeCount s.inUseCount s.softOfflinedCount s.hwPoisonedCount s.totalMappedPtes := by
  simp only [ValidMemFail, e0, e1, e2, e3, e4]; constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h8⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, by have := len s.pages; omega, h8⟩
theorem step_ok (s : MemFailState) (o : MemFailOp) (h0 : ValidMemFail s) : ValidMemFail (stepMemFail s o) := by
  have c0 := (vk _).1 h0
  cases o with
  | addPfn u => exact (vk _).2 (N c0 (fun x m => Nat.ne_of_lt (c0.2.1 x m).1) (fun x h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩) ⟨Nat.lt_succ_self _, fun _ => rfl, fun e => (by cases e)⟩ rfl rfl rfl rfl rfl)
  | allocPfn i t =>
    simp only [stepMemFail]; split
    · exact h0
    · rename_i y; simp at y; rcases e : findPfn i s.pages with _ | p
      · exact h0
      · have k := K c0 e; have q := k.1; dsimp only; cases z : p.status
        case free =>
          have q1 := q.2.1 (by rw [z]; intro e; cases e)
          refine (vk _).2 (U (fn := fun x => { x with status := .inUse, mappedPtes := t }) c0 e (fun _ => rfl) ⟨q.1, fun e => absurd rfl e, fun _ => Nat.pos_of_ne_zero y⟩ ?_ ?_ ?_ ?_ ?_) <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
        all_goals exact h0
  | freePfn i =>
    simp only [stepMemFail]; rcases e : findPfn i s.pages with _ | p
    · exact h0
    · have k := K c0 e; have q := k.1; have k5 := k.2.2.2.2.2; dsimp only at k5 ⊢; cases z : p.status
      case inUse => refine (vk _).2 (U (fn := fun x => { x with status := .free, mappedPtes := 0 }) c0 e (fun _ => rfl) ⟨q.1, fun _ => rfl, fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_) <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
      all_goals exact h0
  | hardMemoryFailure i =>
    simp only [stepMemFail]; rcases e : findPfn i s.pages with _ | p
    · exact h0
    · have k := K c0 e; have q := k.1; have k5 := k.2.2.2.2.2; dsimp only at k5 ⊢; cases z : p.status
      case hwPoisoned => exact h0
      all_goals refine (vk _).2 (U (fn := fun x => { x with status := .hwPoisoned, mappedPtes := 0 }) c0 e (fun _ => rfl) ⟨q.1, fun _ => rfl, fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_) <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
  | softOffline i j =>
    simp only [stepMemFail]; rcases e : findPfn i s.pages with _ | p
    · exact h0
    · have k := K c0 e; have q := k.1; have k5 := k.2.2.2.2.2; dsimp only at k5 ⊢; cases z : p.status
      case free =>
        have q1 := q.2.1 (by rw [z]; intro e; cases e)
        refine (vk _).2 (U (fn := fun x => { x with status := .softOfflined, mappedPtes := 0 }) c0 e (fun _ => rfl) ⟨q.1, fun _ => rfl, fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_) <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
      case inUse =>
        show ValidMemFail (if (i == j) = true then _ else _); split
        · exact h0
        · rename_i y; simp at y; rcases e2 : findPfn j s.pages with _ | d
          · exact h0
          · have k' := K c0 e2; have q' := k'.1; dsimp only; cases x : d.status
            case free =>
              have q1 := q'.2.1 (by rw [x]; intro e; cases e); have q2 := q.2.2 z
              have c1 : C (updPfn i (fun x => { x with status := .softOfflined, mappedPtes := 0 }) s.pages) s.nextPfn s.freeCount (s.inUseCount - 1) (s.softOfflinedCount + 1) s.hwPoisonedCount (s.totalMappedPtes - p.mappedPtes) := by
                refine U c0 e (fun _ => rfl) ⟨q.1, fun _ => rfl, fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
              have e3 : findPfn j (updPfn i (fun x => { x with status := .softOfflined, mappedPtes := 0 }) s.pages) = some d := (fo i j (fun e => y e.symm) (fun x => { x with status := .softOfflined, mappedPtes := 0 }) (fun _ => rfl) _).trans e2
              have k'' := K c1 e3
              have a1 : A .free d = 1 := by simp [A, bq, x]
              have a2 : A .inUse d = 0 := by simp [A, bq, x]
              have a3 : A .softOfflined d = 0 := by simp [A, bq, x]
              have a4 : A .hwPoisoned d = 0 := by simp [A, bq, x]
              have b2 : A .inUse p = 1 := by simp [A, bq, z]
              refine (vk _).2 (U (fn := fun x => { x with status := .inUse, mappedPtes := p.mappedPtes }) c1 e3 (fun _ => rfl) ⟨q'.1, fun e => absurd rfl e, fun _ => q2⟩ ?_ ?_ ?_ ?_ ?_)
              · show s.freeCount - 1 + A .free d = s.freeCount + 0; omega
              · show s.inUseCount + A .inUse d = s.inUseCount - 1 + 1; omega
              · show s.softOfflinedCount + 1 + A .softOfflined d = s.softOfflinedCount + 1 + 0; omega
              · show s.hwPoisonedCount + A .hwPoisoned d = s.hwPoisonedCount + 0; omega
              · show s.totalMappedPtes + d.mappedPtes = s.totalMappedPtes - p.mappedPtes + p.mappedPtes; omega
            all_goals exact h0
      all_goals exact h0
  | unpoisonMemory i =>
    simp only [stepMemFail]; rcases e : findPfn i s.pages with _ | p
    · exact h0
    · have k := K c0 e; have q := k.1; dsimp only; cases z : p.status <;> cases x : p.unpoisonable <;> first | exact h0 | skip
      all_goals
        have q1 := q.2.1 (by rw [z]; intro e; cases e)
        refine (vk _).2 (U (fn := fun x => { x with status := .free, mappedPtes := 0 }) c0 e (fun _ => rfl) ⟨q.1, fun _ => rfl, fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_) <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
theorem ini : ValidMemFail initMemFail := (vk _).2 ⟨trivial, fun x m => (by cases m), rfl, rfl, rfl, rfl, rfl⟩
--nohint A
--nohint P
--nohint bq
--nohint cn
--nohint fnone
--nohint fm
--nohint mf
--nohint up
--nohint pr
--nohint mi
--nohint ndu
--nohint fo
--nohint lu
--nohint C
--nohint U
--nohint K
--nohint N
--nohint e0
--nohint e1
--nohint e2
--nohint e3
--nohint e4
--nohint len
--nohint vk
--nohint ini



theorem run_ok (ops : List MemFailOp) : ∀ s, ValidMemFail s → ValidMemFail (runMemFail s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMemFail (initMemFail ) := by
  first | (simp [ValidMemFail, initMemFail, findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done) | grind [ValidMemFail, initMemFail, findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq] | (simp [ValidMemFail, initMemFail, findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; omega)
theorem reach_ok  (ops : List MemFailOp) : ValidMemFail (runMemFail (initMemFail ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMemFail (initMemFail ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · grind [ValidMemFail, stepMemFail, findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]
  · grind [ValidMemFail, stepMemFail, findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]
  · (simp_all [findPfn, updPfn, countPfnStatus, sumMappedPtes, initMemFail, stepMemFail, runMemFail, NoDupPfns, ValidMemFail, memFailWitnessTrace, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPfn, updPfn, countPfnStatus, sumMappedPtes, initMemFail, stepMemFail, runMemFail, NoDupPfns, ValidMemFail, memFailWitnessTrace, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPfn, updPfn, countPfnStatus, sumMappedPtes, initMemFail, stepMemFail, runMemFail, NoDupPfns, ValidMemFail, memFailWitnessTrace, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPfn, updPfn, countPfnStatus, sumMappedPtes, initMemFail, stepMemFail, runMemFail, NoDupPfns, ValidMemFail, memFailWitnessTrace, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPfn, updPfn, countPfnStatus, sumMappedPtes, initMemFail, stepMemFail, runMemFail, NoDupPfns, ValidMemFail, memFailWitnessTrace, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (simp_all [findPfn, updPfn, countPfnStatus, sumMappedPtes, initMemFail, stepMemFail, runMemFail, NoDupPfns, ValidMemFail, memFailWitnessTrace, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | rfl | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | rfl | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | rfl | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | rfl | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMemFail]) <;> (repeat' split) <;> first | rfl | grind [findPfn, updPfn, countPfnStatus, sumMappedPtes, NoDupPfns, findPfn_mem, findPfn_none, findPfn_isNone, findPfn_uniq, updPfn_mem, updPfn_same, updPfn_other, updPfn_memk, sumMappedPtes_updPfn, sumMappedPtes_findPfn_le, updPfn_length, NoDupPfns_updPfn, sumMappedPtes_append, NoDupPfns_append, NoDupPfns_cat_pfn, findPfn_gs, findPfn_gn, countPfnStatus_app_add, sumMappedPtes_app_add, countPfnStatus_updPfn, countPfnStatus_findPfn_ge, NoDupPfns_ap_id, NoDupPfns_updPfn_id, countPfnStatus_findPfn_fle, sumMappedPtes_findPfn_fle, updPfn_yw, updPfn_findPfn_fs, updPfn_findPfn_fo, updPfn_NoDupPfns_yk, findPfn_pk, NoDupPfns_tail_sq, NoDupPfns_dropLast_sq]))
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
