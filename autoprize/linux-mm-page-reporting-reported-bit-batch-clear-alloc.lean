/-
  AutoPrize (autoprize.org), problem linux-mm-page-reporting-reported-bit-batch-clear-alloc
  Accepted 2026-12-31, proof id 60068, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBlock_mem (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem findBlock_none (k : Nat) (l : List PageBlock) (h : findBlock k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem findBlock_isNone (k : Nat) (l : List PageBlock) (h : (findBlock k l).isSome = false) : findBlock k l = none := by
  induction l <;> first | grind [findBlock, Option.isSome] | grind (splits := 20) [findBlock, Option.isSome, Option.isSome]
theorem findBlock_uniq (l : List PageBlock) (e : PageBlock) (hn : NoDupBlocks l) (h : e ∈ l) : findBlock e.pfn l = some e := by
  induction l <;> first | grind [findBlock, NoDupBlocks] | grind (splits := 20) [findBlock, NoDupBlocks, Option.isSome]
theorem updBlock_mem (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (h : x ∈ updBlock k fn l) : x ∈ l ∨ ∃ e, findBlock k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBlock, updBlock] | grind (splits := 20) [findBlock, updBlock, Option.isSome]
theorem updBlock_same (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ e, (fn e).pfn = e.pfn) : findBlock k (updBlock k fn l) = (findBlock k l).map fn := by
  induction l <;> first | grind [findBlock, updBlock] | grind (splits := 20) [findBlock, updBlock, Option.isSome]
theorem updBlock_other (k j : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ e, (fn e).pfn = e.pfn) (h : j ≠ k) : findBlock j (updBlock k fn l) = findBlock j l := by
  induction l <;> first | grind [findBlock, updBlock] | grind (splits := 20) [findBlock, updBlock, Option.isSome]
theorem updBlock_memk (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (hf : ∀ e, (fn e).pfn = e.pfn) (hn : NoDupBlocks l) (h : x ∈ updBlock k fn l) : (x ∈ l ∧ x.pfn ≠ k) ∨ ∃ e, findBlock k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBlock, updBlock, NoDupBlocks, updBlock_mem, findBlock_mem] | grind (splits := 20) [findBlock, updBlock, NoDupBlocks, updBlock_mem, findBlock_mem, Option.isSome]
theorem countReported_updBlock (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : countReported (updBlock k fn l) + ((if e.reported then 1 else 0)) = countReported l + ((if (fn e).reported then 1 else 0)) := by
  induction l <;> first | grind [findBlock, updBlock, countReported] | grind (splits := 20) [findBlock, updBlock, countReported, Option.isSome]
theorem countIsolated_updBlock (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : countIsolated (updBlock k fn l) + ((if e.status == .isolated then 1 else 0)) = countIsolated l + ((if (fn e).status == .isolated then 1 else 0)) := by
  induction l <;> first | grind [findBlock, updBlock, countIsolated] | grind (splits := 20) [findBlock, updBlock, countIsolated, Option.isSome]
theorem countReported_findBlock_le (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : ((if e.reported then 1 else 0)) ≤ countReported l := by
  induction l <;> first | grind [findBlock, countReported] | grind (splits := 20) [findBlock, countReported, Option.isSome]
theorem countIsolated_findBlock_le (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : ((if e.status == .isolated then 1 else 0)) ≤ countIsolated l := by
  induction l <;> first | grind [findBlock, countIsolated] | grind (splits := 20) [findBlock, countIsolated, Option.isSome]
theorem updBlock_length (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) : (updBlock k fn l).length = l.length := by
  induction l <;> first | grind [updBlock] | grind (splits := 20) [updBlock, Option.isSome]
theorem NoDupBlocks_updBlock (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ e, (fn e).pfn = e.pfn) (h : NoDupBlocks l) : NoDupBlocks (updBlock k fn l) := by
  induction l <;> first | grind [updBlock, NoDupBlocks, findBlock_mem, updBlock_mem] | grind (splits := 20) [updBlock, NoDupBlocks, findBlock_mem, updBlock_mem, Option.isSome]
theorem countReported_append (l m : List PageBlock) : countReported (l ++ m) = countReported l + countReported m := by
  induction l <;> first | grind [countReported] | grind (splits := 20) [countReported, Option.isSome]
theorem countIsolated_append (l m : List PageBlock) : countIsolated (l ++ m) = countIsolated l + countIsolated m := by
  induction l <;> first | grind [countIsolated] | grind (splits := 20) [countIsolated, Option.isSome]
theorem NoDupBlocks_append (l : List PageBlock) (a : PageBlock) (h : NoDupBlocks l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupBlocks (l ++ [a]) := by
  induction l <;> first | grind [NoDupBlocks] | grind (splits := 20) [NoDupBlocks, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem markIsolatedReported_len_le  (l : List PageBlock) : (markIsolatedReported  l).length ≤ l.length := by
  induction l <;> first | grind [markIsolatedReported] | grind (splits := 20) [markIsolatedReported, Option.isSome]
theorem markIsolatedReported_len_eq  (l : List PageBlock) : (markIsolatedReported  l).length = l.length := by
  induction l <;> first | grind [markIsolatedReported] | grind (splits := 20) [markIsolatedReported, Option.isSome]
theorem countIsolated_markIsolatedReported_le  (l : List PageBlock) : countIsolated (markIsolatedReported  l) ≤ countIsolated l := by
  induction l <;> first | grind [markIsolatedReported, countIsolated] | grind (splits := 20) [markIsolatedReported, countIsolated, Option.isSome]
theorem markIsolatedReported_key  (l : List PageBlock) (x : PageBlock) (h : x ∈ markIsolatedReported  l) : ∃ y ∈ l, y.pfn = x.pfn := by
  induction l <;> first | grind [markIsolatedReported] | grind (splits := 20) [markIsolatedReported, Option.isSome]
theorem NoDupBlocks_markIsolatedReported_p  (l : List PageBlock) (h : NoDupBlocks l) : NoDupBlocks (markIsolatedReported  l) := by
  induction l <;> first | grind [markIsolatedReported, NoDupBlocks, markIsolatedReported_key] | grind (splits := 20) [markIsolatedReported, NoDupBlocks, markIsolatedReported_key, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupBlocks_cat_pfn (l m : List PageBlock) : NoDupBlocks (l ++ m) ↔ NoDupBlocks l ∧ NoDupBlocks m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pfn ≠ y.pfn := by
  induction l <;> first | grind [NoDupBlocks] | grind (splits := 20) [NoDupBlocks, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findBlock_gs (pfn : Nat) (l : List PageBlock) (x : PageBlock) (h : findBlock pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem findBlock_gn (pfn : Nat) (l : List PageBlock) (h : findBlock pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem countReported_app_add  (l m : List PageBlock) : countReported  (l ++ m) = countReported  l + countReported  m := by
  induction l <;> first | grind [countReported] | grind (splits := 20) [countReported, Option.isSome]
theorem countIsolated_app_add  (l m : List PageBlock) : countIsolated  (l ++ m) = countIsolated  l + countIsolated  m := by
  induction l <;> first | grind [countIsolated] | grind (splits := 20) [countIsolated, Option.isSome]
theorem NoDupBlocks_n_hh (l : List PageBlock) : (NoDupBlocks l) ↔ (l.map (·.pfn)).Nodup := by
  induction l with
  | nil => simp [NoDupBlocks]
  | cons a0 t ih => simp only [NoDupBlocks, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupBlocks_ap_id (a : PageBlock) (l : List PageBlock) (h : NoDupBlocks l) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupBlocks (l ++ [a]) := by
  rw [NoDupBlocks_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updBlock_pfn_s_hh (pfn : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf_fn : ∀ x, (fn x).pfn = x.pfn) : ((updBlock pfn fn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updBlock]
  | cons a0 t ih =>
    simp only [updBlock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupBlocks_updBlock_id (pfn : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf_fn : ∀ x, (fn x).pfn = x.pfn) (h : NoDupBlocks l) : NoDupBlocks (updBlock pfn fn l) := by
  rw [NoDupBlocks_n_hh] at h ⊢; exact h.sublist (updBlock_pfn_s_hh pfn fn l hf_fn)
theorem markIsolatedReported_pfn_s_hh  (l : List PageBlock) : ((markIsolatedReported l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [markIsolatedReported]
  | cons a0 t ih =>
    simp only [markIsolatedReported, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupBlocks_markIsolatedReported_id  (l : List PageBlock) (h : NoDupBlocks l) : NoDupBlocks (markIsolatedReported l) := by
  rw [NoDupBlocks_n_hh] at h ⊢; exact h.sublist (markIsolatedReported_pfn_s_hh  l)
theorem countReported_findBlock_fle  (k0 : Nat) (l0 : List PageBlock) (e0 : PageBlock) (h : findBlock k0 l0 = some e0) : (if e0.reported then 1 else 0) ≤ countReported l0 := by
  induction l0 with
  | nil => simp [findBlock] at h
  | cons a0 t0 ih =>
    simp only [findBlock] at h; split at h
    · cases h; simp only [countReported]; omega
    · have := ih h; simp only [countReported]; omega
theorem countIsolated_findBlock_fle  (k0 : Nat) (l0 : List PageBlock) (e0 : PageBlock) (h : findBlock k0 l0 = some e0) : (if e0.status == .isolated then 1 else 0) ≤ countIsolated l0 := by
  induction l0 with
  | nil => simp [findBlock] at h
  | cons a0 t0 ih =>
    simp only [findBlock] at h; split at h
    · cases h; simp only [countIsolated]; omega
    · have := ih h; simp only [countIsolated]; omega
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
theorem NoDupBlocks_PageBlock_pfn_uq_hh (l : List PageBlock) (hn : NoDupBlocks l) (x y : PageBlock) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [NoDupBlocks_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PageBlock_pfn_uq_hh (l : List PageBlock) (hn : NoDupNat (l.map (·.pfn))) (x y : PageBlock) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PageBlock_pfn_ax_hh (l : List PageBlock) (a : PageBlock) (hn : NoDupNat (l.map (·.pfn))) (h : ∀ y ∈ l, y.pfn ≠ a.pfn) : NoDupNat ((l ++ [a]).map (·.pfn)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updBlock_yw (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (h : x ∈ updBlock pfn0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBlock] at h
  | cons a0 t ih => simp only [updBlock] at h; grind
theorem updBlock_yz_hh (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : updBlock pfn0 fn0 l = l := by
  induction l with
  | nil => simp [updBlock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updBlock, *]
theorem updBlock_pfn_yk_hh (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : (l.map (·.pfn)).Nodup) (x : PageBlock) (h : x ∈ updBlock pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBlock] at h
  | cons a0 t ih => have hz := updBlock_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updBlock] at h; grind
theorem countReported_updBlock_ym_hh  (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countReported  (updBlock pfn0 fn0 l) + countReported  [e] = countReported  l + countReported  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBlock_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlock, countReported, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlock, countReported, c] at *; omega
theorem countReported_updBlock_NoDupBlocks_yp_hh  (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupBlocks l) (hm : e ∈ l) (hk : e.pfn = pfn0) : countReported  (updBlock pfn0 fn0 l) + countReported  [e] = countReported  l + countReported  [fn0 e] := by
  rw [NoDupBlocks_n_hh] at hn; exact countReported_updBlock_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countReported_updBlock_NoDupBlocks_yp_hh => countReported  (updBlock pfn0 fn0 l), e ∈ l
theorem countReported_updBlock_NoDupNat_yp_hh  (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupNat (l.map (·.pfn))) (hm : e ∈ l) (hk : e.pfn = pfn0) : countReported  (updBlock pfn0 fn0 l) + countReported  [e] = countReported  l + countReported  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countReported_updBlock_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countReported_updBlock_NoDupNat_yp_hh => countReported  (updBlock pfn0 fn0 l), e ∈ l
theorem countIsolated_updBlock_ym_hh  (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : countIsolated  (updBlock pfn0 fn0 l) + countIsolated  [e] = countIsolated  l + countIsolated  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBlock_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlock, countIsolated, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlock, countIsolated, c] at *; omega
theorem countIsolated_updBlock_NoDupBlocks_yp_hh  (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupBlocks l) (hm : e ∈ l) (hk : e.pfn = pfn0) : countIsolated  (updBlock pfn0 fn0 l) + countIsolated  [e] = countIsolated  l + countIsolated  [fn0 e] := by
  rw [NoDupBlocks_n_hh] at hn; exact countIsolated_updBlock_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countIsolated_updBlock_NoDupBlocks_yp_hh => countIsolated  (updBlock pfn0 fn0 l), e ∈ l
theorem countIsolated_updBlock_NoDupNat_yp_hh  (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupNat (l.map (·.pfn))) (hm : e ∈ l) (hk : e.pfn = pfn0) : countIsolated  (updBlock pfn0 fn0 l) + countIsolated  [e] = countIsolated  l + countIsolated  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countIsolated_updBlock_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countIsolated_updBlock_NoDupNat_yp_hh => countIsolated  (updBlock pfn0 fn0 l), e ∈ l
theorem updBlock_findBlock_fs (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).pfn = y.pfn) : findBlock pfn0 (updBlock pfn0 fn0 l) = (findBlock pfn0 l).map fn0 := by
  induction l with
  | nil => simp [updBlock, findBlock]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> simp [updBlock, findBlock, c, hf, ih]
theorem updBlock_findBlock_fo (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (j : Nat) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hj : j ≠ pfn0) : findBlock j (updBlock pfn0 fn0 l) = findBlock j l := by
  induction l with
  | nil => simp [updBlock, findBlock]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> by_cases c2 : a0.pfn = j <;> first | (simp [updBlock, findBlock, c, c2, hf, ih]; done) | (simp [updBlock, findBlock, c, c2, hf, ih] <;> simp_all; done) | grind [updBlock, findBlock]
theorem updBlock_NoDupBlocks_yi_hh (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (y : PageBlock) (hn : NoDupBlocks l) (h : y ∈ l) : (y ∈ updBlock pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updBlock pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [NoDupBlocks_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updBlock_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updBlock, c], c⟩
      · exact Or.inl ⟨by simp [updBlock, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updBlock, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updBlock, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updBlock, c, q.1], q.2⟩
grind_pattern updBlock_NoDupBlocks_yi_hh => updBlock pfn0 fn0 l, y ∈ l
theorem updBlock_NoDupNat_yi_hh (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (y : PageBlock) (hn : NoDupNat (l.map (·.pfn))) (h : y ∈ l) : (y ∈ updBlock pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updBlock pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updBlock_yz_hh pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updBlock, c], c⟩
      · exact Or.inl ⟨by simp [updBlock, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updBlock, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updBlock, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updBlock, c, q.1], q.2⟩
grind_pattern updBlock_NoDupNat_yi_hh => updBlock pfn0 fn0 l, y ∈ l
theorem updBlock_NoDupBlocks_ye_hh (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e x : PageBlock) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupBlocks l) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updBlock pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupBlocks_n_hh] at q
  rcases updBlock_pfn_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupBlocks_PageBlock_pfn_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updBlock_NoDupBlocks_ye_hh => x ∈ updBlock pfn0 fn0 l, e ∈ l
theorem updBlock_NoDupNat_ye_hh (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e x : PageBlock) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupNat (l.map (·.pfn))) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updBlock pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updBlock_pfn_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_PageBlock_pfn_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updBlock_NoDupNat_ye_hh => x ∈ updBlock pfn0 fn0 l, e ∈ l
theorem updBlock_NoDupBlocks_yk (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupBlocks l) (x : PageBlock) (h : x ∈ updBlock pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [NoDupBlocks_n_hh] at hn; exact updBlock_pfn_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updBlock_NoDupNat_yk (pfn0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupNat (l.map (·.pfn))) (x : PageBlock) (h : x ∈ updBlock pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updBlock_pfn_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findBlock_pk_hh (pfn0 : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findBlock] at h
  | cons a0 t ih => first | grind [findBlock] | (simp only [findBlock] at h; (repeat' split at h) <;> grind)
grind_pattern findBlock_pk_hh => findBlock pfn0 l, some e
theorem findBlock_pk (pfn0 : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBlock] at h
  | cons a0 t ih => first | grind [findBlock] | (simp only [findBlock] at h; (repeat' split at h) <;> grind)
theorem countReported_ml_hh  (l : List PageBlock) (e : PageBlock) (h : e ∈ l) : countReported  [e] ≤ countReported  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countReported]; omega
                    · have := ih g; simp only [countReported] at *; omega
grind_pattern countReported_ml_hh => countReported  l, e ∈ l
theorem countIsolated_ml_hh  (l : List PageBlock) (e : PageBlock) (h : e ∈ l) : countIsolated  [e] ≤ countIsolated  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countIsolated]; omega
                    · have := ih g; simp only [countIsolated] at *; omega
grind_pattern countIsolated_ml_hh => countIsolated  l, e ∈ l
theorem countIsolated_markIsolatedReported_lx_hh   (l : List PageBlock) : countIsolated  (markIsolatedReported l) ≤ countIsolated  l := by
  induction l with
  | nil => simp [markIsolatedReported, countIsolated]
  | cons a0 t ih => simp only [markIsolatedReported, countIsolated]; (repeat' split) <;> simp_all [countIsolated] <;> omega
grind_pattern countIsolated_markIsolatedReported_lx_hh => countIsolated  (markIsolatedReported l)
theorem NoDupBlocks_pw_hh (l : List PageBlock) : NoDupBlocks l ↔ l.Pairwise (fun uu vv => uu.pfn ≠ vv.pfn) := by
  induction l with
  | nil => simp [NoDupBlocks]
  | cons a t ih => first | (simp only [NoDupBlocks, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupBlocks]
    | cons c u =>
      simp only [NoDupBlocks] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupBlocks_sl_hh (l m : List PageBlock) (h : m.Sublist l) (h2 : NoDupBlocks l) : NoDupBlocks m := by
  rw [NoDupBlocks_pw_hh] at *; exact h2.sublist h
theorem NoDupBlocks_tail_sq (l : List PageBlock) (h : NoDupBlocks l) : NoDupBlocks l.tail := NoDupBlocks_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupBlocks_dropLast_sq (l : List PageBlock) (h : NoDupBlocks l) : NoDupBlocks l.dropLast := NoDupBlocks_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupNat_pw_hh (l : List Nat) : NoDupNat l ↔ l.Pairwise (fun uu vv => uu ≠ vv) := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => first | (simp only [NoDupNat, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupNat]
    | cons c u =>
      simp only [NoDupNat] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupNat_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : NoDupNat l) : NoDupNat m := by
  rw [NoDupNat_pw_hh] at *; exact h2.sublist h
theorem NoDupNat_tail_sq (l : List Nat) (h : NoDupNat l) : NoDupNat l.tail := NoDupNat_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupNat_dropLast_sq (l : List Nat) (h : NoDupNat l) : NoDupNat l.dropLast := NoDupNat_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem m0 (l : List PageBlock) : countIsolated (markIsolatedReported l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [markIsolatedReported, countIsolated, ih]; split <;> simp_all
theorem m1 (l : List PageBlock) (h : ∀ b ∈ l, b.status = .isolated → b.reported = false) : countReported (markIsolatedReported l) = countReported l + countIsolated l := by
  induction l with
  | nil => rfl
  | cons a t ih => have i := ih (fun b hb => h b (by simp [hb])); have j := h a (by simp); simp only [markIsolatedReported, countReported, countIsolated, i]
                   by_cases c : a.status = .isolated
                   · simp [c, j c]; omega
                   · simp [c]; omega
theorem m2 (l : List PageBlock) (x : PageBlock) (h : x ∈ markIsolatedReported l) : ∃ y ∈ l, (y.status = .isolated ∧ x = { y with status := .free, reported := true }) ∨ (y.status ≠ .isolated ∧ x = y) := by
  induction l with
  | nil => simp [markIsolatedReported] at h
  | cons a t ih =>
    simp only [markIsolatedReported, List.mem_cons] at h; rcases h with g | g
    · refine ⟨a, by simp, ?_⟩; split at g <;> simp_all
    · obtain ⟨y, h1, h2⟩ := ih g; exact ⟨y, by simp [h1], h2⟩
theorem m3 (p : Nat) (l : List PageBlock) (h : ∃ b ∈ l, b.pfn = p) (hi : ∀ b ∈ l, b.pfn = p → b.status = .isolated) : ∃ b, findBlock p (markIsolatedReported l) = some b ∧ b.status = .free ∧ b.reported = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases c : a.pfn = p
    · have := hi a (by simp) c; simp [markIsolatedReported, findBlock, c, this]
    · have := ih (by obtain ⟨b, h1, h2⟩ := h; rcases List.mem_cons.1 h1 with g | g; subst g; exact absurd h2 c; exact ⟨b, g, h2⟩) (fun b hb => hi b (by simp [hb]))
      simp only [markIsolatedReported, findBlock]; split <;> simp_all
--nohint m0
--nohint m1
--nohint m2
--nohint m3

set_option maxHeartbeats 0 in
theorem step_ok (s : ReportingState) (op : ReportingOp) (h : ValidReporting s) : ValidReporting (stepReporting s op) := by
  simp only [ValidReporting] at h
  cases op <;> (try simp only [stepReporting]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidReporting]); (repeat' apply And.intro)))
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · grind [findBlock, NoDupBlocks, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, NoDupBlocks_append, NoDupBlocks_cat_pfn, findBlock_gs, findBlock_gn, NoDupBlocks_ap_id, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq]
  · grind [findBlock, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, findBlock_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · omega
  · grind [findBlock, countReported, findBlock_mem, findBlock_none, findBlock_isNone, countReported_findBlock_le, countReported_append, findBlock_gs, findBlock_gn, countReported_app_add, countReported_findBlock_fle, findBlock_pk]
  · grind [findBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, countIsolated_append, findBlock_gs, findBlock_gn, countIsolated_app_add, findBlock_pk]
  · omega
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · grind [findBlock, updBlock, NoDupBlocks, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, updBlock_length, NoDupBlocks_updBlock, NoDupBlocks_append, NoDupBlocks_cat_pfn, findBlock_gs, findBlock_gn, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq]
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · grind [findBlock, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, findBlock_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · grind [findBlock, updBlock, countReported, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countReported_updBlock, countReported_findBlock_le, updBlock_length, countReported_append, findBlock_gs, findBlock_gn, countReported_app_add, countReported_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countIsolated_updBlock, countIsolated_findBlock_le, updBlock_length, countIsolated_append, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_gs, findBlock_gn, findBlock_pk]
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [markIsolatedReported, NoDupBlocks, NoDupBlocks_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupBlocks_cat_pfn, NoDupBlocks_ap_id, NoDupBlocks_markIsolatedReported_id, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · grind []
  · rw [m1 _ (fun b hb i => ((h.2.2.2.2.2.2.1 b hb).2.2 i).2), ← h.2.2.2.1, ← h.2.2.2.2.1]
  · exact (m0 _).symm
  · grind []
  · intro b hb; obtain ⟨y, hy, q⟩ := m2 _ _ hb; have v := h.2.2.2.2.2.2.1 y hy; rcases q with ⟨q1, q⟩ | ⟨q1, q⟩ <;> subst q
    · have := v.2.2 q1; simp; exact this.1
    · refine ⟨v.1, ?_, v.2.2⟩; simp [q1]
  · grind [markIsolatedReported, markIsolatedReported_len_le, markIsolatedReported_len_eq, markIsolatedReported_key]
  · grind [findBlock, updBlock, NoDupBlocks, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, updBlock_length, NoDupBlocks_updBlock, NoDupBlocks_append, NoDupBlocks_cat_pfn, findBlock_gs, findBlock_gn, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq]
  · grind [findBlock, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, findBlock_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · omega
  · grind [findBlock, updBlock, countReported, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countReported_updBlock, countReported_findBlock_le, updBlock_length, countReported_append, findBlock_gs, findBlock_gn, countReported_app_add, countReported_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countIsolated_updBlock, countIsolated_findBlock_le, updBlock_length, countIsolated_append, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · omega
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, NoDupBlocks, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, updBlock_length, NoDupBlocks_updBlock, NoDupBlocks_append, NoDupBlocks_cat_pfn, findBlock_gs, findBlock_gn, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq]
  · grind [findBlock, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, findBlock_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · omega
  · grind [findBlock, updBlock, countReported, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countReported_updBlock, countReported_findBlock_le, updBlock_length, countReported_append, findBlock_gs, findBlock_gn, countReported_app_add, countReported_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countIsolated_updBlock, countIsolated_findBlock_le, updBlock_length, countIsolated_append, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · omega
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, NoDupBlocks, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, updBlock_length, NoDupBlocks_updBlock, NoDupBlocks_append, NoDupBlocks_cat_pfn, findBlock_gs, findBlock_gn, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq]
  · grind [findBlock, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findBlock_gs, findBlock_gn, findBlock_pk, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · omega
  · grind [findBlock, updBlock, countReported, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countReported_updBlock, countReported_findBlock_le, updBlock_length, countReported_append, findBlock_gs, findBlock_gn, countReported_app_add, countReported_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, countIsolated, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, countIsolated_updBlock, countIsolated_findBlock_le, updBlock_length, countIsolated_append, findBlock_gs, findBlock_gn, countIsolated_app_add, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · omega
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
  · grind [findBlock, updBlock, findBlock_mem, findBlock_none, findBlock_isNone, updBlock_mem, updBlock_same, updBlock_other, updBlock_length, findBlock_gs, findBlock_gn, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, findBlock_pk]
theorem run_ok (ops : List ReportingOp) : ∀ s, ValidReporting s → ValidReporting (runReporting s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (pageblockOrder batchCap : Nat) : ValidReporting (initReporting pageblockOrder batchCap) := by
  first | (simp [ValidReporting, initReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done) | grind [ValidReporting, initReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq] | (simp [ValidReporting, initReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; omega)
theorem reach_ok (pageblockOrder batchCap : Nat) (ops : List ReportingOp) : ValidReporting (runReporting (initReporting pageblockOrder batchCap) ops) := run_ok ops _ (init_ok pageblockOrder batchCap)
grind_pattern reach_ok => runReporting (initReporting pageblockOrder batchCap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidReporting, initReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done) | grind [ValidReporting, initReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq] | (simp [ValidReporting, initReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; omega))
  · (simp_all [findBlock, updBlock, countReported, countIsolated, markIsolatedReported, initReporting, stepReporting, runReporting, NoDupBlocks, NoDupNat, ValidReporting, reportingWitnessTrace, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done)
  · (simp_all [findBlock, updBlock, countReported, countIsolated, markIsolatedReported, initReporting, stepReporting, runReporting, NoDupBlocks, NoDupNat, ValidReporting, reportingWitnessTrace, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done)
  · (simp_all [findBlock, updBlock, countReported, countIsolated, markIsolatedReported, initReporting, stepReporting, runReporting, NoDupBlocks, NoDupNat, ValidReporting, reportingWitnessTrace, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done)
  · grind [ValidReporting, stepReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · (simp_all [findBlock, updBlock, countReported, countIsolated, markIsolatedReported, initReporting, stepReporting, runReporting, NoDupBlocks, NoDupNat, ValidReporting, reportingWitnessTrace, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done)
  · have v := ‹ValidReporting _›; have q := v.2.2.2.2.2.2; simp only [stepReporting]; rw [if_neg (by simpa using ‹_ ≠ []›)]
    exact m3 _ _ (q.2 _ (by assumption)) (fun b hb e => ((q.1 b hb).2.1).2 (by rw [e]; assumption))
  · grind [ValidReporting, stepReporting, findBlock, updBlock, countReported, countIsolated, markIsolatedReported, NoDupBlocks, NoDupNat, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]
  · (simp_all [findBlock, updBlock, countReported, countIsolated, markIsolatedReported, initReporting, stepReporting, runReporting, NoDupBlocks, NoDupNat, ValidReporting, reportingWitnessTrace, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done)
  · (simp_all [findBlock, updBlock, countReported, countIsolated, markIsolatedReported, initReporting, stepReporting, runReporting, NoDupBlocks, NoDupNat, ValidReporting, reportingWitnessTrace, findBlock_mem, findBlock_none, findBlock_isNone, findBlock_uniq, updBlock_mem, updBlock_same, updBlock_other, updBlock_memk, countReported_updBlock, countIsolated_updBlock, countReported_findBlock_le, countIsolated_findBlock_le, updBlock_length, NoDupBlocks_updBlock, countReported_append, countIsolated_append, NoDupBlocks_append, NoDupNat_append, markIsolatedReported_len_le, markIsolatedReported_len_eq, countIsolated_markIsolatedReported_le, markIsolatedReported_key, NoDupBlocks_markIsolatedReported_p, NoDupNat_app, NoDupBlocks_cat_pfn, NoDupNat_cat, findBlock_gs, findBlock_gn, countReported_app_add, countIsolated_app_add, NoDupBlocks_ap_id, NoDupBlocks_updBlock_id, NoDupBlocks_markIsolatedReported_id, countReported_findBlock_fle, countIsolated_findBlock_fle, updBlock_yw, updBlock_findBlock_fs, updBlock_findBlock_fo, updBlock_NoDupBlocks_yk, updBlock_NoDupNat_yk, findBlock_pk, NoDupBlocks_tail_sq, NoDupBlocks_dropLast_sq, NoDupNat_tail_sq, NoDupNat_dropLast_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
