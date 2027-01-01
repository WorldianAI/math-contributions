/-
  AutoPrize (autoprize.org), problem linux-mm-page-reporting-free-block-scatter-drain-safety
  Accepted 2026-12-31, proof id 60961, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBlk_mem (k : Nat) (l : List FreeBlock) (e : FreeBlock) (h : findBlk k l = some e) : e ∈ l ∧ e.blkId = k := by
  induction l <;> first | grind [findBlk] | grind (splits := 20) [findBlk, Option.isSome]
theorem findBlk_none (k : Nat) (l : List FreeBlock) (h : findBlk k l = none) : ∀ e ∈ l, e.blkId ≠ k := by
  induction l <;> first | grind [findBlk] | grind (splits := 20) [findBlk, Option.isSome]
theorem findBlk_isNone (k : Nat) (l : List FreeBlock) (h : (findBlk k l).isSome = false) : findBlk k l = none := by
  induction l <;> first | grind [findBlk, Option.isSome] | grind (splits := 20) [findBlk, Option.isSome, Option.isSome]
theorem findBlk_uniq (l : List FreeBlock) (e : FreeBlock) (hn : NoDupBlkIds l) (h : e ∈ l) : findBlk e.blkId l = some e := by
  induction l <;> first | grind [findBlk, NoDupBlkIds] | grind (splits := 20) [findBlk, NoDupBlkIds, Option.isSome]
theorem updBlk_mem (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (x : FreeBlock) (h : x ∈ updBlk k fn l) : x ∈ l ∨ ∃ e, findBlk k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBlk, updBlk] | grind (splits := 20) [findBlk, updBlk, Option.isSome]
theorem updBlk_same (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (hf : ∀ e, (fn e).blkId = e.blkId) : findBlk k (updBlk k fn l) = (findBlk k l).map fn := by
  induction l <;> first | grind [findBlk, updBlk] | grind (splits := 20) [findBlk, updBlk, Option.isSome]
theorem updBlk_other (k j : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (hf : ∀ e, (fn e).blkId = e.blkId) (h : j ≠ k) : findBlk j (updBlk k fn l) = findBlk j l := by
  induction l <;> first | grind [findBlk, updBlk] | grind (splits := 20) [findBlk, updBlk, Option.isSome]
theorem updBlk_memk (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (x : FreeBlock) (hf : ∀ e, (fn e).blkId = e.blkId) (hn : NoDupBlkIds l) (h : x ∈ updBlk k fn l) : (x ∈ l ∧ x.blkId ≠ k) ∨ ∃ e, findBlk k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBlk, updBlk, NoDupBlkIds, updBlk_mem, findBlk_mem] | grind (splits := 20) [findBlk, updBlk, NoDupBlkIds, updBlk_mem, findBlk_mem, Option.isSome]
theorem sumFreePages_updBlk (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (h : findBlk k l = some e) : sumFreePages (updBlk k fn l) + ((if e.state == .freeUnreported || e.state == .freeReported then e.pages else 0)) = sumFreePages l + ((if (fn e).state == .freeUnreported || (fn e).state == .freeReported then (fn e).pages else 0)) := by
  induction l <;> first | grind [findBlk, updBlk, sumFreePages] | grind (splits := 20) [findBlk, updBlk, sumFreePages, Option.isSome]
theorem sumReportedPages_updBlk (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (h : findBlk k l = some e) : sumReportedPages (updBlk k fn l) + ((if e.reportedBit then e.pages else 0)) = sumReportedPages l + ((if (fn e).reportedBit then (fn e).pages else 0)) := by
  induction l <;> first | grind [findBlk, updBlk, sumReportedPages] | grind (splits := 20) [findBlk, updBlk, sumReportedPages, Option.isSome]
theorem sumFreePages_findBlk_le (k : Nat) (l : List FreeBlock) (e : FreeBlock) (h : findBlk k l = some e) : ((if e.state == .freeUnreported || e.state == .freeReported then e.pages else 0)) ≤ sumFreePages l := by
  induction l <;> first | grind [findBlk, sumFreePages] | grind (splits := 20) [findBlk, sumFreePages, Option.isSome]
theorem sumReportedPages_findBlk_le (k : Nat) (l : List FreeBlock) (e : FreeBlock) (h : findBlk k l = some e) : ((if e.reportedBit then e.pages else 0)) ≤ sumReportedPages l := by
  induction l <;> first | grind [findBlk, sumReportedPages] | grind (splits := 20) [findBlk, sumReportedPages, Option.isSome]
theorem updBlk_length (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) : (updBlk k fn l).length = l.length := by
  induction l <;> first | grind [updBlk] | grind (splits := 20) [updBlk, Option.isSome]
theorem NoDupBlkIds_updBlk (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (hf : ∀ e, (fn e).blkId = e.blkId) (h : NoDupBlkIds l) : NoDupBlkIds (updBlk k fn l) := by
  induction l <;> first | grind [updBlk, NoDupBlkIds, findBlk_mem, updBlk_mem] | grind (splits := 20) [updBlk, NoDupBlkIds, findBlk_mem, updBlk_mem, Option.isSome]
theorem sumFreePages_append (l m : List FreeBlock) : sumFreePages (l ++ m) = sumFreePages l + sumFreePages m := by
  induction l <;> first | grind [sumFreePages] | grind (splits := 20) [sumFreePages, Option.isSome]
theorem sumReportedPages_append (l m : List FreeBlock) : sumReportedPages (l ++ m) = sumReportedPages l + sumReportedPages m := by
  induction l <;> first | grind [sumReportedPages] | grind (splits := 20) [sumReportedPages, Option.isSome]
theorem NoDupBlkIds_append (l : List FreeBlock) (a : FreeBlock) (h : NoDupBlkIds l) (h2 : ∀ x ∈ l, x.blkId ≠ a.blkId) : NoDupBlkIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupBlkIds] | grind (splits := 20) [NoDupBlkIds, Option.isSome]
theorem NoDupBlkIds_cat_blkId (l m : List FreeBlock) : NoDupBlkIds (l ++ m) ↔ NoDupBlkIds l ∧ NoDupBlkIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.blkId ≠ y.blkId := by
  induction l <;> first | grind [NoDupBlkIds] | grind (splits := 20) [NoDupBlkIds, Option.isSome]
theorem findBlk_gs (bid : Nat) (l : List FreeBlock) (x : FreeBlock) (h : findBlk bid l = some x) : x ∈ l ∧ (x.blkId == bid) := by
  induction l <;> first | grind [findBlk] | grind (splits := 20) [findBlk, Option.isSome]
theorem findBlk_gn (bid : Nat) (l : List FreeBlock) (h : findBlk bid l = none) : ∀ x ∈ l, ¬(x.blkId == bid) := by
  induction l <;> first | grind [findBlk] | grind (splits := 20) [findBlk, Option.isSome]
theorem countBlk_app_add (st : BlockState) (l m : List FreeBlock) : countBlk st (l ++ m) = countBlk st l + countBlk st m := by
  induction l <;> first | grind [countBlk] | grind (splits := 20) [countBlk, Option.isSome]
theorem sumFreePages_app_add  (l m : List FreeBlock) : sumFreePages  (l ++ m) = sumFreePages  l + sumFreePages  m := by
  induction l <;> first | grind [sumFreePages] | grind (splits := 20) [sumFreePages, Option.isSome]
theorem sumReportedPages_app_add  (l m : List FreeBlock) : sumReportedPages  (l ++ m) = sumReportedPages  l + sumReportedPages  m := by
  induction l <;> first | grind [sumReportedPages] | grind (splits := 20) [sumReportedPages, Option.isSome]
theorem countBlk_updBlk (st : BlockState) (k : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (h : findBlk k l = some e) : countBlk st (updBlk k fn l) + ((if e.state == st then 1 else 0)) = countBlk st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findBlk, updBlk, countBlk] | grind (splits := 20) [findBlk, updBlk, countBlk, Option.isSome]
theorem countBlk_findBlk_ge (st : BlockState) (k : Nat) (l : List FreeBlock) (e : FreeBlock) (h : findBlk k l = some e) : ((if e.state == st then 1 else 0)) ≤ countBlk st l := by
  induction l <;> first | grind [findBlk, countBlk] | grind (splits := 20) [findBlk, countBlk, Option.isSome]
theorem NoDupBlkIds_n_hh (l : List FreeBlock) : (NoDupBlkIds l) ↔ (l.map (·.blkId)).Nodup := by
  induction l with
  | nil => simp [NoDupBlkIds]
  | cons a0 t ih => simp only [NoDupBlkIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupBlkIds_ap_id (a : FreeBlock) (l : List FreeBlock) (h : NoDupBlkIds l) (h2 : ∀ x ∈ l, x.blkId ≠ a.blkId) : NoDupBlkIds (l ++ [a]) := by
  rw [NoDupBlkIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updBlk_blkId_s_hh (bid : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (hf_fn : ∀ x, (fn x).blkId = x.blkId) : ((updBlk bid fn l).map (·.blkId)).Sublist (l.map (·.blkId)) := by
  induction l with
  | nil => simp [updBlk]
  | cons a0 t ih =>
    simp only [updBlk, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupBlkIds_updBlk_id (bid : Nat) (fn : FreeBlock → FreeBlock) (l : List FreeBlock) (hf_fn : ∀ x, (fn x).blkId = x.blkId) (h : NoDupBlkIds l) : NoDupBlkIds (updBlk bid fn l) := by
  rw [NoDupBlkIds_n_hh] at h ⊢; exact h.sublist (updBlk_blkId_s_hh bid fn l hf_fn)
theorem countBlk_findBlk_fle (st : BlockState) (k0 : Nat) (l0 : List FreeBlock) (e0 : FreeBlock) (h : findBlk k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countBlk st l0 := by
  induction l0 with
  | nil => simp [findBlk] at h
  | cons a0 t0 ih =>
    simp only [findBlk] at h; split at h
    · cases h; simp only [countBlk]; omega
    · have := ih h; simp only [countBlk]; omega
theorem sumFreePages_findBlk_fle  (k0 : Nat) (l0 : List FreeBlock) (e0 : FreeBlock) (h : findBlk k0 l0 = some e0) : (if e0.state == .freeUnreported || e0.state == .freeReported then e0.pages else 0) ≤ sumFreePages l0 := by
  induction l0 with
  | nil => simp [findBlk] at h
  | cons a0 t0 ih =>
    simp only [findBlk] at h; split at h
    · cases h; simp only [sumFreePages]; omega
    · have := ih h; simp only [sumFreePages]; omega
theorem sumReportedPages_findBlk_fle  (k0 : Nat) (l0 : List FreeBlock) (e0 : FreeBlock) (h : findBlk k0 l0 = some e0) : (if e0.reportedBit then e0.pages else 0) ≤ sumReportedPages l0 := by
  induction l0 with
  | nil => simp [findBlk] at h
  | cons a0 t0 ih =>
    simp only [findBlk] at h; split at h
    · cases h; simp only [sumReportedPages]; omega
    · have := ih h; simp only [sumReportedPages]; omega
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
theorem NoDupBlkIds_FreeBlock_blkId_uq_hh (l : List FreeBlock) (hn : NoDupBlkIds l) (x y : FreeBlock) (hx : x ∈ l) (hy : y ∈ l) (e : x.blkId = y.blkId) : x = y := by
  rw [NoDupBlkIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updBlk_yw (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (x : FreeBlock) (h : x ∈ updBlk bid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.blkId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBlk] at h
  | cons a0 t ih => simp only [updBlk] at h; grind
theorem updBlk_yz_hh (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (h : ∀ y ∈ l, y.blkId ≠ bid0) : updBlk bid0 fn0 l = l := by
  induction l with
  | nil => simp [updBlk]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updBlk, *]
theorem updBlk_blkId_yk_hh (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (hf : ∀ y, (fn0 y).blkId = y.blkId) (hn : (l.map (·.blkId)).Nodup) (x : FreeBlock) (h : x ∈ updBlk bid0 fn0 l) : (x ∈ l ∧ x.blkId ≠ bid0) ∨ ∃ y ∈ l, y.blkId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBlk] at h
  | cons a0 t ih => have hz := updBlk_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updBlk] at h; grind
theorem countBlk_updBlk_ym_hh (st0 : BlockState) (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (hn : (l.map (·.blkId)).Nodup) (hm : e ∈ l) (hk : e.blkId = bid0) : countBlk st0 (updBlk bid0 fn0 l) + countBlk st0 [e] = countBlk st0 l + countBlk st0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBlk_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlk, countBlk, w, hk]; try omega
    · have := i g; have c : ¬ (a0.blkId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlk, countBlk, c] at *; omega
theorem countBlk_updBlk_NoDupBlkIds_yp_hh (st0 : BlockState) (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (hn : NoDupBlkIds l) (hm : e ∈ l) (hk : e.blkId = bid0) : countBlk st0 (updBlk bid0 fn0 l) + countBlk st0 [e] = countBlk st0 l + countBlk st0 [fn0 e] := by
  rw [NoDupBlkIds_n_hh] at hn; exact countBlk_updBlk_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countBlk_updBlk_NoDupBlkIds_yp_hh => countBlk st0 (updBlk bid0 fn0 l), e ∈ l
theorem sumFreePages_updBlk_ym_hh  (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (hn : (l.map (·.blkId)).Nodup) (hm : e ∈ l) (hk : e.blkId = bid0) : sumFreePages  (updBlk bid0 fn0 l) + sumFreePages  [e] = sumFreePages  l + sumFreePages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBlk_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlk, sumFreePages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.blkId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlk, sumFreePages, c] at *; omega
theorem sumFreePages_updBlk_NoDupBlkIds_yp_hh  (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (hn : NoDupBlkIds l) (hm : e ∈ l) (hk : e.blkId = bid0) : sumFreePages  (updBlk bid0 fn0 l) + sumFreePages  [e] = sumFreePages  l + sumFreePages  [fn0 e] := by
  rw [NoDupBlkIds_n_hh] at hn; exact sumFreePages_updBlk_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumFreePages_updBlk_NoDupBlkIds_yp_hh => sumFreePages  (updBlk bid0 fn0 l), e ∈ l
theorem sumReportedPages_updBlk_ym_hh  (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (hn : (l.map (·.blkId)).Nodup) (hm : e ∈ l) (hk : e.blkId = bid0) : sumReportedPages  (updBlk bid0 fn0 l) + sumReportedPages  [e] = sumReportedPages  l + sumReportedPages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updBlk_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlk, sumReportedPages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.blkId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlk, sumReportedPages, c] at *; omega
theorem sumReportedPages_updBlk_NoDupBlkIds_yp_hh  (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (e : FreeBlock) (hn : NoDupBlkIds l) (hm : e ∈ l) (hk : e.blkId = bid0) : sumReportedPages  (updBlk bid0 fn0 l) + sumReportedPages  [e] = sumReportedPages  l + sumReportedPages  [fn0 e] := by
  rw [NoDupBlkIds_n_hh] at hn; exact sumReportedPages_updBlk_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumReportedPages_updBlk_NoDupBlkIds_yp_hh => sumReportedPages  (updBlk bid0 fn0 l), e ∈ l
theorem updBlk_findBlk_fs (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (hf : ∀ y, (fn0 y).blkId = y.blkId) : findBlk bid0 (updBlk bid0 fn0 l) = (findBlk bid0 l).map fn0 := by
  induction l with
  | nil => simp [updBlk, findBlk]
  | cons a0 t ih => by_cases c : a0.blkId = bid0 <;> simp [updBlk, findBlk, c, hf, ih]
theorem updBlk_findBlk_fo (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (j : Nat) (hf : ∀ y, (fn0 y).blkId = y.blkId) (hj : j ≠ bid0) : findBlk j (updBlk bid0 fn0 l) = findBlk j l := by
  induction l with
  | nil => simp [updBlk, findBlk]
  | cons a0 t ih => by_cases c : a0.blkId = bid0 <;> by_cases c2 : a0.blkId = j <;> first | (simp [updBlk, findBlk, c, c2, hf, ih]; done) | (simp [updBlk, findBlk, c, c2, hf, ih] <;> simp_all; done) | grind [updBlk, findBlk]
theorem updBlk_NoDupBlkIds_yi_hh (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (y : FreeBlock) (hn : NoDupBlkIds l) (h : y ∈ l) : (y ∈ updBlk bid0 fn0 l ∧ y.blkId ≠ bid0) ∨ (fn0 y ∈ updBlk bid0 fn0 l ∧ y.blkId = bid0) := by
  rw [NoDupBlkIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updBlk_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.blkId = bid0
      · exact Or.inr ⟨by simp [updBlk, c], c⟩
      · exact Or.inl ⟨by simp [updBlk, c], c⟩
    · by_cases c : a0.blkId = bid0
      · have e : y.blkId ≠ bid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updBlk, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updBlk, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updBlk, c, q.1], q.2⟩
grind_pattern updBlk_NoDupBlkIds_yi_hh => updBlk bid0 fn0 l, y ∈ l
theorem updBlk_NoDupBlkIds_ye_hh (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (e x : FreeBlock) (hf : ∀ y, (fn0 y).blkId = y.blkId) (hn : NoDupBlkIds l) (hm : e ∈ l) (hk : e.blkId = bid0) (h : x ∈ updBlk bid0 fn0 l) : (x ∈ l ∧ x.blkId ≠ bid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupBlkIds_n_hh] at q
  rcases updBlk_blkId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupBlkIds_FreeBlock_blkId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updBlk_NoDupBlkIds_ye_hh => x ∈ updBlk bid0 fn0 l, e ∈ l
theorem updBlk_NoDupBlkIds_yk (bid0 : Nat) (fn0 : FreeBlock → FreeBlock) (l : List FreeBlock) (hf : ∀ y, (fn0 y).blkId = y.blkId) (hn : NoDupBlkIds l) (x : FreeBlock) (h : x ∈ updBlk bid0 fn0 l) : (x ∈ l ∧ x.blkId ≠ bid0) ∨ ∃ y ∈ l, y.blkId = bid0 ∧ x = fn0 y := by
  rw [NoDupBlkIds_n_hh] at hn; exact updBlk_blkId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findBlk_pk_hh (bid0 : Nat) (l : List FreeBlock) (e : FreeBlock) (h : findBlk bid0 l = some e) : e ∈ l ∧ (e.blkId == bid0) := by
  induction l generalizing e with
  | nil => simp [findBlk] at h
  | cons a0 t ih => first | grind [findBlk] | (simp only [findBlk] at h; (repeat' split at h) <;> grind)
grind_pattern findBlk_pk_hh => findBlk bid0 l, some e
theorem findBlk_pk (bid0 : Nat) (l : List FreeBlock) (e : FreeBlock) (h : findBlk bid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBlk] at h
  | cons a0 t ih => first | grind [findBlk] | (simp only [findBlk] at h; (repeat' split at h) <;> grind)
theorem countBlk_ml_hh (st0 : BlockState) (l : List FreeBlock) (e : FreeBlock) (h : e ∈ l) : countBlk st0 [e] ≤ countBlk st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countBlk]; omega
                    · have := ih g; simp only [countBlk] at *; omega
grind_pattern countBlk_ml_hh => countBlk st0 l, e ∈ l
theorem sumFreePages_ml_hh  (l : List FreeBlock) (e : FreeBlock) (h : e ∈ l) : sumFreePages  [e] ≤ sumFreePages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumFreePages]; omega
                    · have := ih g; simp only [sumFreePages] at *; omega
grind_pattern sumFreePages_ml_hh => sumFreePages  l, e ∈ l
theorem sumReportedPages_ml_hh  (l : List FreeBlock) (e : FreeBlock) (h : e ∈ l) : sumReportedPages  [e] ≤ sumReportedPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumReportedPages]; omega
                    · have := ih g; simp only [sumReportedPages] at *; omega
grind_pattern sumReportedPages_ml_hh => sumReportedPages  l, e ∈ l
theorem NoDupBlkIds_pw_hh (l : List FreeBlock) : NoDupBlkIds l ↔ l.Pairwise (fun uu vv => uu.blkId ≠ vv.blkId) := by
  induction l with
  | nil => simp [NoDupBlkIds]
  | cons a t ih => first | (simp only [NoDupBlkIds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupBlkIds]
    | cons c u =>
      simp only [NoDupBlkIds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupBlkIds_sl_hh (l m : List FreeBlock) (h : m.Sublist l) (h2 : NoDupBlkIds l) : NoDupBlkIds m := by
  rw [NoDupBlkIds_pw_hh] at *; exact h2.sublist h
theorem NoDupBlkIds_tail_sq (l : List FreeBlock) (h : NoDupBlkIds l) : NoDupBlkIds l.tail := NoDupBlkIds_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupBlkIds_dropLast_sq (l : List FreeBlock) (h : NoDupBlkIds l) : NoDupBlkIds l.dropLast := NoDupBlkIds_sl_hh _ _ (List.dropLast_sublist _) h
--auto
def A (st : BlockState) (b : FreeBlock) : Nat := if b.state == st then 1 else 0
def F (b : FreeBlock) : Nat := if b.state == .freeUnreported || b.state == .freeReported then b.pages else 0
def R (b : FreeBlock) : Nat := if b.reportedBit then b.pages else 0
def P (m : Nat) (b : FreeBlock) : Prop := 0 < b.pages ∧ (b.reportedBit = true ↔ b.state = .freeReported) ∧ (b.state = .isolatedInflight → m ≤ b.order)
theorem bq (a b : BlockState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def cn (g : FreeBlock → Nat) : List FreeBlock → Nat | [] => 0 | b :: r => g b + cn g r
theorem e1 (st : BlockState) (l : List FreeBlock) : countBlk st l = cn (A st) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countBlk, cn, ih]; rfl
theorem e2 (l : List FreeBlock) : sumFreePages l = cn F l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumFreePages, cn, ih]; rfl
theorem e3 (l : List FreeBlock) : sumReportedPages l = cn R l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumReportedPages, cn, ih]; rfl
theorem len (l : List FreeBlock) : cn (A .freeUnreported) l + cn (A .isolatedInflight) l + cn (A .freeReported) l + cn (A .allocated) l = l.length := by
  induction l with
  | nil => rfl
  | cons p r ih =>
    have : A .freeUnreported p + A .isolatedInflight p + A .freeReported p + A .allocated p = 1 := by
      simp only [A]; cases p.state <;> rfl
    simp only [cn, List.length_cons]; omega
theorem rf (m : Nat) (l : List FreeBlock) (h : ∀ x ∈ l, P m x) : cn R l ≤ cn F l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p r ih =>
    have a := ih (fun x k => h x (List.mem_cons_of_mem _ k)); have q := (h p (by simp)).2.1
    have : R p ≤ F p := by
      simp only [R, F]; split
      · rename_i z; rw [q.1 z]; exact Nat.le_refl _
      · exact Nat.zero_le _
    simp only [cn]; omega
theorem fnone (i : Nat) (l : List FreeBlock) (h : findBlk i l = none) : ∀ x ∈ l, i ≠ x.blkId := by
  induction l with
  | nil => intro x m; cases m
  | cons a r ih => simp only [findBlk] at h; split at h
                   · cases h
                   · rename_i z; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; intro e; exact z (by simp [e])
                     · exact ih h x m
theorem fm (i : Nat) (l : List FreeBlock) (p : FreeBlock) (h : findBlk i l = some p) : p ∈ l := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findBlk] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem up (i : Nat) (fn : FreeBlock → FreeBlock) (g : FreeBlock → Nat) (l : List FreeBlock) (p : FreeBlock) (h : findBlk i l = some p) : cn g (updBlk i fn l) + g p = cn g l + g (fn p) ∧ g p ≤ cn g l := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findBlk] at h; simp only [updBlk]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [cn]; omega
                   · rename_i z; rw [if_neg z]; have := ih h; simp only [cn]; omega
theorem pr (i : Nat) (fn : FreeBlock → FreeBlock) (P : FreeBlock → Prop) (l : List FreeBlock) (p : FreeBlock) (h : findBlk i l = some p) (a : ∀ x ∈ l, P x) (q : P (fn p)) : ∀ x ∈ updBlk i fn l, P x := by
  induction l with
  | nil => cases h
  | cons c r ih => simp only [findBlk] at h; simp only [updBlk]; split at h
                   · rename_i z; cases h; rw [if_pos z]; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact q
                     · exact a x (List.mem_cons_of_mem _ m)
                   · rename_i z; rw [if_neg z]; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact a c (by simp)
                     · exact ih h (fun x m => a x (List.mem_cons_of_mem _ m)) x m
theorem mi (i : Nat) (fn : FreeBlock → FreeBlock) (hi : ∀ x, (fn x).blkId = x.blkId) (l : List FreeBlock) : ∀ x ∈ updBlk i fn l, ∃ y ∈ l, y.blkId = x.blkId := by
  induction l with
  | nil => intro x m; cases m
  | cons c r ih => simp only [updBlk]; split
                   · intro x m; rcases List.mem_cons.1 m with m | m
                     · exact ⟨c, by simp, by rw [m, hi]⟩
                     · exact ⟨x, List.mem_cons_of_mem _ m, rfl⟩
                   · intro x m; rcases List.mem_cons.1 m with m | m
                     · exact ⟨c, by simp, by rw [m]⟩
                     · obtain ⟨y, a, e⟩ := ih x m; exact ⟨y, List.mem_cons_of_mem _ a, e⟩
theorem nd (i : Nat) (fn : FreeBlock → FreeBlock) (hi : ∀ x, (fn x).blkId = x.blkId) (l : List FreeBlock) (h : NoDupBlkIds l) : NoDupBlkIds (updBlk i fn l) := by
  induction l with
  | nil => trivial
  | cons c r ih => simp only [updBlk]; split
                   · exact ⟨fun x m => by rw [hi]; exact h.1 x m, h.2⟩
                   · refine ⟨fun x m => ?_, ih h.2⟩; obtain ⟨y, a, e⟩ := mi i fn hi r x m; rw [← e]; exact h.1 y a
def C (s : PageReportState) (l : List FreeBlock) : Prop := s.freeUnreportedCount = cn (A .freeUnreported) l ∧ s.isolatedCount = cn (A .isolatedInflight) l ∧ s.freeReportedCount = cn (A .freeReported) l ∧ s.allocatedCount = cn (A .allocated) l ∧ s.totalFreePages = cn F l ∧ s.totalReportedPages = cn R l
theorem vk (s : PageReportState) : ValidPageReport s ↔ NoDupBlkIds s.blocks ∧ 0 < s.sgCapacity ∧ C s s.blocks ∧ s.isolatedCount ≤ s.sgCapacity ∧ (0 < s.isolatedCount → s.reporterActive = true) ∧ ∀ b ∈ s.blocks, P s.minReportOrder b := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    rw [e1] at h3 h4 h5 h6; rw [e2] at h10; rw [e3] at h11; exact ⟨h1, h2, ⟨h3, h4, h5, h6, h10, h11⟩, h8, h9, h13⟩
  · intro ⟨h1, h2, ⟨h3, h4, h5, h6, h10, h11⟩, h8, h9, h13⟩
    refine ⟨h1, h2, by rw [e1]; exact h3, by rw [e1]; exact h4, by rw [e1]; exact h5, by rw [e1]; exact h6, by have := len s.blocks; omega, h8, h9, by rw [e2]; exact h10, by rw [e3]; exact h11, by have := rf _ _ h13; omega, h13⟩
theorem B (s u : PageReportState) (i : Nat) (fn : FreeBlock → FreeBlock) (p : FreeBlock) (h : ValidPageReport s) (e : findBlk i s.blocks = some p) (hp : u.blocks = updBlk i fn s.blocks) (hs : u.sgCapacity = s.sgCapacity) (hm : u.minReportOrder = s.minReportOrder) (hi : ∀ x, (fn x).blkId = x.blkId) (q : P s.minReportOrder (fn p)) (h8 : u.isolatedCount ≤ u.sgCapacity) (h9 : 0 < u.isolatedCount → u.reporterActive = true) (c : u.freeUnreportedCount + A .freeUnreported p = s.freeUnreportedCount + A .freeUnreported (fn p) ∧ u.isolatedCount + A .isolatedInflight p = s.isolatedCount + A .isolatedInflight (fn p) ∧ u.freeReportedCount + A .freeReported p = s.freeReportedCount + A .freeReported (fn p) ∧ u.allocatedCount + A .allocated p = s.allocatedCount + A .allocated (fn p) ∧ u.totalFreePages + F p = s.totalFreePages + F (fn p) ∧ u.totalReportedPages + R p = s.totalReportedPages + R (fn p)) : ValidPageReport u := by
  obtain ⟨h1, h2, ⟨h3, h4, h5, h6, h10, h11⟩, _, _, h13⟩ := (vk _).1 h
  have a1 := (up i fn (A .freeUnreported) _ _ e).1; have a2 := (up i fn (A .isolatedInflight) _ _ e).1
  have a3 := (up i fn (A .freeReported) _ _ e).1; have a4 := (up i fn (A .allocated) _ _ e).1
  have a5 := (up i fn F _ _ e).1; have a6 := (up i fn R _ _ e).1
  refine (vk _).2 ⟨by rw [hp]; exact nd _ _ hi _ h1, by rw [hs]; exact h2, ?_, h8, h9, by rw [hp, hm]; exact pr i fn _ _ _ e h13 q⟩
  rw [hp]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
theorem step_ok (s : PageReportState) (o : PageReportOp) (h0 : ValidPageReport s) : ValidPageReport (stepPageReport s o) := by
  obtain ⟨h1, h2, h3, h8, h9, h13⟩ := (vk _).1 h0
  have K : ∀ i b, findBlk i s.blocks = some b → P s.minReportOrder b ∧ A .freeUnreported b ≤ s.freeUnreportedCount ∧ A .isolatedInflight b ≤ s.isolatedCount ∧ A .freeReported b ≤ s.freeReportedCount ∧ A .allocated b ≤ s.allocatedCount ∧ F b ≤ s.totalFreePages ∧ R b ≤ s.totalReportedPages := by
    intro i b e; obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h3; rw [c1, c2, c3, c4, c5, c6]
    exact ⟨h13 b (fm _ _ _ e), (up i id _ _ _ e).2, (up i id _ _ _ e).2, (up i id _ _ _ e).2, (up i id _ _ _ e).2, (up i id _ _ _ e).2, (up i id _ _ _ e).2⟩
  cases o with
  | registerReporter => exact (vk _).2 ⟨h1, h2, h3, h8, fun _ => rfl, h13⟩
  | unregisterReporter =>
    simp only [stepPageReport]; split
    · exact h0
    · split
      · exact h0
      · rename_i z; exact (vk _).2 ⟨h1, h2, h3, h8, fun q => absurd q z, h13⟩
  | addFreeBlock i ord pg =>
    simp only [stepPageReport]; split
    · exact h0
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; obtain ⟨z, y⟩ := z
      have z : findBlk i s.blocks = none := by
        cases c : findBlk i s.blocks with
        | none => rfl
        | some p => rw [c] at z; exact absurd rfl z
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h3
      refine (vk _).2 ⟨⟨fnone _ _ z, h1⟩, h2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h8, h9, fun p m => ?_⟩
      · show s.freeUnreportedCount + 1 = 1 + cn _ s.blocks; omega
      · show s.isolatedCount = 0 + cn _ s.blocks; omega
      · show s.freeReportedCount = 0 + cn _ s.blocks; omega
      · show s.allocatedCount = 0 + cn _ s.blocks; omega
      · show s.totalFreePages + pg = pg + cn _ s.blocks; omega
      · show s.totalReportedPages = 0 + cn _ s.blocks; omega
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact ⟨by simp only []; omega, ⟨fun e => (by cases e), fun e => (by cases e)⟩, fun e => (by cases e)⟩
        · exact h13 p m
  | isolateBlock i => cases e : findBlk i s.blocks with
    | none => simp only [stepPageReport, e]; exact h0
    | some b =>
      obtain ⟨⟨q0, q1, q2⟩, k⟩ := K i b e
      cases z : b.state <;> simp only [stepPageReport, e, z] <;> (repeat' split) <;> try exact h0
      rename_i z1 z2 z3
      have rb : b.reportedBit = false := by cases c : b.reportedBit with
        | false => rfl
        | true => have := q1.1 c; rw [z] at this; cases this
      refine B s _ i _ _ h0 e rfl rfl rfl (fun _ => rfl) ⟨q0, ⟨fun e => (by rw [rb] at e; cases e), fun e => (by cases e)⟩, fun _ => by simp only []; omega⟩ (by simp only []; omega) (fun _ => by simpa using z1) ?_
      simp [A, F, R, z, rb, bq] at k ⊢; omega
  | completeReport i => cases e : findBlk i s.blocks with
    | none => simp only [stepPageReport, e]; exact h0
    | some b =>
      obtain ⟨⟨q0, q1, q2⟩, k⟩ := K i b e
      cases z : b.state <;> simp only [stepPageReport, e, z] <;> try exact h0
      have rb : b.reportedBit = false := by cases c : b.reportedBit with
        | false => rfl
        | true => have := q1.1 c; rw [z] at this; cases this
      refine B s _ i _ _ h0 e rfl rfl rfl (fun _ => rfl) ⟨q0, ⟨fun _ => rfl, fun _ => rfl⟩, fun e => (by cases e)⟩ (by simp only []; omega) (fun q => h9 (by simp only [] at q; omega)) ?_
      simp [A, F, R, z, rb, bq] at k ⊢; omega
  | allocBlock i => cases e : findBlk i s.blocks with
    | none => simp only [stepPageReport, e]; exact h0
    | some b =>
      obtain ⟨⟨q0, q1, q2⟩, k⟩ := K i b e
      cases z : b.state
      case isolatedInflight => simp only [stepPageReport, e, z]; exact h0
      case allocated => simp only [stepPageReport, e, z]; exact h0
      case freeUnreported =>
        simp only [stepPageReport, e, z]
        have rb : b.reportedBit = false := by cases c : b.reportedBit with
          | false => rfl
          | true => have := q1.1 c; rw [z] at this; cases this
        refine B s _ i _ _ h0 e rfl rfl rfl (fun _ => rfl) ⟨q0, ⟨fun e => (by rw [rb] at e; cases e), fun e => (by cases e)⟩, fun e => (by cases e)⟩ h8 h9 ?_
        simp [A, F, R, z, rb, bq] at k ⊢; omega
      case freeReported =>
        simp only [stepPageReport, e, z]
        have rb := q1.2 z
        refine B s _ i _ _ h0 e rfl rfl rfl (fun _ => rfl) ⟨q0, ⟨fun e => (by cases e), fun e => (by cases e)⟩, fun e => (by cases e)⟩ h8 h9 ?_
        simp [A, F, R, z, rb, bq] at k ⊢; omega
  | freeBlock i => cases e : findBlk i s.blocks with
    | none => simp only [stepPageReport, e]; exact h0
    | some b =>
      obtain ⟨⟨q0, q1, q2⟩, k⟩ := K i b e
      cases z : b.state <;> simp only [stepPageReport, e, z] <;> try exact h0
      have rb : b.reportedBit = false := by cases c : b.reportedBit with
        | false => rfl
        | true => have := q1.1 c; rw [z] at this; cases this
      refine B s _ i _ _ h0 e rfl rfl rfl (fun _ => rfl) ⟨q0, ⟨fun e => (by cases e), fun e => (by cases e)⟩, fun e => (by cases e)⟩ h8 h9 ?_
      simp [A, F, R, z, rb, bq] at k ⊢; omega
theorem ini : ValidPageReport initPageReport := (vk _).2 ⟨trivial, by decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, fun e => absurd e (by decide), fun p m => (by cases m)⟩
--nohint A
--nohint F
--nohint R
--nohint P
--nohint cn
--nohint e1
--nohint e2
--nohint e3
--nohint len
--nohint rf
--nohint fnone
--nohint fm
--nohint up
--nohint pr
--nohint mi
--nohint nd
--nohint C
--nohint vk
--nohint B
--nohint ini



theorem run_ok (ops : List PageReportOp) : ∀ s, ValidPageReport s → ValidPageReport (runPageReport s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPageReport (initPageReport ) := by
  first | (simp [ValidPageReport, initPageReport, findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done) | grind [ValidPageReport, initPageReport, findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq] | (simp [ValidPageReport, initPageReport, findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; omega)
theorem reach_ok  (ops : List PageReportOp) : ValidPageReport (runPageReport (initPageReport ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPageReport (initPageReport ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · grind [ValidPageReport, stepPageReport, findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]
  · grind [ValidPageReport, stepPageReport, findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]
  · grind [ValidPageReport, stepPageReport, findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · (simp_all [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, initPageReport, stepPageReport, runPageReport, NoDupBlkIds, ValidPageReport, pageReportWitnessTrace, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | rfl | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | rfl | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | rfl | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageReport]) <;> (repeat' split) <;> first | rfl | grind [findBlk, updBlk, countBlk, sumFreePages, sumReportedPages, NoDupBlkIds, findBlk_mem, findBlk_none, findBlk_isNone, findBlk_uniq, updBlk_mem, updBlk_same, updBlk_other, updBlk_memk, sumFreePages_updBlk, sumReportedPages_updBlk, sumFreePages_findBlk_le, sumReportedPages_findBlk_le, updBlk_length, NoDupBlkIds_updBlk, sumFreePages_append, sumReportedPages_append, NoDupBlkIds_append, NoDupBlkIds_cat_blkId, findBlk_gs, findBlk_gn, countBlk_app_add, sumFreePages_app_add, sumReportedPages_app_add, countBlk_updBlk, countBlk_findBlk_ge, NoDupBlkIds_ap_id, NoDupBlkIds_updBlk_id, countBlk_findBlk_fle, sumFreePages_findBlk_fle, sumReportedPages_findBlk_fle, updBlk_yw, updBlk_findBlk_fs, updBlk_findBlk_fo, updBlk_NoDupBlkIds_yk, findBlk_pk, NoDupBlkIds_tail_sq, NoDupBlkIds_dropLast_sq]))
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
  · decide +kernel
  · decide +kernel
