/-
  AutoPrize (autoprize.org), problem linux-mm-page-isolation-migratetype-alloc-block-safety
  Accepted 2026-12-31, proof id 60764, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : e ∈ l ∧ e.blockId = k := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem Z1 (k : Nat) (l : List PageBlock) (h : findBlock k l = none) : ∀ e ∈ l, e.blockId ≠ k := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem Z2 (k : Nat) (l : List PageBlock) (h : (findBlock k l).isSome = false) : findBlock k l = none := by
  induction l <;> first | grind [findBlock, Option.isSome] | grind (splits := 20) [findBlock, Option.isSome, Option.isSome]
theorem Z3 (l : List PageBlock) (e : PageBlock) (hn : NoDupBlocks l) (h : e ∈ l) : findBlock e.blockId l = some e := by
  induction l <;> first | grind [findBlock, NoDupBlocks] | grind (splits := 20) [findBlock, NoDupBlocks, Option.isSome]
theorem Z4 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (h : x ∈ updBlock k fn l) : x ∈ l ∨ ∃ e, findBlock k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBlock, updBlock] | grind (splits := 20) [findBlock, updBlock, Option.isSome]
theorem Z5 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ e, (fn e).blockId = e.blockId) : findBlock k (updBlock k fn l) = (findBlock k l).map fn := by
  induction l <;> first | grind [findBlock, updBlock] | grind (splits := 20) [findBlock, updBlock, Option.isSome]
theorem Z6 (k j : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ e, (fn e).blockId = e.blockId) (h : j ≠ k) : findBlock j (updBlock k fn l) = findBlock j l := by
  induction l <;> first | grind [findBlock, updBlock] | grind (splits := 20) [findBlock, updBlock, Option.isSome]
theorem Z7 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (hf : ∀ e, (fn e).blockId = e.blockId) (hn : NoDupBlocks l) (h : x ∈ updBlock k fn l) : (x ∈ l ∧ x.blockId ≠ k) ∨ ∃ e, findBlock k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findBlock, updBlock, NoDupBlocks, Z4, Z0] | grind (splits := 20) [findBlock, updBlock, NoDupBlocks, Z4, Z0, Option.isSome]
theorem Z8 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : countIsolatedBlocks (updBlock k fn l) + ((if e.isolated then 1 else 0)) = countIsolatedBlocks l + ((if (fn e).isolated then 1 else 0)) := by
  induction l <;> first | grind [findBlock, updBlock, countIsolatedBlocks] | grind (splits := 20) [findBlock, updBlock, countIsolatedBlocks, Option.isSome]
theorem Z9 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : countOfflinedBlocks (updBlock k fn l) + ((if e.offlined then 1 else 0)) = countOfflinedBlocks l + ((if (fn e).offlined then 1 else 0)) := by
  induction l <;> first | grind [findBlock, updBlock, countOfflinedBlocks] | grind (splits := 20) [findBlock, updBlock, countOfflinedBlocks, Option.isSome]
theorem Z10 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : sumBlockUsed (updBlock k fn l) + (e.usedPages) = sumBlockUsed l + ((fn e).usedPages) := by
  induction l <;> first | grind [findBlock, updBlock, sumBlockUsed] | grind (splits := 20) [findBlock, updBlock, sumBlockUsed, Option.isSome]
theorem Z11 (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : ((if e.isolated then 1 else 0)) ≤ countIsolatedBlocks l := by
  induction l <;> first | grind [findBlock, countIsolatedBlocks] | grind (splits := 20) [findBlock, countIsolatedBlocks, Option.isSome]
theorem Z12 (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : ((if e.offlined then 1 else 0)) ≤ countOfflinedBlocks l := by
  induction l <;> first | grind [findBlock, countOfflinedBlocks] | grind (splits := 20) [findBlock, countOfflinedBlocks, Option.isSome]
theorem Z13 (k : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : (e.usedPages) ≤ sumBlockUsed l := by
  induction l <;> first | grind [findBlock, sumBlockUsed] | grind (splits := 20) [findBlock, sumBlockUsed, Option.isSome]
theorem Z14 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) : (updBlock k fn l).length = l.length := by
  induction l <;> first | grind [updBlock] | grind (splits := 20) [updBlock, Option.isSome]
theorem Z15 (k : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ e, (fn e).blockId = e.blockId) (h : NoDupBlocks l) : NoDupBlocks (updBlock k fn l) := by
  induction l <;> first | grind [updBlock, NoDupBlocks, Z0, Z4] | grind (splits := 20) [updBlock, NoDupBlocks, Z0, Z4, Option.isSome]
theorem Z16 (l m : List PageBlock) : countIsolatedBlocks (l ++ m) = countIsolatedBlocks l + countIsolatedBlocks m := by
  induction l <;> first | grind [countIsolatedBlocks] | grind (splits := 20) [countIsolatedBlocks, Option.isSome]
theorem Z17 (l m : List PageBlock) : countOfflinedBlocks (l ++ m) = countOfflinedBlocks l + countOfflinedBlocks m := by
  induction l <;> first | grind [countOfflinedBlocks] | grind (splits := 20) [countOfflinedBlocks, Option.isSome]
theorem Z18 (l m : List PageBlock) : sumBlockUsed (l ++ m) = sumBlockUsed l + sumBlockUsed m := by
  induction l <;> first | grind [sumBlockUsed] | grind (splits := 20) [sumBlockUsed, Option.isSome]
theorem Z19 (l : List PageBlock) (a : PageBlock) (h : NoDupBlocks l) (h2 : ∀ x ∈ l, x.blockId ≠ a.blockId) : NoDupBlocks (l ++ [a]) := by
  induction l <;> first | grind [NoDupBlocks] | grind (splits := 20) [NoDupBlocks, Option.isSome]
theorem Z20 (l m : List PageBlock) : NoDupBlocks (l ++ m) ↔ NoDupBlocks l ∧ NoDupBlocks m ∧ ∀ x ∈ l, ∀ y ∈ m, x.blockId ≠ y.blockId := by
  induction l <;> first | grind [NoDupBlocks] | grind (splits := 20) [NoDupBlocks, Option.isSome]
theorem Z21 (bid : Nat) (l : List PageBlock) (x : PageBlock) (h : findBlock bid l = some x) : x ∈ l ∧ (x.blockId == bid) := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem Z22 (bid : Nat) (l : List PageBlock) (h : findBlock bid l = none) : ∀ x ∈ l, ¬(x.blockId == bid) := by
  induction l <;> first | grind [findBlock] | grind (splits := 20) [findBlock, Option.isSome]
theorem Z23  (l m : List PageBlock) : countIsolatedBlocks  (l ++ m) = countIsolatedBlocks  l + countIsolatedBlocks  m := by
  induction l <;> first | grind [countIsolatedBlocks] | grind (splits := 20) [countIsolatedBlocks, Option.isSome]
theorem Z24  (l m : List PageBlock) : countOfflinedBlocks  (l ++ m) = countOfflinedBlocks  l + countOfflinedBlocks  m := by
  induction l <;> first | grind [countOfflinedBlocks] | grind (splits := 20) [countOfflinedBlocks, Option.isSome]
theorem Z25  (l m : List PageBlock) : sumBlockUsed  (l ++ m) = sumBlockUsed  l + sumBlockUsed  m := by
  induction l <;> first | grind [sumBlockUsed] | grind (splits := 20) [sumBlockUsed, Option.isSome]
theorem Z26 (l : List PageBlock) : (NoDupBlocks l) ↔ (l.map (·.blockId)).Nodup := by
  induction l with
  | nil => simp [NoDupBlocks]
  | cons a0 t ih => simp only [NoDupBlocks, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z27 (a : PageBlock) (l : List PageBlock) (h : NoDupBlocks l) (h2 : ∀ x ∈ l, x.blockId ≠ a.blockId) : NoDupBlocks (l ++ [a]) := by
  rw [Z26] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z28 (bid : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf_fn : ∀ x, (fn x).blockId = x.blockId) : ((updBlock bid fn l).map (·.blockId)).Sublist (l.map (·.blockId)) := by
  induction l with
  | nil => simp [updBlock]
  | cons a0 t ih =>
    simp only [updBlock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z29 (bid : Nat) (fn : PageBlock → PageBlock) (l : List PageBlock) (hf_fn : ∀ x, (fn x).blockId = x.blockId) (h : NoDupBlocks l) : NoDupBlocks (updBlock bid fn l) := by
  rw [Z26] at h ⊢; exact h.sublist (Z28 bid fn l hf_fn)
theorem Z30  (k0 : Nat) (l0 : List PageBlock) (e0 : PageBlock) (h : findBlock k0 l0 = some e0) : (if e0.isolated then 1 else 0) ≤ countIsolatedBlocks l0 := by
  induction l0 with
  | nil => simp [findBlock] at h
  | cons a0 t0 ih =>
    simp only [findBlock] at h; split at h
    · cases h; simp only [countIsolatedBlocks]; omega
    · have := ih h; simp only [countIsolatedBlocks]; omega
theorem Z31  (k0 : Nat) (l0 : List PageBlock) (e0 : PageBlock) (h : findBlock k0 l0 = some e0) : (if e0.offlined then 1 else 0) ≤ countOfflinedBlocks l0 := by
  induction l0 with
  | nil => simp [findBlock] at h
  | cons a0 t0 ih =>
    simp only [findBlock] at h; split at h
    · cases h; simp only [countOfflinedBlocks]; omega
    · have := ih h; simp only [countOfflinedBlocks]; omega
theorem Z32  (k0 : Nat) (l0 : List PageBlock) (e0 : PageBlock) (h : findBlock k0 l0 = some e0) : e0.usedPages ≤ sumBlockUsed l0 := by
  induction l0 with
  | nil => simp [findBlock] at h
  | cons a0 t0 ih =>
    simp only [findBlock] at h; split at h
    · cases h; simp only [sumBlockUsed]; omega
    · have := ih h; simp only [sumBlockUsed]; omega
theorem Z33 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z34 (l : List PageBlock) (hn : NoDupBlocks l) (x y : PageBlock) (hx : x ∈ l) (hy : y ∈ l) (e : x.blockId = y.blockId) : x = y := by
  rw [Z26] at hn; exact Z33 _ l hn x y hx hy e
theorem Z35 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (x : PageBlock) (h : x ∈ updBlock bid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.blockId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBlock] at h
  | cons a0 t ih => simp only [updBlock] at h; grind
theorem Z36 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (h : ∀ y ∈ l, y.blockId ≠ bid0) : updBlock bid0 fn0 l = l := by
  induction l with
  | nil => simp [updBlock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updBlock, *]
theorem Z37 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hn : (l.map (·.blockId)).Nodup) (x : PageBlock) (h : x ∈ updBlock bid0 fn0 l) : (x ∈ l ∧ x.blockId ≠ bid0) ∨ ∃ y ∈ l, y.blockId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updBlock] at h
  | cons a0 t ih => have hz := Z36 bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updBlock] at h; grind
theorem Z38  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : (l.map (·.blockId)).Nodup) (hm : e ∈ l) (hk : e.blockId = bid0) : countIsolatedBlocks  (updBlock bid0 fn0 l) + countIsolatedBlocks  [e] = countIsolatedBlocks  l + countIsolatedBlocks  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z36 bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlock, countIsolatedBlocks, w, hk]; try omega
    · have := i g; have c : ¬ (a0.blockId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlock, countIsolatedBlocks, c] at *; omega
theorem Z39  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupBlocks l) (hm : e ∈ l) (hk : e.blockId = bid0) : countIsolatedBlocks  (updBlock bid0 fn0 l) + countIsolatedBlocks  [e] = countIsolatedBlocks  l + countIsolatedBlocks  [fn0 e] := by
  rw [Z26] at hn; exact Z38 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z39 => countIsolatedBlocks  (updBlock bid0 fn0 l), e ∈ l
theorem Z40  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : (l.map (·.blockId)).Nodup) (hm : e ∈ l) (hk : e.blockId = bid0) : countOfflinedBlocks  (updBlock bid0 fn0 l) + countOfflinedBlocks  [e] = countOfflinedBlocks  l + countOfflinedBlocks  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z36 bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlock, countOfflinedBlocks, w, hk]; try omega
    · have := i g; have c : ¬ (a0.blockId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlock, countOfflinedBlocks, c] at *; omega
theorem Z41  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupBlocks l) (hm : e ∈ l) (hk : e.blockId = bid0) : countOfflinedBlocks  (updBlock bid0 fn0 l) + countOfflinedBlocks  [e] = countOfflinedBlocks  l + countOfflinedBlocks  [fn0 e] := by
  rw [Z26] at hn; exact Z40 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z41 => countOfflinedBlocks  (updBlock bid0 fn0 l), e ∈ l
theorem Z42  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : (l.map (·.blockId)).Nodup) (hm : e ∈ l) (hk : e.blockId = bid0) : sumBlockUsed  (updBlock bid0 fn0 l) + sumBlockUsed  [e] = sumBlockUsed  l + sumBlockUsed  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z36 bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updBlock, sumBlockUsed, w, hk]; try omega
    · have := i g; have c : ¬ (a0.blockId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updBlock, sumBlockUsed, c] at *; omega
theorem Z43  (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e : PageBlock) (hn : NoDupBlocks l) (hm : e ∈ l) (hk : e.blockId = bid0) : sumBlockUsed  (updBlock bid0 fn0 l) + sumBlockUsed  [e] = sumBlockUsed  l + sumBlockUsed  [fn0 e] := by
  rw [Z26] at hn; exact Z42 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z43 => sumBlockUsed  (updBlock bid0 fn0 l), e ∈ l
theorem Z44 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) : findBlock bid0 (updBlock bid0 fn0 l) = (findBlock bid0 l).map fn0 := by
  induction l with
  | nil => simp [updBlock, findBlock]
  | cons a0 t ih => by_cases c : a0.blockId = bid0 <;> simp [updBlock, findBlock, c, hf, ih]
theorem Z45 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (j : Nat) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hj : j ≠ bid0) : findBlock j (updBlock bid0 fn0 l) = findBlock j l := by
  induction l with
  | nil => simp [updBlock, findBlock]
  | cons a0 t ih => by_cases c : a0.blockId = bid0 <;> by_cases c2 : a0.blockId = j <;> first | (simp [updBlock, findBlock, c, c2, hf, ih]; done) | (simp [updBlock, findBlock, c, c2, hf, ih] <;> simp_all; done) | grind [updBlock, findBlock]
theorem Z46 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (y : PageBlock) (hn : NoDupBlocks l) (h : y ∈ l) : (y ∈ updBlock bid0 fn0 l ∧ y.blockId ≠ bid0) ∨ (fn0 y ∈ updBlock bid0 fn0 l ∧ y.blockId = bid0) := by
  rw [Z26] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z36 bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.blockId = bid0
      · exact Or.inr ⟨by simp [updBlock, c], c⟩
      · exact Or.inl ⟨by simp [updBlock, c], c⟩
    · by_cases c : a0.blockId = bid0
      · have e : y.blockId ≠ bid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updBlock, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updBlock, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updBlock, c, q.1], q.2⟩
grind_pattern Z46 => updBlock bid0 fn0 l, y ∈ l
theorem Z47 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (e x : PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hn : NoDupBlocks l) (hm : e ∈ l) (hk : e.blockId = bid0) (h : x ∈ updBlock bid0 fn0 l) : (x ∈ l ∧ x.blockId ≠ bid0) ∨ x = fn0 e := by
  have q := hn; rw [Z26] at q
  rcases Z37 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z34 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z47 => x ∈ updBlock bid0 fn0 l, e ∈ l
theorem Z48 (bid0 : Nat) (fn0 : PageBlock → PageBlock) (l : List PageBlock) (hf : ∀ y, (fn0 y).blockId = y.blockId) (hn : NoDupBlocks l) (x : PageBlock) (h : x ∈ updBlock bid0 fn0 l) : (x ∈ l ∧ x.blockId ≠ bid0) ∨ ∃ y ∈ l, y.blockId = bid0 ∧ x = fn0 y := by
  rw [Z26] at hn; exact Z37 (hf := hf) (hn := hn) (h := h) ..
theorem Z49 (bid0 : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock bid0 l = some e) : e ∈ l ∧ (e.blockId == bid0) := by
  induction l generalizing e with
  | nil => simp [findBlock] at h
  | cons a0 t ih => first | grind [findBlock] | (simp only [findBlock] at h; (repeat' split at h) <;> grind)
grind_pattern Z49 => findBlock bid0 l, some e
theorem Z50 (bid0 : Nat) (l : List PageBlock) (e : PageBlock) (h : findBlock bid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBlock] at h
  | cons a0 t ih => first | grind [findBlock] | (simp only [findBlock] at h; (repeat' split at h) <;> grind)
theorem Z51  (l : List PageBlock) (e : PageBlock) (h : e ∈ l) : countIsolatedBlocks  [e] ≤ countIsolatedBlocks  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countIsolatedBlocks]; omega
                    · have := ih g; simp only [countIsolatedBlocks] at *; omega
grind_pattern Z51 => countIsolatedBlocks  l, e ∈ l
theorem Z52  (l : List PageBlock) (e : PageBlock) (h : e ∈ l) : countOfflinedBlocks  [e] ≤ countOfflinedBlocks  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countOfflinedBlocks]; omega
                    · have := ih g; simp only [countOfflinedBlocks] at *; omega
grind_pattern Z52 => countOfflinedBlocks  l, e ∈ l
theorem Z53  (l : List PageBlock) (e : PageBlock) (h : e ∈ l) : sumBlockUsed  [e] ≤ sumBlockUsed  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBlockUsed]; omega
                    · have := ih g; simp only [sumBlockUsed] at *; omega
grind_pattern Z53 => sumBlockUsed  l, e ∈ l
theorem Z54 (l : List PageBlock) : NoDupBlocks l ↔ l.Pairwise (fun uu vv => uu.blockId ≠ vv.blockId) := by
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
theorem Z55 (l m : List PageBlock) (h : m.Sublist l) (h2 : NoDupBlocks l) : NoDupBlocks m := by
  rw [Z54] at *; exact h2.sublist h
theorem Z56 (l : List PageBlock) (h : NoDupBlocks l) : NoDupBlocks l.tail := Z55 _ _ (List.tail_sublist _) h
theorem Z57 (l : List PageBlock) (h : NoDupBlocks l) : NoDupBlocks l.dropLast := Z55 _ _ (List.dropLast_sublist _) h

theorem foz (j k : Nat) (f : PageBlock → PageBlock) (hf : ∀ x, (f x).blockId = x.blockId) (l : List PageBlock) (h : j ≠ k) : findBlock j (updBlock k f l) = findBlock j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updBlock]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.blockId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findBlock, hf, if_neg z]
                   · simp only [findBlock, ih]
theorem fqz (k : Nat) (f : PageBlock → PageBlock) (hf : ∀ x, (f x).blockId = x.blockId) (l : List PageBlock) (e : PageBlock) (h : findBlock k l = some e) : findBlock k (updBlock k f l) = some (f e) := by
  induction l with
  | nil => simp [findBlock] at h
  | cons a t ih => simp only [findBlock] at h; simp only [updBlock]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findBlock, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findBlock, if_neg c]; exact ih h

theorem fmz (k : Nat) (l : List PageBlock) (v : PageBlock) (h : findBlock k l = some v) : v ∈ l ∧ v.blockId = k := by
  induction l with
  | nil => simp [findBlock] at h
  | cons a t ih => simp only [findBlock] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem apz (k : Nat) (a v : PageBlock) (l : List PageBlock) (h : findBlock k l = some v) : findBlock k (l ++ [a]) = some v := by
  induction l with
  | nil => simp [findBlock] at h
  | cons b t ih => simp only [List.cons_append, findBlock] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem fzz (s : PageIsolState) (op : PageIsolOp) (k : Nat) (v : PageBlock) (hv : ValidPageIsol s) (hp : v.offlined = true) (h : findBlock k s.blocks = some v) : findBlock k (stepPageIsol s op).blocks = some v := by
  have hm := fmz _ _ _ h
  cases op <;> simp only [stepPageIsol] <;> (repeat' split) <;> first | exact h | exact apz _ _ _ _ h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findBlock]; split <;> simp_all; done) | (simp only [ValidPageIsol] at hv; grind [findBlock])


set_option maxHeartbeats 0 in
theorem Z58 (s : PageIsolState) (op : PageIsolOp) (h : ValidPageIsol s) : ValidPageIsol (stepPageIsol s op) := by
  have hv0 := h
  simp only [ValidPageIsol] at h
  cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPageIsol]); (repeat' apply And.intro)))
  · omega
  · grind []
  · grind [NoDupBlocks, Z19, Z20, Z27, Z56, Z57]
  · grind []
  · grind [countIsolatedBlocks, Z16, Z23]
  · grind [countOfflinedBlocks, Z17, Z24]
  · grind [sumBlockUsed, Z18, Z25]
  · omega
  · omega
  · omega
  · omega
  · grind [findBlock, updBlock, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z14, Z15, Z19, Z20, Z21, Z22, Z27, Z29, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · grind [findBlock, updBlock, Z0, Z1, Z2, Z4, Z5, Z6, Z14, Z21, Z22, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countIsolatedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z11, Z14, Z16, Z21, Z22, Z23, Z30, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countOfflinedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z12, Z14, Z17, Z21, Z22, Z24, Z31, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, sumBlockUsed, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z13, Z14, Z18, Z21, Z22, Z25, Z32, Z35, Z44, Z45, Z50]
  · omega
  · omega
  · omega
  · omega
  · grind [findBlock, updBlock, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z14, Z15, Z19, Z20, Z21, Z22, Z27, Z29, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · grind [findBlock, updBlock, Z0, Z1, Z2, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z14, Z15, Z21, Z22, Z29, Z35, Z44, Z45, Z48, Z50]
  · grind [findBlock, updBlock, countIsolatedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z11, Z14, Z16, Z21, Z22, Z23, Z30, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countOfflinedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z12, Z14, Z17, Z21, Z22, Z24, Z31, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, sumBlockUsed, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z13, Z14, Z18, Z21, Z22, Z25, Z32, Z35, Z44, Z45, Z50]
  · grind [findBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, Z0, Z1, Z2, Z21, Z22, Z50]
  · omega
  · omega
  · omega
  · grind [findBlock, updBlock, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z14, Z15, Z19, Z20, Z21, Z22, Z27, Z29, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · grind [findBlock, updBlock, Z0, Z1, Z2, Z4, Z5, Z6, Z14, Z21, Z22, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countIsolatedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z11, Z14, Z16, Z21, Z22, Z23, Z30, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countOfflinedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z12, Z14, Z17, Z21, Z22, Z24, Z31, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, sumBlockUsed, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z13, Z14, Z18, Z21, Z22, Z25, Z32, Z35, Z44, Z45, Z50]
  · omega
  · omega
  · omega
  · omega
  · grind [findBlock, updBlock, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z14, Z15, Z19, Z20, Z21, Z22, Z27, Z29, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · grind [findBlock, updBlock, Z0, Z1, Z2, Z4, Z5, Z6, Z14, Z21, Z22, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countIsolatedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z11, Z14, Z16, Z21, Z22, Z23, Z30, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countOfflinedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z12, Z14, Z17, Z21, Z22, Z24, Z31, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, sumBlockUsed, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z13, Z14, Z18, Z21, Z22, Z25, Z32, Z35, Z44, Z45, Z50]
  · omega
  · grind [findBlock, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z21, Z22, Z30, Z31, Z32, Z44, Z45, Z50]
  · omega
  · omega
  · grind [findBlock, updBlock, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z14, Z15, Z19, Z20, Z21, Z22, Z27, Z29, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · grind [findBlock, updBlock, Z0, Z1, Z2, Z4, Z5, Z6, Z14, Z21, Z22, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countIsolatedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z11, Z14, Z16, Z21, Z22, Z23, Z30, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, countOfflinedBlocks, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z12, Z14, Z17, Z21, Z22, Z24, Z31, Z35, Z44, Z45, Z50]
  · grind [findBlock, updBlock, sumBlockUsed, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z13, Z14, Z18, Z21, Z22, Z25, Z32, Z35, Z44, Z45, Z50]
  · omega
  · grind [findBlock, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z21, Z22, Z30, Z31, Z32, Z44, Z45, Z50]
  · omega
theorem Z59 (ops : List PageIsolOp) : ∀ s, ValidPageIsol s → ValidPageIsol (runPageIsol s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z58 s a h)
theorem Z60  : ValidPageIsol (initPageIsol ) := by
  first | (simp [ValidPageIsol, initPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done) | grind [ValidPageIsol, initPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57] | (simp [ValidPageIsol, initPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; omega)
theorem Z61  (ops : List PageIsolOp) : ValidPageIsol (runPageIsol (initPageIsol ) ops) := Z59 ops _ (Z60 )
grind_pattern Z61 => runPageIsol (initPageIsol ) ops

theorem fzr (k : Nat) (v : PageBlock) (hp : v.offlined = true) (ops : List PageIsolOp) : ∀ s : PageIsolState, ValidPageIsol s → findBlock k s.blocks = some v → findBlock k (runPageIsol s ops).blocks = some v := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o r ih => intro s hv h; exact ih _ (Z58 s o hv) (fzz s o k v hv hp h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z59)); apply And.intro) | intro _)
  · (with_reducible apply Z59; first | (simp [ValidPageIsol, initPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done) | grind [ValidPageIsol, initPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57] | (simp [ValidPageIsol, initPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; omega))
  · grind [ValidPageIsol, stepPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · grind [ValidPageIsol, stepPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · grind [ValidPageIsol, stepPageIsol, findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]
  · (simp_all [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, initPageIsol, stepPageIsol, runPageIsol, NoDupBlocks, ValidPageIsol, pageIsolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done)
  · (simp_all [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, initPageIsol, stepPageIsol, runPageIsol, NoDupBlocks, ValidPageIsol, pageIsolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done)
  · (simp_all [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, initPageIsol, stepPageIsol, runPageIsol, NoDupBlocks, ValidPageIsol, pageIsolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done)
  · (simp_all [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, initPageIsol, stepPageIsol, runPageIsol, NoDupBlocks, ValidPageIsol, pageIsolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done)
  · (simp_all [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, initPageIsol, stepPageIsol, runPageIsol, NoDupBlocks, ValidPageIsol, pageIsolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done)
  · (simp_all [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, initPageIsol, stepPageIsol, runPageIsol, NoDupBlocks, ValidPageIsol, pageIsolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]; done)
  · rename_i A0 A1 A2 A3 A4 A5 A6
    exact fzr _ _ A6 A1 A0 A4 A5
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPageIsol]) <;> (repeat' split) <;> first | rfl | grind [findBlock, updBlock, countIsolatedBlocks, countOfflinedBlocks, sumBlockUsed, NoDupBlocks, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z27, Z29, Z30, Z31, Z32, Z35, Z44, Z45, Z48, Z50, Z56, Z57]))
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
