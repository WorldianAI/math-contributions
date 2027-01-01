/-
  AutoPrize (autoprize.org), problem linux-mm-dmapool-slab-block-freelist-destroy-safety
  Accepted 2026-12-31, proof id 60758, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : e ∈ l ∧ e.pageId = k := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem Z1 (k : Nat) (l : List DmaPage) (h : findDmaPage k l = none) : ∀ e ∈ l, e.pageId ≠ k := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem Z2 (k : Nat) (l : List DmaPage) (h : (findDmaPage k l).isSome = false) : findDmaPage k l = none := by
  induction l <;> first | grind [findDmaPage, Option.isSome] | grind (splits := 20) [findDmaPage, Option.isSome, Option.isSome]
theorem Z3 (l : List DmaPage) (e : DmaPage) (hn : NoDupDmaPages l) (h : e ∈ l) : findDmaPage e.pageId l = some e := by
  induction l <;> first | grind [findDmaPage, NoDupDmaPages] | grind (splits := 20) [findDmaPage, NoDupDmaPages, Option.isSome]
theorem Z4 (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (x : DmaPage) (h : x ∈ updDmaPage k fn l) : x ∈ l ∨ ∃ e, findDmaPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDmaPage, updDmaPage] | grind (splits := 20) [findDmaPage, updDmaPage, Option.isSome]
theorem Z5 (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ e, (fn e).pageId = e.pageId) : findDmaPage k (updDmaPage k fn l) = (findDmaPage k l).map fn := by
  induction l <;> first | grind [findDmaPage, updDmaPage] | grind (splits := 20) [findDmaPage, updDmaPage, Option.isSome]
theorem Z6 (k j : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ e, (fn e).pageId = e.pageId) (h : j ≠ k) : findDmaPage j (updDmaPage k fn l) = findDmaPage j l := by
  induction l <;> first | grind [findDmaPage, updDmaPage] | grind (splits := 20) [findDmaPage, updDmaPage, Option.isSome]
theorem Z7 (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (x : DmaPage) (hf : ∀ e, (fn e).pageId = e.pageId) (hn : NoDupDmaPages l) (h : x ∈ updDmaPage k fn l) : (x ∈ l ∧ x.pageId ≠ k) ∨ ∃ e, findDmaPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDmaPage, updDmaPage, NoDupDmaPages, Z4, Z0] | grind (splits := 20) [findDmaPage, updDmaPage, NoDupDmaPages, Z4, Z0, Option.isSome]
theorem Z8 (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : sumInUse (updDmaPage k fn l) + (e.inUse) = sumInUse l + ((fn e).inUse) := by
  induction l <;> first | grind [findDmaPage, updDmaPage, sumInUse] | grind (splits := 20) [findDmaPage, updDmaPage, sumInUse, Option.isSome]
theorem Z9 (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : sumFree (updDmaPage k fn l) + (e.freeBlocks) = sumFree l + ((fn e).freeBlocks) := by
  induction l <;> first | grind [findDmaPage, updDmaPage, sumFree] | grind (splits := 20) [findDmaPage, updDmaPage, sumFree, Option.isSome]
theorem Z10 (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : (e.inUse) ≤ sumInUse l := by
  induction l <;> first | grind [findDmaPage, sumInUse] | grind (splits := 20) [findDmaPage, sumInUse, Option.isSome]
theorem Z11 (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : (e.freeBlocks) ≤ sumFree l := by
  induction l <;> first | grind [findDmaPage, sumFree] | grind (splits := 20) [findDmaPage, sumFree, Option.isSome]
theorem Z12 (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : sumInUse (removeDmaPage k l) + (e.inUse) = sumInUse l := by
  induction l <;> first | grind [findDmaPage, removeDmaPage, sumInUse] | grind (splits := 20) [findDmaPage, removeDmaPage, sumInUse, Option.isSome]
theorem Z13 (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : sumFree (removeDmaPage k l) + (e.freeBlocks) = sumFree l := by
  induction l <;> first | grind [findDmaPage, removeDmaPage, sumFree] | grind (splits := 20) [findDmaPage, removeDmaPage, sumFree, Option.isSome]
theorem Z14 (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : (removeDmaPage k l).length + 1 = l.length := by
  induction l <;> first | grind [findDmaPage, removeDmaPage] | grind (splits := 20) [findDmaPage, removeDmaPage, Option.isSome]
theorem Z15 (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) : (updDmaPage k fn l).length = l.length := by
  induction l <;> first | grind [updDmaPage] | grind (splits := 20) [updDmaPage, Option.isSome]
theorem Z16 (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ e, (fn e).pageId = e.pageId) (h : NoDupDmaPages l) : NoDupDmaPages (updDmaPage k fn l) := by
  induction l <;> first | grind [updDmaPage, NoDupDmaPages, Z0, Z4] | grind (splits := 20) [updDmaPage, NoDupDmaPages, Z0, Z4, Option.isSome]
theorem Z17 (k : Nat) (l : List DmaPage) (x : DmaPage) (h : x ∈ removeDmaPage k l) : x ∈ l := by
  induction l <;> first | grind [removeDmaPage] | grind (splits := 20) [removeDmaPage, Option.isSome]
theorem Z18 (k : Nat) (l : List DmaPage) (h : NoDupDmaPages l) : NoDupDmaPages (removeDmaPage k l) := by
  induction l <;> first | grind [removeDmaPage, NoDupDmaPages, Z17] | grind (splits := 20) [removeDmaPage, NoDupDmaPages, Z17, Option.isSome]
theorem Z19 (k : Nat) (l : List DmaPage) (x : DmaPage) (hn : NoDupDmaPages l) (h : x ∈ removeDmaPage k l) : x.pageId ≠ k := by
  induction l <;> first | grind [removeDmaPage, NoDupDmaPages, Z17] | grind (splits := 20) [removeDmaPage, NoDupDmaPages, Z17, Option.isSome]
theorem Z20 (l m : List DmaPage) : sumInUse (l ++ m) = sumInUse l + sumInUse m := by
  induction l <;> first | grind [sumInUse] | grind (splits := 20) [sumInUse, Option.isSome]
theorem Z21 (l m : List DmaPage) : sumFree (l ++ m) = sumFree l + sumFree m := by
  induction l <;> first | grind [sumFree] | grind (splits := 20) [sumFree, Option.isSome]
theorem Z22 (l : List DmaPage) (a : DmaPage) (h : NoDupDmaPages l) (h2 : ∀ x ∈ l, x.pageId ≠ a.pageId) : NoDupDmaPages (l ++ [a]) := by
  induction l <;> first | grind [NoDupDmaPages] | grind (splits := 20) [NoDupDmaPages, Option.isSome]
theorem Z23 (l m : List DmaPage) : NoDupDmaPages (l ++ m) ↔ NoDupDmaPages l ∧ NoDupDmaPages m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pageId ≠ y.pageId := by
  induction l <;> first | grind [NoDupDmaPages] | grind (splits := 20) [NoDupDmaPages, Option.isSome]
theorem Z24 (pid : Nat) (l : List DmaPage) (x : DmaPage) (h : findDmaPage pid l = some x) : x ∈ l ∧ (x.pageId == pid) := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem Z25 (pid : Nat) (l : List DmaPage) (h : findDmaPage pid l = none) : ∀ x ∈ l, ¬(x.pageId == pid) := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem Z26 (pid : Nat) (l : List DmaPage) (x : DmaPage) (h : x ∈ removeDmaPage pid l) : x ∈ l := by
  induction l <;> first | grind [removeDmaPage] | grind (splits := 20) [removeDmaPage, Option.isSome]
theorem Z27 (pid : Nat) (l : List DmaPage) (x : DmaPage) (h : x ∈ l) (hc : ¬(x.pageId == pid)) : x ∈ removeDmaPage pid l := by
  induction l <;> first | grind [removeDmaPage] | grind (splits := 20) [removeDmaPage, Option.isSome]
theorem Z28 (pid : Nat) (l : List DmaPage) (h : (findDmaPage pid l).isSome = true) : (removeDmaPage pid l).length + 1 = l.length := by
  induction l <;> first | grind [removeDmaPage, findDmaPage, Option.isSome] | grind (splits := 20) [removeDmaPage, findDmaPage, Option.isSome, Option.isSome]
theorem Z29  (l m : List DmaPage) : sumInUse  (l ++ m) = sumInUse  l + sumInUse  m := by
  induction l <;> first | grind [sumInUse] | grind (splits := 20) [sumInUse, Option.isSome]
theorem Z30  (l m : List DmaPage) : sumFree  (l ++ m) = sumFree  l + sumFree  m := by
  induction l <;> first | grind [sumFree] | grind (splits := 20) [sumFree, Option.isSome]
theorem Z31 (k : Nat) (l : List DmaPage) (h : ∀ e ∈ l, e.pageId ≠ k) : removeDmaPage k l = l := by
  induction l <;> first | grind [removeDmaPage] | grind (splits := 20) [removeDmaPage, Option.isSome]
theorem Z32 (k : Nat) (l : List DmaPage) (e : DmaPage) (h : NoDupDmaPages l) (h2 : findDmaPage k l = some e) : (removeDmaPage k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupDmaPages, removeDmaPage, findDmaPage, Z31] | grind (splits := 20) [NoDupDmaPages, removeDmaPage, findDmaPage, Z31, Option.isSome]
theorem Z33 (l : List DmaPage) : (NoDupDmaPages l) ↔ (l.map (·.pageId)).Nodup := by
  induction l with
  | nil => simp [NoDupDmaPages]
  | cons a0 t ih => simp only [NoDupDmaPages, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z34 (a : DmaPage) (l : List DmaPage) (h : NoDupDmaPages l) (h2 : ∀ x ∈ l, x.pageId ≠ a.pageId) : NoDupDmaPages (l ++ [a]) := by
  rw [Z33] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z35 (pid : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf_fn : ∀ x, (fn x).pageId = x.pageId) : ((updDmaPage pid fn l).map (·.pageId)).Sublist (l.map (·.pageId)) := by
  induction l with
  | nil => simp [updDmaPage]
  | cons a0 t ih =>
    simp only [updDmaPage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z36 (pid : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf_fn : ∀ x, (fn x).pageId = x.pageId) (h : NoDupDmaPages l) : NoDupDmaPages (updDmaPage pid fn l) := by
  rw [Z33] at h ⊢; exact h.sublist (Z35 pid fn l hf_fn)
theorem Z37 (pid : Nat) (l : List DmaPage) : ((removeDmaPage pid l).map (·.pageId)).Sublist (l.map (·.pageId)) := by
  induction l with
  | nil => simp [removeDmaPage]
  | cons a0 t ih =>
    simp only [removeDmaPage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z38 (pid : Nat) (l : List DmaPage) (h : NoDupDmaPages l) : NoDupDmaPages (removeDmaPage pid l) := by
  rw [Z33] at h ⊢; exact h.sublist (Z37 pid l)
theorem Z39  (k0 : Nat) (l0 : List DmaPage) (e0 : DmaPage) (h : findDmaPage k0 l0 = some e0) : e0.inUse ≤ sumInUse l0 := by
  induction l0 with
  | nil => simp [findDmaPage] at h
  | cons a0 t0 ih =>
    simp only [findDmaPage] at h; split at h
    · cases h; simp only [sumInUse]; omega
    · have := ih h; simp only [sumInUse]; omega
theorem Z40  (k0 : Nat) (l0 : List DmaPage) (e0 : DmaPage) (h : findDmaPage k0 l0 = some e0) : sumInUse (removeDmaPage k0 l0) + e0.inUse = sumInUse l0 := by
  induction l0 with
  | nil => simp [findDmaPage] at h
  | cons a0 t0 ih =>
    simp only [findDmaPage] at h; simp only [removeDmaPage]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumInUse]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumInUse]; omega
theorem Z41  (k0 : Nat) (l0 : List DmaPage) (e0 : DmaPage) (h : findDmaPage k0 l0 = some e0) : e0.freeBlocks ≤ sumFree l0 := by
  induction l0 with
  | nil => simp [findDmaPage] at h
  | cons a0 t0 ih =>
    simp only [findDmaPage] at h; split at h
    · cases h; simp only [sumFree]; omega
    · have := ih h; simp only [sumFree]; omega
theorem Z42  (k0 : Nat) (l0 : List DmaPage) (e0 : DmaPage) (h : findDmaPage k0 l0 = some e0) : sumFree (removeDmaPage k0 l0) + e0.freeBlocks = sumFree l0 := by
  induction l0 with
  | nil => simp [findDmaPage] at h
  | cons a0 t0 ih =>
    simp only [findDmaPage] at h; simp only [removeDmaPage]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumFree]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumFree]; omega
theorem Z43 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z44 (l : List DmaPage) (hn : NoDupDmaPages l) (x y : DmaPage) (hx : x ∈ l) (hy : y ∈ l) (e : x.pageId = y.pageId) : x = y := by
  rw [Z33] at hn; exact Z43 _ l hn x y hx hy e
theorem Z45 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (x : DmaPage) (h : x ∈ updDmaPage pid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pageId = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updDmaPage] at h
  | cons a0 t ih => simp only [updDmaPage] at h; grind
theorem Z46 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (h : ∀ y ∈ l, y.pageId ≠ pid0) : updDmaPage pid0 fn0 l = l := by
  induction l with
  | nil => simp [updDmaPage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updDmaPage, *]
theorem Z47 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ y, (fn0 y).pageId = y.pageId) (hn : (l.map (·.pageId)).Nodup) (x : DmaPage) (h : x ∈ updDmaPage pid0 fn0 l) : (x ∈ l ∧ x.pageId ≠ pid0) ∨ ∃ y ∈ l, y.pageId = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updDmaPage] at h
  | cons a0 t ih => have hz := Z46 pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updDmaPage] at h; grind
theorem Z48  (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (hn : (l.map (·.pageId)).Nodup) (hm : e ∈ l) (hk : e.pageId = pid0) : sumInUse  (updDmaPage pid0 fn0 l) + sumInUse  [e] = sumInUse  l + sumInUse  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z46 pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updDmaPage, sumInUse, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pageId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updDmaPage, sumInUse, c] at *; omega
theorem Z49  (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (hn : NoDupDmaPages l) (hm : e ∈ l) (hk : e.pageId = pid0) : sumInUse  (updDmaPage pid0 fn0 l) + sumInUse  [e] = sumInUse  l + sumInUse  [fn0 e] := by
  rw [Z33] at hn; exact Z48 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z49 => sumInUse  (updDmaPage pid0 fn0 l), e ∈ l
theorem Z50  (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (hn : (l.map (·.pageId)).Nodup) (hm : e ∈ l) (hk : e.pageId = pid0) : sumFree  (updDmaPage pid0 fn0 l) + sumFree  [e] = sumFree  l + sumFree  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z46 pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updDmaPage, sumFree, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pageId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updDmaPage, sumFree, c] at *; omega
theorem Z51  (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (hn : NoDupDmaPages l) (hm : e ∈ l) (hk : e.pageId = pid0) : sumFree  (updDmaPage pid0 fn0 l) + sumFree  [e] = sumFree  l + sumFree  [fn0 e] := by
  rw [Z33] at hn; exact Z50 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z51 => sumFree  (updDmaPage pid0 fn0 l), e ∈ l
theorem Z52 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ y, (fn0 y).pageId = y.pageId) : findDmaPage pid0 (updDmaPage pid0 fn0 l) = (findDmaPage pid0 l).map fn0 := by
  induction l with
  | nil => simp [updDmaPage, findDmaPage]
  | cons a0 t ih => by_cases c : a0.pageId = pid0 <;> simp [updDmaPage, findDmaPage, c, hf, ih]
theorem Z53 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (j : Nat) (hf : ∀ y, (fn0 y).pageId = y.pageId) (hj : j ≠ pid0) : findDmaPage j (updDmaPage pid0 fn0 l) = findDmaPage j l := by
  induction l with
  | nil => simp [updDmaPage, findDmaPage]
  | cons a0 t ih => by_cases c : a0.pageId = pid0 <;> by_cases c2 : a0.pageId = j <;> first | (simp [updDmaPage, findDmaPage, c, c2, hf, ih]; done) | (simp [updDmaPage, findDmaPage, c, c2, hf, ih] <;> simp_all; done) | grind [updDmaPage, findDmaPage]
theorem Z54 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (y : DmaPage) (hn : NoDupDmaPages l) (h : y ∈ l) : (y ∈ updDmaPage pid0 fn0 l ∧ y.pageId ≠ pid0) ∨ (fn0 y ∈ updDmaPage pid0 fn0 l ∧ y.pageId = pid0) := by
  rw [Z33] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z46 pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pageId = pid0
      · exact Or.inr ⟨by simp [updDmaPage, c], c⟩
      · exact Or.inl ⟨by simp [updDmaPage, c], c⟩
    · by_cases c : a0.pageId = pid0
      · have e : y.pageId ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updDmaPage, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updDmaPage, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updDmaPage, c, q.1], q.2⟩
grind_pattern Z54 => updDmaPage pid0 fn0 l, y ∈ l
theorem Z55 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (e x : DmaPage) (hf : ∀ y, (fn0 y).pageId = y.pageId) (hn : NoDupDmaPages l) (hm : e ∈ l) (hk : e.pageId = pid0) (h : x ∈ updDmaPage pid0 fn0 l) : (x ∈ l ∧ x.pageId ≠ pid0) ∨ x = fn0 e := by
  have q := hn; rw [Z33] at q
  rcases Z47 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z44 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z55 => x ∈ updDmaPage pid0 fn0 l, e ∈ l
theorem Z56 (pid0 : Nat) (fn0 : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ y, (fn0 y).pageId = y.pageId) (hn : NoDupDmaPages l) (x : DmaPage) (h : x ∈ updDmaPage pid0 fn0 l) : (x ∈ l ∧ x.pageId ≠ pid0) ∨ ∃ y ∈ l, y.pageId = pid0 ∧ x = fn0 y := by
  rw [Z33] at hn; exact Z47 (hf := hf) (hn := hn) (h := h) ..
theorem Z57 (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage pid0 l = some e) : e ∈ l ∧ (e.pageId == pid0) := by
  induction l generalizing e with
  | nil => simp [findDmaPage] at h
  | cons a0 t ih => first | grind [findDmaPage] | (simp only [findDmaPage] at h; (repeat' split at h) <;> grind)
grind_pattern Z57 => findDmaPage pid0 l, some e
theorem Z58 (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findDmaPage] at h
  | cons a0 t ih => first | grind [findDmaPage] | (simp only [findDmaPage] at h; (repeat' split at h) <;> grind)
theorem Z59  (l : List DmaPage) (e : DmaPage) (h : e ∈ l) : sumInUse  [e] ≤ sumInUse  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumInUse]; omega
                    · have := ih g; simp only [sumInUse] at *; omega
grind_pattern Z59 => sumInUse  l, e ∈ l
theorem Z60  (l : List DmaPage) (e : DmaPage) (h : e ∈ l) : sumFree  [e] ≤ sumFree  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumFree]; omega
                    · have := ih g; simp only [sumFree] at *; omega
grind_pattern Z60 => sumFree  l, e ∈ l
theorem Z61 (pid0 : Nat) (l : List DmaPage) (h : ∀ y ∈ l, y.pageId ≠ pid0) : removeDmaPage pid0 l = l := by
  induction l with
  | nil => simp [removeDmaPage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeDmaPage, *]
theorem Z62 (pid0 : Nat) (l : List DmaPage) (hn : (l.map (·.pageId)).Nodup) (x : DmaPage) : x ∈ removeDmaPage pid0 l ↔ x ∈ l ∧ x.pageId ≠ pid0 := by
  induction l with
  | nil => simp [removeDmaPage]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := Z61 pid0 t; have hm : ∀ y ∈ t, y.pageId ≠ a0.pageId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.pageId = pid0
    · have w := hz (by rw [← c]; exact hm); simp [removeDmaPage, c, w]; grind
    · simp [removeDmaPage, c, i]; grind
theorem Z63  (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (hn : (l.map (·.pageId)).Nodup) (hm : e ∈ l) (hk : e.pageId = pid0) : sumInUse  (removeDmaPage pid0 l) + sumInUse  [e] = sumInUse  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z61 pid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeDmaPage, sumInUse, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pageId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeDmaPage, sumInUse, c] at *; omega
theorem Z64  (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (hn : (l.map (·.pageId)).Nodup) (hm : e ∈ l) (hk : e.pageId = pid0) : sumFree  (removeDmaPage pid0 l) + sumFree  [e] = sumFree  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z61 pid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeDmaPage, sumFree, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pageId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeDmaPage, sumFree, c] at *; omega
theorem Z65  (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (hn : (l.map (·.pageId)).Nodup) (hm : e ∈ l) (hk : e.pageId = pid0) : List.length  (removeDmaPage pid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z61 pid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeDmaPage, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pageId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeDmaPage, List.length_cons, c] at *; omega
theorem Z66 (pid0 : Nat) (l : List DmaPage) (hn : NoDupDmaPages l) (x : DmaPage) (h : x ∈ removeDmaPage pid0 l) : x ∈ l ∧ x.pageId ≠ pid0 := by
  rw [Z33] at hn; exact (Z62 _ l hn x).1 h
theorem Z67  (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (hn : NoDupDmaPages l) (hm : e ∈ l) (hk : e.pageId = pid0) : sumInUse  (removeDmaPage pid0 l) + sumInUse  [e] = sumInUse  l := by
  rw [Z33] at hn; exact Z63 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z67 => sumInUse  (removeDmaPage pid0 l), e ∈ l
theorem Z68  (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (hn : NoDupDmaPages l) (hm : e ∈ l) (hk : e.pageId = pid0) : sumFree  (removeDmaPage pid0 l) + sumFree  [e] = sumFree  l := by
  rw [Z33] at hn; exact Z64 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z68 => sumFree  (removeDmaPage pid0 l), e ∈ l
theorem Z69  (pid0 : Nat) (l : List DmaPage) (e : DmaPage) (hn : NoDupDmaPages l) (hm : e ∈ l) (hk : e.pageId = pid0) : List.length  (removeDmaPage pid0 l) + List.length  [e] = List.length  l := by
  rw [Z33] at hn; exact Z65 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z69 => List.length  (removeDmaPage pid0 l), e ∈ l
theorem Z70  (pid0 : Nat) (l : List DmaPage) : sumInUse  (removeDmaPage pid0 l) ≤ sumInUse  l := by
  induction l with
  | nil => simp [removeDmaPage, sumInUse]
  | cons a0 t ih => simp only [removeDmaPage, sumInUse]; (repeat' split) <;> simp_all [sumInUse] <;> omega
grind_pattern Z70 => sumInUse  (removeDmaPage pid0 l)
theorem Z71  (pid0 : Nat) (l : List DmaPage) : sumFree  (removeDmaPage pid0 l) ≤ sumFree  l := by
  induction l with
  | nil => simp [removeDmaPage, sumFree]
  | cons a0 t ih => simp only [removeDmaPage, sumFree]; (repeat' split) <;> simp_all [sumFree] <;> omega
grind_pattern Z71 => sumFree  (removeDmaPage pid0 l)
theorem Z72 (l : List DmaPage) : NoDupDmaPages l ↔ l.Pairwise (fun uu vv => uu.pageId ≠ vv.pageId) := by
  induction l with
  | nil => simp [NoDupDmaPages]
  | cons a t ih => first | (simp only [NoDupDmaPages, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupDmaPages]
    | cons c u =>
      simp only [NoDupDmaPages] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z73 (l m : List DmaPage) (h : m.Sublist l) (h2 : NoDupDmaPages l) : NoDupDmaPages m := by
  rw [Z72] at *; exact h2.sublist h
theorem Z74 (l : List DmaPage) (h : NoDupDmaPages l) : NoDupDmaPages l.tail := Z73 _ _ (List.tail_sublist _) h
theorem Z75 (l : List DmaPage) (h : NoDupDmaPages l) : NoDupDmaPages l.dropLast := Z73 _ _ (List.dropLast_sublist _) h
theorem Z76 (pid0 : Nat) (l : List DmaPage) : (removeDmaPage pid0 l).Sublist l := by
  induction l with
  | nil => simp [removeDmaPage]
  | cons a0 t ih => simp only [removeDmaPage]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem Z77 (pid0 : Nat) (l : List DmaPage) (h : NoDupDmaPages l) : NoDupDmaPages (removeDmaPage pid0 l) := Z73 _ _ (Z76 pid0 l) h
theorem nd (l : List DmaPage) : NoDupDmaPages l ↔ (l.map (fun p => p.pageId)).Nodup := by
  induction l with
  | nil => simp [NoDupDmaPages]
  | cons a t ih =>
    simp only [NoDupDmaPages, List.map_cons, List.nodup_cons, ih, List.mem_map]
    exact ⟨fun g => ⟨fun ⟨x, hx, e⟩ => g.1 x hx e.symm, g.2⟩, fun g => ⟨fun x hx e => g.1 ⟨x, hx, e.symm⟩, g.2⟩⟩
theorem af (l : List DmaPage) : ∀ m, allocFirstAvail l = some m → m.map (fun p => p.pageId) = l.map (fun p => p.pageId) ∧ sumInUse m = sumInUse l + 1 ∧ sumFree m + 1 = sumFree l ∧ ∀ p ∈ m, ∃ q ∈ l, p.pageId = q.pageId ∧ p.inUse + p.freeBlocks = q.inUse + q.freeBlocks := by
  induction l with
  | nil => intro m h; simp [allocFirstAvail] at h
  | cons a t ih =>
    intro m h; simp only [allocFirstAvail] at h; split at h
    · cases h; refine ⟨rfl, by simp only [sumInUse]; omega, by simp only [sumFree]; omega, List.forall_mem_cons.2 ⟨⟨a, by simp, rfl, by dsimp only; omega⟩, fun p hp => ⟨p, List.mem_cons_of_mem _ hp, rfl, rfl⟩⟩⟩
    · split at h
      · cases h
      · rename_i e; cases h; obtain ⟨i1, i2, i3, i4⟩ := ih _ e
        exact ⟨by simp only [List.map_cons, i1], by simp only [sumInUse]; omega, by simp only [sumFree]; omega, List.forall_mem_cons.2 ⟨⟨a, by simp, rfl, rfl⟩, fun p hp => by obtain ⟨q, q1, q2⟩ := i4 p hp; exact ⟨q, List.mem_cons_of_mem _ q1, q2⟩⟩⟩
theorem rf (k : Nat) (l : List DmaPage) (v : DmaPage) (h : findDmaPage k l = some v) : v ∈ l ∧ sumFree (removeDmaPage k l) + v.freeBlocks = sumFree l ∧ 0 < l.length := by
  induction l with
  | nil => simp [findDmaPage] at h
  | cons a t ih => simp only [findDmaPage] at h; simp only [removeDmaPage]; split at h
                   · rename_i c; cases h; rw [if_pos c]; exact ⟨by simp, Nat.add_comm _ _, by simp⟩
                   · rename_i c; rw [if_neg c]; have i := ih h; exact ⟨List.mem_cons_of_mem _ i.1, by simp only [sumFree]; omega, by simp⟩
def DD (s : DmaPoolState) : Prop := s.destroyed = true ∧ s.pages = [] ∧ s.pageCount = 0 ∧ s.totalInUse = 0
theorem dd (ops : List DmaPoolOp) : ∀ s, DD s → DD (runDmaPool s ops) := by
  induction ops with
  | nil => exact fun s h => h
  | cons a t ih => intro s h; refine ih _ ?_; have h1 := h.1; cases a <;> simp only [stepDmaPool] <;> rw [if_pos h1] <;> exact h
theorem d0 (s : DmaPoolState) (a : s.destroyed = false) (b : s.totalInUse = 0) : DD (stepDmaPool s .destroyPool) := by
  simp only [stepDmaPool]; rw [if_neg (by simp [a]), if_neg (by omega)]; exact ⟨rfl, rfl, rfl, b⟩

set_option maxHeartbeats 0 in
theorem Z78 (s : DmaPoolState) (op : DmaPoolOp) (h : ValidDmaPool s) : ValidDmaPool (stepDmaPool s op) := by
  simp only [ValidDmaPool] at h
  cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDmaPool]); (repeat' apply And.intro)))
  · omega
  · have q := h.2.1; rw [nd] at q ⊢; rw [(af _ _ (by assumption)).1]; exact q
  · intro p hp; obtain ⟨q, q1, q2, q3⟩ := (af _ _ (by assumption)).2.2.2 p hp; rw [q2, q3]; exact h.2.2.1 q q1
  · have q := congrArg List.length (af _ _ (by assumption)).1; rw [List.length_map, List.length_map] at q; rw [q]; exact h.2.2.2.1
  · have q := (af _ _ (by assumption)).2.1; have z := h.2.2.2.2.1; omega
  · have q := (af _ _ (by assumption)).2.2.1; have z := h.2.2.2.2.2.1; rw [← z]; omega
  · grind [allocFirstAvail]
  · omega
  · grind [allocFirstAvail]
  · grind [allocFirstAvail, NoDupDmaPages, Z22, Z23, Z34, Z74, Z75]
  · grind [allocFirstAvail]
  · grind [allocFirstAvail]
  · grind [allocFirstAvail, sumInUse, Z20, Z29]
  · grind [allocFirstAvail, sumFree, Z21, Z30]
  · grind [allocFirstAvail]
  · omega
  · grind [findDmaPage, updDmaPage, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z15, Z16, Z22, Z23, Z24, Z25, Z34, Z36, Z45, Z52, Z53, Z56, Z58, Z74, Z75]
  · grind [findDmaPage, updDmaPage, Z0, Z1, Z2, Z4, Z5, Z6, Z15, Z24, Z25, Z45, Z52, Z53, Z58]
  · grind [findDmaPage, updDmaPage, Z0, Z1, Z2, Z4, Z5, Z6, Z15, Z24, Z25, Z45, Z52, Z53, Z58]
  · grind [findDmaPage, updDmaPage, sumInUse, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z15, Z20, Z24, Z25, Z29, Z39, Z45, Z52, Z53, Z58]
  · grind [findDmaPage, updDmaPage, sumFree, Z0, Z1, Z2, Z4, Z5, Z6, Z7, Z8, Z9, Z11, Z13, Z15, Z16, Z21, Z24, Z25, Z30, Z36, Z41, Z42, Z45, Z52, Z53, Z56, Z58]
  · grind [findDmaPage, updDmaPage, Z0, Z1, Z2, Z4, Z5, Z6, Z15, Z24, Z25, Z45, Z52, Z53, Z58]
  · omega
  · grind [findDmaPage, removeDmaPage, NoDupDmaPages, Z0, Z1, Z2, Z3, Z14, Z17, Z18, Z19, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z31, Z32, Z34, Z38, Z58, Z66, Z74, Z75, Z77]
  · grind [findDmaPage, removeDmaPage, Z0, Z1, Z2, Z14, Z17, Z24, Z25, Z26, Z27, Z28, Z31, Z58]
  · grind [findDmaPage, removeDmaPage, Z0, Z1, Z2, Z14, Z17, Z24, Z25, Z26, Z27, Z28, Z31, Z58]
  · grind [findDmaPage, removeDmaPage, sumInUse, Z0, Z1, Z2, Z10, Z12, Z14, Z17, Z20, Z24, Z25, Z26, Z27, Z28, Z29, Z31, Z39, Z40, Z58]
  · rename_i v e c; have q := rf _ _ _ e; have z := h.2.2.2.2.2.1; have y := h.2.2.2.1; have x := (h.2.2.1 v q.1).2; simp at c
    obtain ⟨n, hn⟩ : ∃ n, s.pageCount = n + 1 := ⟨s.pageCount - 1, by omega⟩
    rw [hn, Nat.add_mul, Nat.one_mul] at z; rw [hn, Nat.add_sub_cancel]; omega
  · grind [findDmaPage, removeDmaPage, Z0, Z1, Z2, Z14, Z17, Z24, Z25, Z26, Z27, Z28, Z31, Z58]
  · omega
  · grind [NoDupDmaPages, Z22, Z23, Z34, Z74, Z75]
  · grind []
  · grind []
  · grind [sumInUse, Z20, Z29]
  · grind [sumFree, Z21, Z30]
  · grind []
theorem Z79 (ops : List DmaPoolOp) : ∀ s, ValidDmaPool s → ValidDmaPool (runDmaPool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z78 s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z79)); apply And.intro) | intro _)
  · (with_reducible apply Z79; first | (simp [ValidDmaPool, initDmaPool, findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]; done) | grind [ValidDmaPool, initDmaPool, findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77] | (simp [ValidDmaPool, initDmaPool, findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]; omega))
  · (simp_all [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, initDmaPool, stepDmaPool, runDmaPool, NoDupDmaPages, ValidDmaPool, dmaPoolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]; done)
  · (simp_all [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, initDmaPool, stepDmaPool, runDmaPool, NoDupDmaPages, ValidDmaPool, dmaPoolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]; done)
  · (simp_all [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, initDmaPool, stepDmaPool, runDmaPool, NoDupDmaPages, ValidDmaPool, dmaPoolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]; done)
  · exact (dd _ _ (d0 _ (by assumption) (by assumption))).1
  · exact (dd _ _ (d0 _ (by assumption) (by assumption))).2.1
  · exact (dd _ _ (d0 _ (by assumption) (by assumption))).2.2.1
  · exact (dd _ _ (d0 _ (by assumption) (by assumption))).2.2.2
  · (simp_all [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, initDmaPool, stepDmaPool, runDmaPool, NoDupDmaPages, ValidDmaPool, dmaPoolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]; done)
  · (simp_all [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, initDmaPool, stepDmaPool, runDmaPool, NoDupDmaPages, ValidDmaPool, dmaPoolWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, updDmaPage, removeDmaPage, allocFirstAvail, sumInUse, sumFree, NoDupDmaPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z38, Z39, Z40, Z41, Z42, Z45, Z52, Z53, Z56, Z58, Z66, Z74, Z75, Z77]))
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
