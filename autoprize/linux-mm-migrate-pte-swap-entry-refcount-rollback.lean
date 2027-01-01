/-
  AutoPrize (autoprize.org), problem linux-mm-migrate-pte-swap-entry-refcount-rollback
  Accepted 2026-12-31, proof id 61264, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List MigPage) (e : MigPage) (h : findPage k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem Z1 (k : Nat) (l : List MigPage) (h : findPage k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem Z2 (k : Nat) (l : List MigPage) (h : (findPage k l).isSome = false) : findPage k l = none := by
  induction l <;> first | grind [findPage, Option.isSome] | grind (splits := 20) [findPage, Option.isSome, Option.isSome]
theorem Z3 (k : Nat) (l : List VmaPte) (e : VmaPte) (h : findPte k l = some e) : e ∈ l ∧ e.vmaId = k := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem Z4 (k : Nat) (l : List VmaPte) (h : findPte k l = none) : ∀ e ∈ l, e.vmaId ≠ k := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem Z5 (k : Nat) (l : List VmaPte) (h : (findPte k l).isSome = false) : findPte k l = none := by
  induction l <;> first | grind [findPte, Option.isSome] | grind (splits := 20) [findPte, Option.isSome, Option.isSome]
theorem Z6 (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z7 (pfn : Nat) (fn : MigPage → MigPage) (l : List MigPage) : (updatePage pfn fn l).length ≤ l.length := by
  induction l <;> first | grind [updatePage] | grind (splits := 20) [updatePage, Option.isSome]
theorem Z8 (pfn : Nat) (fn : MigPage → MigPage) (l : List MigPage) : (updatePage pfn fn l).length = l.length := by
  induction l <;> first | grind [updatePage] | grind (splits := 20) [updatePage, Option.isSome]
theorem Z9 (vid : Nat) (fn : VmaPte → VmaPte) (l : List VmaPte) : (updatePte vid fn l).length ≤ l.length := by
  induction l <;> first | grind [updatePte] | grind (splits := 20) [updatePte, Option.isSome]
theorem Z10 (vid : Nat) (fn : VmaPte → VmaPte) (l : List VmaPte) : (updatePte vid fn l).length = l.length := by
  induction l <;> first | grind [updatePte] | grind (splits := 20) [updatePte, Option.isSome]
theorem Z11 (src : Nat) (l : List VmaPte) : (convertPresentToMig src l).length ≤ l.length := by
  induction l <;> first | grind [convertPresentToMig] | grind (splits := 20) [convertPresentToMig, Option.isSome]
theorem Z12 (src : Nat) (l : List VmaPte) : (convertPresentToMig src l).length = l.length := by
  induction l <;> first | grind [convertPresentToMig] | grind (splits := 20) [convertPresentToMig, Option.isSome]
theorem Z13 (src target : Nat) (l : List VmaPte) : (remapMigPtes src target l).length ≤ l.length := by
  induction l <;> first | grind [remapMigPtes] | grind (splits := 20) [remapMigPtes, Option.isSome]
theorem Z14 (src target : Nat) (l : List VmaPte) : (remapMigPtes src target l).length = l.length := by
  induction l <;> first | grind [remapMigPtes] | grind (splits := 20) [remapMigPtes, Option.isSome]
theorem Z15 (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z16 (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z17 (pfn : Nat) (l : List MigPage) (x : MigPage) (h : findPage pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem Z18 (pfn : Nat) (l : List MigPage) (h : findPage pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findPage] | grind (splits := 20) [findPage, Option.isSome]
theorem Z19 (vid : Nat) (l : List VmaPte) (x : VmaPte) (h : findPte vid l = some x) : x ∈ l ∧ (x.vmaId == vid) := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem Z20 (vid : Nat) (l : List VmaPte) (h : findPte vid l = none) : ∀ x ∈ l, ¬(x.vmaId == vid) := by
  induction l <;> first | grind [findPte] | grind (splits := 20) [findPte, Option.isSome]
theorem Z21 (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z22 (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem Z23 (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem Z24 (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem Z25 (pfn : Nat) (l m : List VmaPte) : countPresentPtes pfn (l ++ m) = countPresentPtes pfn l + countPresentPtes pfn m := by
  induction l <;> first | grind [countPresentPtes] | grind (splits := 20) [countPresentPtes, Option.isSome]
theorem Z26 (src : Nat) (l m : List VmaPte) : countMigPtes src (l ++ m) = countMigPtes src l + countMigPtes src m := by
  induction l <;> first | grind [countMigPtes] | grind (splits := 20) [countMigPtes, Option.isSome]
theorem Z27 (pfn : Nat) (k : Nat) (l : List VmaPte) (e : VmaPte) (h : findPte k l = some e) : ((if e.entry == .present pfn then 1 else 0)) ≤ countPresentPtes pfn l := by
  induction l <;> first | grind [findPte, countPresentPtes] | grind (splits := 20) [findPte, countPresentPtes, Option.isSome]
theorem Z28 (src : Nat) (k : Nat) (l : List VmaPte) (e : VmaPte) (h : findPte k l = some e) : ((if e.entry == .migrationEntry src then 1 else 0)) ≤ countMigPtes src l := by
  induction l <;> first | grind [findPte, countMigPtes] | grind (splits := 20) [findPte, countMigPtes, Option.isSome]
theorem Z29 (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem Z30 (a : MigPage) (l : List MigPage) (h : NoDupNat (l.map (·.pfn))) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupNat ((l ++ [a]).map (·.pfn)) := by
  rw [Z29] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z31 (pfn : Nat) (fn : MigPage → MigPage) (l : List MigPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) : ((updatePage pfn fn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updatePage]
  | cons a0 t ih =>
    simp only [updatePage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z32 (pfn : Nat) (fn : MigPage → MigPage) (l : List MigPage) (hf_fn : ∀ x, (fn x).pfn = x.pfn) (h : NoDupNat (l.map (·.pfn))) : NoDupNat ((updatePage pfn fn l).map (·.pfn)) := by
  rw [Z29] at h ⊢; exact h.sublist (Z31 pfn fn l hf_fn)
theorem Z33 (a : VmaPte) (l : List VmaPte) (h : NoDupNat (l.map (·.vmaId))) (h2 : ∀ x ∈ l, x.vmaId ≠ a.vmaId) : NoDupNat ((l ++ [a]).map (·.vmaId)) := by
  rw [Z29] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z34 (vid : Nat) (fn : VmaPte → VmaPte) (l : List VmaPte) (hf_fn : ∀ x, (fn x).vmaId = x.vmaId) : ((updatePte vid fn l).map (·.vmaId)).Sublist (l.map (·.vmaId)) := by
  induction l with
  | nil => simp [updatePte]
  | cons a0 t ih =>
    simp only [updatePte, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z35 (vid : Nat) (fn : VmaPte → VmaPte) (l : List VmaPte) (hf_fn : ∀ x, (fn x).vmaId = x.vmaId) (h : NoDupNat (l.map (·.vmaId))) : NoDupNat ((updatePte vid fn l).map (·.vmaId)) := by
  rw [Z29] at h ⊢; exact h.sublist (Z34 vid fn l hf_fn)
theorem Z36 (src : Nat) (l : List VmaPte) : ((convertPresentToMig src l).map (·.vmaId)).Sublist (l.map (·.vmaId)) := by
  induction l with
  | nil => simp [convertPresentToMig]
  | cons a0 t ih =>
    simp only [convertPresentToMig, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z37 (src : Nat) (l : List VmaPte) (h : NoDupNat (l.map (·.vmaId))) : NoDupNat ((convertPresentToMig src l).map (·.vmaId)) := by
  rw [Z29] at h ⊢; exact h.sublist (Z36 src l)
theorem Z38 (src target : Nat) (l : List VmaPte) : ((remapMigPtes src target l).map (·.vmaId)).Sublist (l.map (·.vmaId)) := by
  induction l with
  | nil => simp [remapMigPtes]
  | cons a0 t ih =>
    simp only [remapMigPtes, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z39 (src target : Nat) (l : List VmaPte) (h : NoDupNat (l.map (·.vmaId))) : NoDupNat ((remapMigPtes src target l).map (·.vmaId)) := by
  rw [Z29] at h ⊢; exact h.sublist (Z38 src target l)
theorem Z40 (pfn : Nat) (k0 : Nat) (l0 : List VmaPte) (e0 : VmaPte) (h : findPte k0 l0 = some e0) : (if e0.entry == .present pfn then 1 else 0) ≤ countPresentPtes pfn l0 := by
  induction l0 with
  | nil => simp [findPte] at h
  | cons a0 t0 ih =>
    simp only [findPte] at h; split at h
    · cases h; simp only [countPresentPtes]; omega
    · have := ih h; simp only [countPresentPtes]; omega
theorem Z41 (src : Nat) (k0 : Nat) (l0 : List VmaPte) (e0 : VmaPte) (h : findPte k0 l0 = some e0) : (if e0.entry == .migrationEntry src then 1 else 0) ≤ countMigPtes src l0 := by
  induction l0 with
  | nil => simp [findPte] at h
  | cons a0 t0 ih =>
    simp only [findPte] at h; split at h
    · cases h; simp only [countMigPtes]; omega
    · have := ih h; simp only [countMigPtes]; omega
theorem Z42 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z43 (l : List MigPage) (hn : NoDupNat (l.map (·.pfn))) (x y : MigPage) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [Z29] at hn; exact Z42 _ l hn x y hx hy e
theorem Z45 (l : List VmaPte) (hn : NoDupNat (l.map (·.vmaId))) (x y : VmaPte) (hx : x ∈ l) (hy : y ∈ l) (e : x.vmaId = y.vmaId) : x = y := by
  rw [Z29] at hn; exact Z42 _ l hn x y hx hy e
theorem Z47 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (x : MigPage) (h : x ∈ updatePage pfn0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updatePage] at h
  | cons a0 t ih => simp only [updatePage] at h; grind
theorem Z48 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : updatePage pfn0 fn0 l = l := by
  induction l with
  | nil => simp [updatePage]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updatePage, *]
theorem Z49 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : (l.map (·.pfn)).Nodup) (x : MigPage) (h : x ∈ updatePage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updatePage] at h
  | cons a0 t ih => have hz := Z48 pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updatePage] at h; grind
theorem Z50 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) : findPage pfn0 (updatePage pfn0 fn0 l) = (findPage pfn0 l).map fn0 := by
  induction l with
  | nil => simp [updatePage, findPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> simp [updatePage, findPage, c, hf, ih]
theorem Z51 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (j : Nat) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hj : j ≠ pfn0) : findPage j (updatePage pfn0 fn0 l) = findPage j l := by
  induction l with
  | nil => simp [updatePage, findPage]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> by_cases c2 : a0.pfn = j <;> first | (simp [updatePage, findPage, c, c2, hf, ih]; done) | (simp [updatePage, findPage, c, c2, hf, ih] <;> simp_all; done) | grind [updatePage, findPage]
theorem Z52 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (y : MigPage) (hn : NoDupNat (l.map (·.pfn))) (h : y ∈ l) : (y ∈ updatePage pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updatePage pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [Z29] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z48 pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updatePage, c], c⟩
      · exact Or.inl ⟨by simp [updatePage, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updatePage, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updatePage, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updatePage, c, q.1], q.2⟩
grind_pattern Z52 => updatePage pfn0 fn0 l, y ∈ l
theorem Z53 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (e x : MigPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupNat (l.map (·.pfn))) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updatePage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [Z29] at q
  rcases Z49 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z43 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z53 => x ∈ updatePage pfn0 fn0 l, e ∈ l
theorem Z54 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupNat (l.map (·.pfn))) (x : MigPage) (h : x ∈ updatePage pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [Z29] at hn; exact Z49 (hf := hf) (hn := hn) (h := h) ..
theorem Z55 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (x : VmaPte) (h : x ∈ updatePte vid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updatePte] at h
  | cons a0 t ih => simp only [updatePte] at h; grind
theorem Z56 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (h : ∀ y ∈ l, y.vmaId ≠ vid0) : updatePte vid0 fn0 l = l := by
  induction l with
  | nil => simp [updatePte]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updatePte, *]
theorem Z57 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : (l.map (·.vmaId)).Nodup) (x : VmaPte) (h : x ∈ updatePte vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updatePte] at h
  | cons a0 t ih => have hz := Z56 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updatePte] at h; grind
theorem Z58 (pfn0 : Nat) (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (e : VmaPte) (hn : (l.map (·.vmaId)).Nodup) (hm : e ∈ l) (hk : e.vmaId = vid0) : countPresentPtes pfn0 (updatePte vid0 fn0 l) + countPresentPtes pfn0 [e] = countPresentPtes pfn0 l + countPresentPtes pfn0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z56 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updatePte, countPresentPtes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vmaId = vid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updatePte, countPresentPtes, c] at *; omega
theorem Z59 (pfn0 : Nat) (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (e : VmaPte) (hn : NoDupNat (l.map (·.vmaId))) (hm : e ∈ l) (hk : e.vmaId = vid0) : countPresentPtes pfn0 (updatePte vid0 fn0 l) + countPresentPtes pfn0 [e] = countPresentPtes pfn0 l + countPresentPtes pfn0 [fn0 e] := by
  rw [Z29] at hn; exact Z58 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z59 => countPresentPtes pfn0 (updatePte vid0 fn0 l), e ∈ l
theorem Z60 (src0 : Nat) (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (e : VmaPte) (hn : (l.map (·.vmaId)).Nodup) (hm : e ∈ l) (hk : e.vmaId = vid0) : countMigPtes src0 (updatePte vid0 fn0 l) + countMigPtes src0 [e] = countMigPtes src0 l + countMigPtes src0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z56 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updatePte, countMigPtes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.vmaId = vid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updatePte, countMigPtes, c] at *; omega
theorem Z61 (src0 : Nat) (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (e : VmaPte) (hn : NoDupNat (l.map (·.vmaId))) (hm : e ∈ l) (hk : e.vmaId = vid0) : countMigPtes src0 (updatePte vid0 fn0 l) + countMigPtes src0 [e] = countMigPtes src0 l + countMigPtes src0 [fn0 e] := by
  rw [Z29] at hn; exact Z60 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z61 => countMigPtes src0 (updatePte vid0 fn0 l), e ∈ l
theorem Z62 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) : findPte vid0 (updatePte vid0 fn0 l) = (findPte vid0 l).map fn0 := by
  induction l with
  | nil => simp [updatePte, findPte]
  | cons a0 t ih => by_cases c : a0.vmaId = vid0 <;> simp [updatePte, findPte, c, hf, ih]
theorem Z63 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (j : Nat) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hj : j ≠ vid0) : findPte j (updatePte vid0 fn0 l) = findPte j l := by
  induction l with
  | nil => simp [updatePte, findPte]
  | cons a0 t ih => by_cases c : a0.vmaId = vid0 <;> by_cases c2 : a0.vmaId = j <;> first | (simp [updatePte, findPte, c, c2, hf, ih]; done) | (simp [updatePte, findPte, c, c2, hf, ih] <;> simp_all; done) | grind [updatePte, findPte]
theorem Z64 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (y : VmaPte) (hn : NoDupNat (l.map (·.vmaId))) (h : y ∈ l) : (y ∈ updatePte vid0 fn0 l ∧ y.vmaId ≠ vid0) ∨ (fn0 y ∈ updatePte vid0 fn0 l ∧ y.vmaId = vid0) := by
  rw [Z29] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z56 vid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.vmaId = vid0
      · exact Or.inr ⟨by simp [updatePte, c], c⟩
      · exact Or.inl ⟨by simp [updatePte, c], c⟩
    · by_cases c : a0.vmaId = vid0
      · have e : y.vmaId ≠ vid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updatePte, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updatePte, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updatePte, c, q.1], q.2⟩
grind_pattern Z64 => updatePte vid0 fn0 l, y ∈ l
theorem Z65 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (e x : VmaPte) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : NoDupNat (l.map (·.vmaId))) (hm : e ∈ l) (hk : e.vmaId = vid0) (h : x ∈ updatePte vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ x = fn0 e := by
  have q := hn; rw [Z29] at q
  rcases Z57 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z45 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z65 => x ∈ updatePte vid0 fn0 l, e ∈ l
theorem Z66 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (hf : ∀ y, (fn0 y).vmaId = y.vmaId) (hn : NoDupNat (l.map (·.vmaId))) (x : VmaPte) (h : x ∈ updatePte vid0 fn0 l) : (x ∈ l ∧ x.vmaId ≠ vid0) ∨ ∃ y ∈ l, y.vmaId = vid0 ∧ x = fn0 y := by
  rw [Z29] at hn; exact Z57 (hf := hf) (hn := hn) (h := h) ..
theorem Z67 (pfn0 : Nat) (l : List MigPage) (e : MigPage) (h : findPage pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findPage] at h
  | cons a0 t ih => first | grind [findPage] | (simp only [findPage] at h; (repeat' split at h) <;> grind)
grind_pattern Z67 => findPage pfn0 l, some e
theorem Z68 (pfn0 : Nat) (l : List MigPage) (e : MigPage) (h : findPage pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPage] at h
  | cons a0 t ih => first | grind [findPage] | (simp only [findPage] at h; (repeat' split at h) <;> grind)
theorem Z69 (vid0 : Nat) (l : List VmaPte) (e : VmaPte) (h : findPte vid0 l = some e) : e ∈ l ∧ (e.vmaId == vid0) := by
  induction l generalizing e with
  | nil => simp [findPte] at h
  | cons a0 t ih => first | grind [findPte] | (simp only [findPte] at h; (repeat' split at h) <;> grind)
grind_pattern Z69 => findPte vid0 l, some e
theorem Z70 (vid0 : Nat) (l : List VmaPte) (e : VmaPte) (h : findPte vid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findPte] at h
  | cons a0 t ih => first | grind [findPte] | (simp only [findPte] at h; (repeat' split at h) <;> grind)
theorem Z71 (pfn0 : Nat) (l : List VmaPte) (e : VmaPte) (h : e ∈ l) : countPresentPtes pfn0 [e] ≤ countPresentPtes pfn0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPresentPtes]; omega
                    · have := ih g; simp only [countPresentPtes] at *; omega
grind_pattern Z71 => countPresentPtes pfn0 l, e ∈ l
theorem Z72 (src0 : Nat) (l : List VmaPte) (e : VmaPte) (h : e ∈ l) : countMigPtes src0 [e] ≤ countMigPtes src0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countMigPtes]; omega
                    · have := ih g; simp only [countMigPtes] at *; omega
grind_pattern Z72 => countMigPtes src0 l, e ∈ l
theorem Z73 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) : updatePage pfn0 fn0 l = l.map (fun y => (if y.pfn == pfn0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updatePage, List.map_cons, ih]
theorem Z74 (pfn0 : Nat) (fn0 : MigPage → MigPage) (l : List MigPage) (x : MigPage) (h : x ∈ updatePage pfn0 fn0 l) : ∃ y ∈ l, x = (if y.pfn == pfn0 then fn0 y else y) := by
  rw [Z73] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern Z74 => x ∈ updatePage pfn0 fn0 l
theorem Z75 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) : updatePte vid0 fn0 l = l.map (fun y => (if y.vmaId == vid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updatePte, List.map_cons, ih]
theorem Z76 (vid0 : Nat) (fn0 : VmaPte → VmaPte) (l : List VmaPte) (x : VmaPte) (h : x ∈ updatePte vid0 fn0 l) : ∃ y ∈ l, x = (if y.vmaId == vid0 then fn0 y else y) := by
  rw [Z75] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern Z76 => x ∈ updatePte vid0 fn0 l
theorem Z77 (src0 : Nat) (l : List VmaPte) : convertPresentToMig src0 l = l.map (fun y => (if y.entry == .present src0 then { y with entry := .migrationEntry src0 } else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [convertPresentToMig, List.map_cons, ih]
theorem Z78 (src0 : Nat) (l : List VmaPte) (x : VmaPte) (h : x ∈ convertPresentToMig src0 l) : ∃ y ∈ l, x = (if y.entry == .present src0 then { y with entry := .migrationEntry src0 } else y) := by
  rw [Z77] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern Z78 => x ∈ convertPresentToMig src0 l
theorem Z79 (src0 target0 : Nat) (l : List VmaPte) : remapMigPtes src0 target0 l = l.map (fun y => (if y.entry == .migrationEntry src0 then { y with entry := .present target0 } else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [remapMigPtes, List.map_cons, ih]
theorem Z80 (src0 target0 : Nat) (l : List VmaPte) (x : VmaPte) (h : x ∈ remapMigPtes src0 target0 l) : ∃ y ∈ l, x = (if y.entry == .migrationEntry src0 then { y with entry := .present target0 } else y) := by
  rw [Z79] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern Z80 => x ∈ remapMigPtes src0 target0 l
theorem Z81 (pfn1 : Nat) (src0 : Nat) (l : List VmaPte) : countPresentPtes pfn1 (convertPresentToMig src0 l) ≤ countPresentPtes pfn1 l := by
  induction l with
  | nil => simp [convertPresentToMig, countPresentPtes]
  | cons a0 t ih => simp only [convertPresentToMig, countPresentPtes]; (repeat' split) <;> simp_all [countPresentPtes] <;> omega
grind_pattern Z81 => countPresentPtes pfn1 (convertPresentToMig src0 l)
theorem Z82 (src1 : Nat) (src0 target0 : Nat) (l : List VmaPte) : countMigPtes src1 (remapMigPtes src0 target0 l) ≤ countMigPtes src1 l := by
  induction l with
  | nil => simp [remapMigPtes, countMigPtes]
  | cons a0 t ih => simp only [remapMigPtes, countMigPtes]; (repeat' split) <;> simp_all [countMigPtes] <;> omega
grind_pattern Z82 => countMigPtes src1 (remapMigPtes src0 target0 l)
def cn (g : MigPage → Nat) : List MigPage → Nat | [] => 0 | b :: r => g b + cn g r
theorem uo (i : Nat) (f : MigPage → MigPage) (l : List MigPage) (h : i ∉ l.map (·.pfn)) : updatePage i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updatePage]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : MigPage → MigPage) (l : List MigPage) (p : MigPage) (h : findPage i l = some p) (n : NoDupNat (l.map (·.pfn))) (hk : (f p).pfn = p.pfn) : (p ∈ l ∧ p.pfn = i) ∧ (updatePage i f l).map (·.pfn) = l.map (·.pfn) ∧ (∀ x ∈ updatePage i f l, x = f p ∨ (x ∈ l ∧ x.pfn ≠ i)) ∧ (∀ g : MigPage → Nat, cn g (updatePage i f l) + g p = cn g l + g (f p)) ∧ findPage i (updatePage i f l) = some (f p) ∧ f p ∈ updatePage i f l ∧ ∀ y ∈ l, y.pfn ≠ i → y ∈ updatePage i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findPage] at h; simp only [updatePage]; split at h
    · rename_i z; cases h; have z' : p.pfn = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findPage]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.pfn ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findPage]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List MigPage) (h : NoDupNat (l.map (·.pfn))) (d : MigPage) (m : d ∈ l) : findPage d.pfn l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findPage]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def t_cn (g : VmaPte → Nat) : List VmaPte → Nat | [] => 0 | b :: r => g b + t_cn g r
theorem t_uo (i : Nat) (f : VmaPte → VmaPte) (l : List VmaPte) (h : i ∉ l.map (·.vmaId)) : updatePte i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updatePte]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem t_ku (i : Nat) (f : VmaPte → VmaPte) (l : List VmaPte) (p : VmaPte) (h : findPte i l = some p) (n : NoDupNat (l.map (·.vmaId))) (hk : (f p).vmaId = p.vmaId) : (p ∈ l ∧ p.vmaId = i) ∧ (updatePte i f l).map (·.vmaId) = l.map (·.vmaId) ∧ (∀ x ∈ updatePte i f l, x = f p ∨ (x ∈ l ∧ x.vmaId ≠ i)) ∧ (∀ g : VmaPte → Nat, t_cn g (updatePte i f l) + g p = t_cn g l + g (f p)) ∧ findPte i (updatePte i f l) = some (f p) ∧ f p ∈ updatePte i f l ∧ ∀ y ∈ l, y.vmaId ≠ i → y ∈ updatePte i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findPte] at h; simp only [updatePte]; split at h
    · rename_i z; cases h; have z' : p.vmaId = i := by simpa using z
      rw [if_pos z, t_uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [t_cn]; omega, by simp only [findPte]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.vmaId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [t_cn]; omega, by simp only [findPte]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem be (a b : PteEntry) : (a == b) = decide (a = b) := by first | rfl | (cases a <;> cases b <;> simp)
theorem bp (a b : MigPhase) : (a == b) = decide (a = b) := by first | rfl | (cases a <;> cases b <;> simp)
def IP (i : Nat) (v : VmaPte) : Nat := if v.entry == .present i then 1 else 0
def IG (i : Nat) (v : VmaPte) : Nat := if v.entry == .migrationEntry i then 1 else 0
theorem s1 (i : Nat) (l : List VmaPte) : countPresentPtes i l = t_cn (IP i) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [countPresentPtes, t_cn, ih, IP]
theorem s2 (i : Nat) (l : List VmaPte) : countMigPtes i l = t_cn (IG i) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [countMigPtes, t_cn, ih, IG]
def NP (a b : Nat) (p : MigPage) : Prop := match p.phase with
  | .freeTarget => p.refCount = 0 ∧ p.extraPins = 0 ∧ a = 0 ∧ b = 0
  | .active => p.refCount = 1 + a + p.extraPins ∧ b = 0
  | .migUnmapped _ => p.refCount = 1 + p.extraPins ∧ a = 0
  | .refFrozen _ => p.refCount = 0 ∧ p.extraPins = 0 ∧ a = 0
  | .dstReserved _ => p.refCount = 0 ∧ p.extraPins = 0 ∧ a = 0 ∧ b = 0
def RP (P : List MigPage) (i : Nat) (h : MigPhase) : Prop := match h with
  | .freeTarget => True
  | .active => True
  | .migUnmapped d => ∃ x ∈ P, x.pfn = d ∧ x.phase = .dstReserved i
  | .refFrozen d => ∃ x ∈ P, x.pfn = d ∧ x.phase = .dstReserved i
  | .dstReserved c => ∃ x ∈ P, x.pfn = c ∧ (x.phase = .migUnmapped i ∨ x.phase = .refFrozen i)
def TT (P : List MigPage) (e : PteEntry) : Prop := match e with
  | .unmapped => True
  | .present i => ∃ p ∈ P, p.pfn = i ∧ p.phase = .active
  | .migrationEntry i => ∃ p ∈ P, p.pfn = i ∧ (∃ d, p.phase = .migUnmapped d ∨ p.phase = .refFrozen d)
def K (P : List MigPage) (T : List VmaPte) : Prop := NoDupNat (P.map (·.pfn)) ∧ NoDupNat (T.map (·.vmaId)) ∧ (∀ p ∈ P, NP (countPresentPtes p.pfn T) (countMigPtes p.pfn T) p ∧ RP P p.pfn p.phase) ∧ ∀ v ∈ T, TT P v.entry
theorem kv (s : MigrateState) : ValidMigrate s ↔ K s.pages s.ptes := by
  unfold ValidMigrate K; refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun p => imp_congr Iff.rfl ?_) (forall_congr' fun v => imp_congr Iff.rfl ?_)))
  · unfold NP RP; cases p.phase <;> simp [and_assoc]
  · unfold TT; cases v.entry <;> exact Iff.rfl
theorem rm (P Q : List MigPage) (i : Nat) (h : MigPhase) (a : ∀ x ∈ P, x.phase = .dstReserved i → ∃ y ∈ Q, y.pfn = x.pfn ∧ y.phase = .dstReserved i) (b : ∀ x ∈ P, (x.phase = .migUnmapped i ∨ x.phase = .refFrozen i) → ∃ y ∈ Q, y.pfn = x.pfn ∧ (y.phase = .migUnmapped i ∨ y.phase = .refFrozen i)) (r : RP P i h) : RP Q i h := by
  cases h with
  | freeTarget => trivial
  | active => trivial
  | migUnmapped d => obtain ⟨x, m, q, z⟩ := r; obtain ⟨y, m', q', z'⟩ := a x m z; exact ⟨y, m', q'.trans q, z'⟩
  | refFrozen d => obtain ⟨x, m, q, z⟩ := r; obtain ⟨y, m', q', z'⟩ := a x m z; exact ⟨y, m', q'.trans q, z'⟩
  | dstReserved d => obtain ⟨x, m, q, z⟩ := r; obtain ⟨y, m', q', z'⟩ := b x m z; exact ⟨y, m', q'.trans q, z'⟩
theorem cv (i : Nat) (T : List VmaPte) : (convertPresentToMig i T).map (·.vmaId) = T.map (·.vmaId) ∧ countPresentPtes i (convertPresentToMig i T) = 0 ∧ (∀ k, k ≠ i → countPresentPtes k (convertPresentToMig i T) = countPresentPtes k T ∧ countMigPtes k (convertPresentToMig i T) = countMigPtes k T) ∧ ∀ v ∈ convertPresentToMig i T, v.entry = .migrationEntry i ∨ (v ∈ T ∧ v.entry ≠ .present i) := by
  induction T with
  | nil => exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun v m => (by cases m)⟩
  | cons a t ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih; simp only [convertPresentToMig, be]; by_cases z : a.entry = .present i
    · rw [if_pos (by simpa using z)]; refine ⟨by simp only [List.map_cons, i1], by simp only [countPresentPtes, i2, be]; simp, fun k n => ?_, fun v m => ?_⟩
      · simp only [countPresentPtes, countMigPtes, i3 k n, be, z]; simp [Ne.symm n]
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl (by rw [m])
        · exact (i4 v m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
    · rw [if_neg (by simpa using z)]; refine ⟨by simp only [List.map_cons, i1], by simp only [countPresentPtes, i2, be]; simp [z], fun k n => ?_, fun v m => ?_⟩
      · simp only [countPresentPtes, countMigPtes, i3 k n]; exact ⟨trivial, trivial⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inr ⟨by rw [m]; simp, by rw [m]; exact z⟩
        · exact (i4 v m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
theorem rv (i j : Nat) (T : List VmaPte) : (remapMigPtes i j T).map (·.vmaId) = T.map (·.vmaId) ∧ countMigPtes i (remapMigPtes i j T) = 0 ∧ countPresentPtes j (remapMigPtes i j T) = countPresentPtes j T + countMigPtes i T ∧ (∀ k, k ≠ i → countMigPtes k (remapMigPtes i j T) = countMigPtes k T) ∧ (∀ k, k ≠ j → countPresentPtes k (remapMigPtes i j T) = countPresentPtes k T) ∧ ∀ v ∈ remapMigPtes i j T, v.entry = .present j ∨ (v ∈ T ∧ v.entry ≠ .migrationEntry i) := by
  induction T with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun v m => (by cases m)⟩
  | cons a t ih =>
    obtain ⟨i1, i2, i3, i5, i6, i4⟩ := ih; simp only [remapMigPtes, be]; by_cases z : a.entry = .migrationEntry i
    · rw [if_pos (by simpa using z)]; refine ⟨by simp only [List.map_cons, i1], by simp only [countMigPtes, i2, be]; simp, by simp only [countPresentPtes, countMigPtes, i3, be, z]; simp; omega, fun k n => ?_, fun k n => ?_, fun v m => ?_⟩
      · simp only [countMigPtes, i5 k n, be, z]; simp [Ne.symm n]
      · simp only [countPresentPtes, i6 k n, be, z]; simp [Ne.symm n]
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl (by rw [m])
        · exact (i4 v m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
    · rw [if_neg (by simpa using z)]; refine ⟨by simp only [List.map_cons, i1], by simp only [countMigPtes, i2, be]; simp [z], by simp only [countPresentPtes, countMigPtes, i3, be]; simp [z]; omega, fun k n => ?_, fun k n => ?_, fun v m => ?_⟩
      · simp only [countMigPtes, i5 k n]
      · simp only [countPresentPtes, i6 k n]
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inr ⟨by rw [m]; simp, by rw [m]; exact z⟩
        · exact (i4 v m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
theorem u1 (P : List MigPage) (T T' : List VmaPte) (h : K P T) (i : Nat) (p : MigPage) (e : findPage i P = some p) (f : MigPage → MigPage) (hk : (f p).pfn = p.pfn) (n : NoDupNat (T'.map (·.vmaId))) (v : NP (countPresentPtes i T') (countMigPtes i T') (f p)) (c : ∀ k, k ≠ i → countPresentPtes k T' = countPresentPtes k T ∧ countMigPtes k T' = countMigPtes k T)
    (g : p.phase = .freeTarget ∨ (f p).phase = p.phase ∨ ∃ d, p.phase = .migUnmapped d ∧ (f p).phase = .refFrozen d) (g' : p.phase = .freeTarget → (f p).phase = .active) (t : ∀ v ∈ T', v ∈ T ∨ (v.entry = .present i ∧ (f p).phase = .active)) : K (updatePage i f P) T' := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk
  have D : ∀ x ∈ P, ∀ k, x.phase = .dstReserved k → ∃ y ∈ updatePage i f P, y.pfn = x.pfn ∧ y.phase = .dstReserved k := fun x m k q => by
    by_cases z : x.pfn = i
    · have := mf _ h1 x m; rw [z, e] at this; cases this; refine ⟨_, a6, hk, ?_⟩; rcases g with g | g | ⟨d, g, -⟩
      · rw [q] at g; cases g
      · rw [g]; exact q
      · rw [q] at g; cases g
    · exact ⟨x, a7 x m z, rfl, q⟩
  have G : ∀ x ∈ P, ∀ k, (x.phase = .migUnmapped k ∨ x.phase = .refFrozen k) → ∃ y ∈ updatePage i f P, y.pfn = x.pfn ∧ (y.phase = .migUnmapped k ∨ y.phase = .refFrozen k) := fun x m k q => by
    by_cases z : x.pfn = i
    · have := mf _ h1 x m; rw [z, e] at this; cases this; refine ⟨_, a6, hk, ?_⟩; rcases g with g | g | ⟨d, g, g2⟩
      · rw [g] at q; rcases q with q | q <;> cases q
      · rw [g]; exact q
      · rw [g] at q; rcases q with q | q
        · cases q; exact Or.inr g2
        · cases q
    · exact ⟨x, a7 x m z, rfl, q⟩
  refine ⟨by rw [a2]; exact h1, n, fun x m => ?_, fun x m => ?_⟩
  · rcases a3 x m with q | q
    · rw [q, hk, a0]; refine ⟨v, ?_⟩; have r := (h3 p a1).2; rw [a0] at r; rcases g with g | g | ⟨d, g, g2⟩
      · rw [g' g]; trivial
      · rw [g]; exact rm P _ i _ (fun x m => D x m i) (fun x m => G x m i) r
      · rw [g2]; rw [g] at r; obtain ⟨x, m, r1, r2⟩ := r; obtain ⟨y, y1, y2, y3⟩ := D x m _ r2; exact ⟨y, y1, y2.trans r1, y3⟩
    · rw [(c _ q.2).1, (c _ q.2).2]; exact ⟨(h3 x q.1).1, rm P _ _ _ (fun y m => D y m _) (fun y m => G y m _) (h3 x q.1).2⟩
  · rcases t x m with q | ⟨q, q2⟩
    · have r := h4 x q; revert r; cases x.entry with
      | unmapped => exact id
      | present k =>
        intro ⟨y, y1, y2, y3⟩; by_cases z : y.pfn = i
        · have := mf _ h1 y y1; rw [z, e] at this; cases this; refine ⟨_, a6, hk.trans y2, ?_⟩; rcases g with g | g | ⟨d, g, -⟩
          · exact g' g
          · rw [g]; exact y3
          · rw [y3] at g; cases g
        · exact ⟨y, a7 y y1 z, y2, y3⟩
      | migrationEntry k => intro ⟨y, y1, y2, d, y3⟩; obtain ⟨u, u1, u2, u3⟩ := G y y1 d y3; exact ⟨u, u1, u2.trans y2, d, u3⟩
    · rw [q]; exact ⟨_, a6, hk.trans a0, q2⟩
theorem u2 (P : List MigPage) (h1 : NoDupNat (P.map (·.pfn))) (i j : Nat) (n : i ≠ j) (a b : MigPage) (e1 : findPage i P = some a) (e2 : findPage j P = some b) (f g : MigPage → MigPage) (k1 : (f a).pfn = a.pfn) (k2 : (g b).pfn = b.pfn) :
    NoDupNat ((updatePage j g (updatePage i f P)).map (·.pfn)) ∧ (∀ x ∈ updatePage j g (updatePage i f P), x = f a ∨ x = g b ∨ (x ∈ P ∧ x.pfn ≠ i ∧ x.pfn ≠ j)) ∧ f a ∈ updatePage j g (updatePage i f P) ∧ g b ∈ updatePage j g (updatePage i f P) ∧ (∀ x ∈ P, x.pfn ≠ i → x.pfn ≠ j → x ∈ updatePage j g (updatePage i f P)) ∧ a.pfn = i ∧ b.pfn = j ∧ a ∈ P ∧ b ∈ P := by
  obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ a e1 h1 k1; have h2 : NoDupNat ((updatePage i f P).map (·.pfn)) := by rw [a2]; exact h1
  have b1 := (ku j id _ b e2 h1 rfl).1; have e3 : findPage j (updatePage i f P) = some b := by have := mf _ h2 b (a7 b b1.1 (by rw [b1.2]; exact n.symm)); rw [b1.2] at this; exact this
  obtain ⟨-, d2, d3, -, -, d6, d7⟩ := ku j g _ b e3 h2 k2
  refine ⟨by rw [d2]; exact h2, fun x m => ?_, d7 _ a6 (by rw [k1, a0]; exact n), d6, fun x m z1 z2 => d7 x (a7 x m z1) z2, a0, b1.2, a1, b1.1⟩
  rcases d3 x m with q | q
  · exact Or.inr (Or.inl q)
  · rcases a3 x q.1 with r | r
    · exact Or.inl r
    · exact Or.inr (Or.inr ⟨r.1, r.2, q.2⟩)
theorem w2 (P : List MigPage) (T T' : List VmaPte) (h : K P T) (i j : Nat) (n : i ≠ j) (a b : MigPage) (e1 : findPage i P = some a) (e2 : findPage j P = some b) (f g : MigPage → MigPage) (k1 : (f a).pfn = a.pfn) (k2 : (g b).pfn = b.pfn) (nT : NoDupNat (T'.map (·.vmaId)))
    (va : NP (countPresentPtes i T') (countMigPtes i T') (f a)) (vb : NP (countPresentPtes j T') (countMigPtes j T') (g b)) (ra : RP (updatePage j g (updatePage i f P)) i (f a).phase) (rb : RP (updatePage j g (updatePage i f P)) j (g b).phase)
    (c : ∀ k, k ≠ i → k ≠ j → countPresentPtes k T' = countPresentPtes k T ∧ countMigPtes k T' = countMigPtes k T) (X : (a.phase = .active ∧ b.phase = .freeTarget) ∨ ((a.phase = .migUnmapped j ∨ a.phase = .refFrozen j) ∧ b.phase = .dstReserved i))
    (t : ∀ v ∈ T', TT (updatePage j g (updatePage i f P)) v.entry ∨ (v ∈ T ∧ v.entry ≠ .present i ∧ v.entry ≠ .migrationEntry i)) : K (updatePage j g (updatePage i f P)) T' := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨p1, p2, p3, p4, p5, a0, b0, am, bm⟩ := u2 P h1 i j n a b e1 e2 f g k1 k2
  have U : ∀ x ∈ P, (x.pfn = i → x = a) ∧ (x.pfn = j → x = b) := fun x m => ⟨fun z => by have := mf _ h1 x m; rw [z, e1] at this; cases this; rfl, fun z => by have := mf _ h1 x m; rw [z, e2] at this; cases this; rfl⟩
  refine ⟨p1, nT, fun x m => ?_, fun v m => ?_⟩
  · rcases p2 x m with q | q | ⟨q, z1, z2⟩
    · rw [q, k1, a0]; exact ⟨va, ra⟩
    · rw [q, k2, b0]; exact ⟨vb, rb⟩
    · rw [(c _ z1 z2).1, (c _ z1 z2).2]; refine ⟨(h3 x q).1, rm P _ _ _ (fun y m r => ⟨y, p5 y m (fun u => ?_) (fun u => ?_), rfl, r⟩) (fun y m r => ⟨y, p5 y m (fun u => ?_) (fun u => ?_), rfl, r⟩) (h3 x q).2⟩
      · rw [(U y m).1 u] at r; rcases X with ⟨X, -⟩ | ⟨X | X, -⟩ <;> rw [X] at r <;> cases r
      · rw [(U y m).2 u] at r; rcases X with ⟨-, X⟩ | ⟨-, X⟩ <;> rw [X] at r
        · cases r
        · injection r with r; exact z1 r.symm
      · rw [(U y m).1 u] at r; rcases X with ⟨X, -⟩ | ⟨X | X, -⟩ <;> rw [X] at r
        · rcases r with r | r <;> cases r
        · rcases r with r | r
          · injection r with r; exact z2 r.symm
          · cases r
        · rcases r with r | r
          · cases r
          · injection r with r; exact z2 r.symm
      · rw [(U y m).2 u] at r; rcases X with ⟨-, X⟩ | ⟨-, X⟩ <;> rw [X] at r <;> rcases r with r | r <;> cases r
  · rcases t v m with q | ⟨q, q1, q2⟩
    · exact q
    · have r := h4 v q; revert r q1 q2; cases v.entry with
      | unmapped => intro _ _ _; trivial
      | present k =>
        intro q1 _ ⟨y, y1, y2, y3⟩; refine ⟨y, p5 y y1 (fun u => q1 (by rw [← y2, u])) (fun u => ?_), y2, y3⟩
        rw [(U y y1).2 u] at y3; rcases X with ⟨-, X⟩ | ⟨-, X⟩ <;> rw [X] at y3 <;> cases y3
      | migrationEntry k =>
        intro _ q2 ⟨y, y1, y2, d, y3⟩; refine ⟨y, p5 y y1 (fun u => q2 (by rw [← y2, u])) (fun u => ?_), y2, d, y3⟩
        rw [(U y y1).2 u] at y3; rcases X with ⟨-, X⟩ | ⟨-, X⟩ <;> rw [X] at y3 <;> rcases y3 with y3 | y3 <;> cases y3
theorem c35 (s : MigrateState) (i j : Nat) (p : MigPage) (h : ValidMigrate s) (e : findPage i s.pages = some p) (q : p.phase = .migUnmapped j) (x : p.extraPins > 0) : countMigPtes i (stepMigrate s (.freezeRef i)).ptes = 0 ∧ ∃ d, findPage j (stepMigrate s (.freezeRef i)).pages = some d ∧ d.phase = .freeTarget := by
  have h1 := h.1; have k1 := (ku i id _ p e h1 rfl).1; have w := h.2.2.1 p k1.1; rw [q] at w; obtain ⟨-, -, d, md, d1, d2⟩ := w
  have n : j ≠ i := fun k => by have := mf _ h1 d md; rw [d1, k, e] at this; cases this; rw [q] at d2; cases d2
  simp only [stepMigrate, e, q]; rw [if_neg (by intro k; simp at k; omega)]; refine ⟨(rv _ _ _).2.1, ?_⟩
  obtain ⟨-, a2, -, -, -, -, a7⟩ := ku i (fun x => { x with phase := .active, refCount := x.refCount + countMigPtes i s.ptes }) _ p e h1 rfl
  have m := a7 d md (by rw [d1]; exact n); have N := h1; rw [← a2] at N; have g := mf _ N d m; rw [d1] at g
  exact ⟨_, (ku j (fun x => { x with phase := .freeTarget }) _ d g N rfl).2.2.2.2.1, rfl⟩
theorem c7 (s : MigrateState) (i j : Nat) (p : MigPage) (e : findPage i s.pages = some p) (q : p.phase = .refFrozen j) : countMigPtes i (stepMigrate s (.commitMigrate i)).ptes = 0 := by
  simp only [stepMigrate, e, q]; exact (rv _ _ _).2.1
theorem c89 (s : MigrateState) (i j : Nat) (p : MigPage) (h : ValidMigrate s) (e : findPage i s.pages = some p) (q : p.phase = .refFrozen j) : (∃ d, findPage j (stepMigrate s (.commitMigrate i)).pages = some d ∧ d.phase = .active ∧ d.dataHash = p.dataHash) ∧ ∃ d, findPage i (stepMigrate s (.commitMigrate i)).pages = some d ∧ d.phase = .freeTarget := by
  have h1 := h.1; have k1 := (ku i id _ p e h1 rfl).1; have w := h.2.2.1 p k1.1; rw [q] at w; obtain ⟨-, -, -, d, md, d1, d2⟩ := w
  have n : i ≠ j := fun k => by have := mf _ h1 d md; rw [d1, ← k, e] at this; cases this; rw [q] at d2; cases d2
  have e2 := mf _ h1 d md; rw [d1] at e2; simp only [stepMigrate, e, q]
  obtain ⟨p1, -, p3, p4, -⟩ := u2 s.pages h1 i j n p d e e2 (fun x => { x with phase := .freeTarget, refCount := 0, dataHash := 0 }) (fun x => { x with phase := .active, refCount := 1 + countMigPtes i s.ptes, dataHash := p.dataHash }) rfl rfl
  have g1 := mf _ p1 _ p4; have g2 := mf _ p1 _ p3; (try dsimp only at g1 g2); rw [d1] at g1; rw [k1.2] at g2
  exact ⟨⟨_, g1, rfl, rfl⟩, ⟨_, g2, rfl⟩⟩
theorem Z83 (s : MigrateState) (o : MigrateOp) (hv : ValidMigrate s) : ValidMigrate (stepMigrate s o) := by
  have h := (kv s).1 hv; have ⟨h1, h2, h3, h4⟩ := h
  have W : ∀ i p, findPage i s.pages = some p → NP (countPresentPtes i s.ptes) (countMigPtes i s.ptes) p ∧ RP s.pages i p.phase := fun i p e => by have k := (ku i id _ p e h1 rfl).1; have := h3 p k.1; rw [k.2] at this; exact this
  cases o with
  | initActivePage i d =>
    simp only [stepMigrate]; split
    · rename_i p e; split
      · exact hv
      · rename_i z; have z : p.phase = .freeTarget := by simpa [bne, bp] using z
        have w := (W i p e).1; simp only [NP, z] at w
        exact (kv _).2 (u1 _ _ _ h i p e _ (by rfl) h2 (by simp only [NP]; omega) (fun _ _ => ⟨rfl, rfl⟩) (Or.inl z) (fun _ => rfl) fun v m => Or.inl m)
    · exact hv
  | mapPte k i =>
    simp only [stepMigrate]; split
    · rename_i v p e2 e; split
      · exact hv
      · rename_i z; simp only [Bool.or_eq_true, not_or, bne, bp, be] at z; have z1 : v.entry = .unmapped := by simpa using z.1
        have z2 : p.phase = .active := by simpa using z.2
        obtain ⟨-, d2, d3, d4, -⟩ := t_ku k (fun x => { x with entry := .present i }) _ v e2 h2 rfl
        have w := (W i p e).1; simp only [NP, z2] at w; have c1 := d4 (IP i); have c2 := d4 (IG i); simp [IP, be, z1] at c1; simp [IG, be, z1] at c2
        refine (kv _).2 (u1 _ _ _ h i p e _ (by rfl) (by rw [d2]; exact h2) ?_ (fun j n => ?_) (Or.inr (Or.inl rfl)) (fun q => ?_) fun u m => ?_)
        · simp only [NP, z2, s1, s2] at w ⊢; (try simp only [IP, IG, be] at c1 c2 w ⊢); (try simp only [decide_eq_true_eq] at c1 c2 w ⊢); omega
        · have c1 := d4 (IP j); have c2 := d4 (IG j); simp [IP, be, z1, Ne.symm n] at c1; simp [IG, be, z1] at c2; simp only [s1, s2, IP, IG, be]; exact ⟨c1, c2⟩
        · rw [z2] at q; cases q
        · rcases d3 u m with q | q
          · exact Or.inr ⟨by rw [q], z2⟩
          · exact Or.inl q.1
    · exact hv
  | pinPage i =>
    simp only [stepMigrate]; split
    · rename_i p e; have w := (W i p e).1; split
      · rename_i z; simp only [NP, z] at w
        exact (kv _).2 (u1 _ _ _ h i p e _ (by rfl) h2 (by simp only [NP, z]; omega) (fun _ _ => ⟨rfl, rfl⟩) (Or.inr (Or.inl rfl)) (fun q => by rw [z] at q; cases q) fun v m => Or.inl m)
      · rename_i d z; simp only [NP, z] at w
        exact (kv _).2 (u1 _ _ _ h i p e _ (by rfl) h2 (by simp only [NP, z]; omega) (fun _ _ => ⟨rfl, rfl⟩) (Or.inr (Or.inl rfl)) (fun q => by rw [z] at q; cases q) fun v m => Or.inl m)
      · exact hv
    · exact hv
  | unpinPage i =>
    simp only [stepMigrate]; split
    · rename_i p e; have w := (W i p e).1; split
      · exact hv
      · rename_i y; have y : p.extraPins ≠ 0 := by simpa using y
        split
        · rename_i z; simp only [NP, z] at w
          exact (kv _).2 (u1 _ _ _ h i p e _ (by rfl) h2 (by simp only [NP, z]; omega) (fun _ _ => ⟨rfl, rfl⟩) (Or.inr (Or.inl rfl)) (fun q => by rw [z] at q; cases q) fun v m => Or.inl m)
        · rename_i d z; simp only [NP, z] at w
          exact (kv _).2 (u1 _ _ _ h i p e _ (by rfl) h2 (by simp only [NP, z]; omega) (fun _ _ => ⟨rfl, rfl⟩) (Or.inr (Or.inl rfl)) (fun q => by rw [z] at q; cases q) fun v m => Or.inl m)
        · exact hv
    · exact hv
  | tryToMigrate i j =>
    simp only [stepMigrate]; split
    · exact hv
    · rename_i n; have n : i ≠ j := by simpa using n
      split
      · rename_i a b e1 e2; split
        · exact hv
        · rename_i z; simp only [Bool.or_eq_true, not_or, bne, bp] at z; have z1 : a.phase = .active := by simpa using z.1
          have z2 : b.phase = .freeTarget := by simpa using z.2
          obtain ⟨c1, c2, c3, c4⟩ := cv i s.ptes; have wa := (W i a e1).1; have wb := (W j b e2).1; simp only [NP, z1] at wa; simp only [NP, z2] at wb
          obtain ⟨-, -, p3, p4, -, a0, b0, -⟩ := u2 s.pages h1 i j n a b e1 e2 (fun x => { x with phase := .migUnmapped j, refCount := x.refCount - countPresentPtes i s.ptes }) (fun x => { x with phase := .dstReserved i }) rfl rfl
          exact (kv _).2 (w2 _ _ _ h i j n a b e1 e2 _ _ (by rfl) (by rfl) (by rw [c1]; exact h2) (by simp only [NP, c2]; exact ⟨by omega, trivial⟩) (by simp only [NP, c3 j n.symm]; exact wb) ⟨_, p4, b0, rfl⟩ ⟨_, p3, a0, Or.inl rfl⟩ (fun k k1 _ => c3 k k1) (Or.inl ⟨z1, z2⟩) fun v m => (c4 v m).elim (fun q => Or.inl (by rw [q]; exact ⟨_, p3, a0, j, Or.inl rfl⟩)) fun q => by
            by_cases u : v.entry = .migrationEntry i
            · exact Or.inl (by rw [u]; exact ⟨_, p3, a0, j, Or.inl rfl⟩)
            · exact Or.inr ⟨q.1, q.2, u⟩)
      · exact hv
  | freezeRef i =>
    simp only [stepMigrate]; split
    · rename_i a e1; have wa := (W i a e1).1; have ra := (W i a e1).2; split
      · rename_i j z1; simp only [NP, z1] at wa; rw [z1] at ra; split
        · rename_i y; simp at y
          exact (kv _).2 (u1 _ _ _ h i a e1 _ (by rfl) h2 (by simp only [NP]; exact ⟨trivial, y.2, wa.2⟩) (fun _ _ => ⟨rfl, rfl⟩) (Or.inr (Or.inr ⟨j, z1, rfl⟩)) (fun q => by rw [z1] at q; cases q) fun v m => Or.inl m)
        · obtain ⟨b, bm, b0, z2⟩ := ra; have e2 := mf _ h1 b bm; rw [b0] at e2
          have n : i ≠ j := fun q => by rw [← q, e1] at e2; cases e2; rw [z1] at z2; cases z2
          obtain ⟨c1, c2, c3, c5, c6, c4⟩ := rv i i s.ptes; have wb := (W j b e2).1; simp only [NP, z2] at wb
          obtain ⟨-, -, p3, p4, -, a0, b0, -⟩ := u2 s.pages h1 i j n a b e1 e2 (fun x => { x with phase := .active, refCount := x.refCount + countMigPtes i s.ptes }) (fun x => { x with phase := .freeTarget }) rfl rfl
          exact (kv _).2 (w2 _ _ _ h i j n a b e1 e2 _ _ (by rfl) (by rfl) (by rw [c1]; exact h2) (by simp only [NP, c2, c3]; exact ⟨by omega, trivial⟩) (by simp only [NP, c5 j n.symm, c6 j n.symm]; exact wb) trivial trivial (fun k k1 _ => ⟨c6 k k1, c5 k k1⟩) (Or.inr ⟨Or.inl z1, z2⟩) fun v m => (c4 v m).elim (fun q => Or.inl (by rw [q]; exact ⟨_, p3, a0, rfl⟩)) fun q => by
            by_cases u : v.entry = .present i
            · exact Or.inl (by rw [u]; exact ⟨_, p3, a0, rfl⟩)
            · exact Or.inr ⟨q.1, u, q.2⟩)
      · exact hv
    · exact hv
  | commitMigrate i =>
    simp only [stepMigrate]; split
    · rename_i a e1; have wa := (W i a e1).1; have ra := (W i a e1).2; split
      · rename_i j z1; simp only [NP, z1] at wa; rw [z1] at ra
        obtain ⟨b, bm, b0, z2⟩ := ra; have e2 := mf _ h1 b bm; rw [b0] at e2
        have n : i ≠ j := fun q => by rw [← q, e1] at e2; cases e2; rw [z1] at z2; cases z2
        obtain ⟨c1, c2, c3, c5, c6, c4⟩ := rv i j s.ptes; have wb := (W j b e2).1; simp only [NP, z2] at wb
        obtain ⟨-, -, p3, p4, -, a0, b0, am, -⟩ := u2 s.pages h1 i j n a b e1 e2 (fun x => { x with phase := .freeTarget, refCount := 0, dataHash := 0 }) (fun x => { x with phase := .active, refCount := 1 + countMigPtes i s.ptes, dataHash := a.dataHash }) rfl rfl
        exact (kv _).2 (w2 _ _ _ h i j n a b e1 e2 _ _ (by rfl) (by rfl) (by rw [c1]; exact h2) (by simp only [NP, c2, c6 i n]; exact ⟨trivial, wa.2.1, wa.2.2, trivial⟩) (by simp only [NP, c3, c5 j n.symm]; exact ⟨by omega, wb.2.2.2⟩) trivial trivial (fun k k1 k2 => ⟨c6 k k2, c5 k k1⟩) (Or.inr ⟨Or.inr z1, z2⟩) fun v m => (c4 v m).elim (fun q => Or.inl (by rw [q]; exact ⟨_, p4, b0, rfl⟩)) fun q => by
          refine Or.inr ⟨q.1, fun u => ?_, q.2⟩
          have r := h4 v q.1; rw [u] at r; obtain ⟨y, y1, y2, y3⟩ := r; have := mf _ h1 y y1; rw [y2, e1] at this; cases this; rw [z1] at y3; cases y3)
      · exact hv
    · exact hv
theorem ini (a b : List Nat) (h1 : NoDupNat a) (h2 : NoDupNat b) : ValidMigrate (initMigrate a b) := by
  have c : ∀ i, countPresentPtes i (initMigrate a b).ptes = 0 ∧ countMigPtes i (initMigrate a b).ptes = 0 := fun i => by
    simp only [initMigrate]; clear h2; induction b with
    | nil => exact ⟨rfl, rfl⟩
    | cons x t ih => simp only [List.map_cons, countPresentPtes, countMigPtes, ih, be]; exact ⟨rfl, rfl⟩
  have m : ∀ (l : List Nat), l.map (fun x => x) = l := fun l => List.map_id l
  refine (kv _).2 ⟨by simp only [initMigrate]; rw [List.map_map]; exact (m a).symm ▸ h1, by simp only [initMigrate]; rw [List.map_map]; exact (m b).symm ▸ h2, fun p k => ?_, fun v k => ?_⟩
  · rw [(c _).1, (c _).2]; obtain ⟨x, -, q⟩ := List.mem_map.1 k; rw [← q]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, trivial⟩
  · obtain ⟨x, -, q⟩ := List.mem_map.1 k; rw [← q]; trivial
theorem ex (i : Nat) (T : List VmaPte) : countPresentPtes i T = 0 ∨ ∃ v ∈ T, v.entry = .present i := by
  induction T with
  | nil => exact Or.inl rfl
  | cons a t ih => by_cases z : a.entry = .present i
                   · exact Or.inr ⟨a, by simp, z⟩
                   · rcases ih with q | ⟨v, m, q⟩
                     · exact Or.inl (by simp only [countPresentPtes, q, be]; simp [z])
                     · exact Or.inr ⟨v, List.mem_cons_of_mem _ m, q⟩
theorem cA (s : MigrateState) (i : Nat) (h : ValidMigrate s) : countPresentPtes i s.ptes = 0 ∨ countMigPtes i s.ptes = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := (kv s).1 h; refine (ex i s.ptes).imp id fun ⟨v, m, q⟩ => ?_
  have r := h4 v m; rw [q] at r; obtain ⟨p, p1, p2, p3⟩ := r; have w := (h3 p p1).1; simp only [NP, p3, p2] at w; exact w.2



theorem Z84 (ops : List MigrateOp) : ∀ s, ValidMigrate s → ValidMigrate (runMigrate s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z83 s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z84)); apply And.intro) | intro _)
  · rename_i a b; exact Z84 _ _ (ini _ _ a b)
  · rename_i h; exact cA _ _ h
  · grind [ValidMigrate, stepMigrate, NoDupNat, findPage, updatePage, findPte, updatePte, countPresentPtes, countMigPtes, convertPresentToMig, remapMigPtes, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z37, Z39, Z40, Z41, Z47, Z50, Z51, Z54, Z55, Z62, Z63, Z66, Z68, Z70, c35, c7, c89]
  · rename_i h e q x; exact (c35 _ _ _ _ h e q x).1
  · grind [ValidMigrate, stepMigrate, NoDupNat, findPage, updatePage, findPte, updatePte, countPresentPtes, countMigPtes, convertPresentToMig, remapMigPtes, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z37, Z39, Z40, Z41, Z47, Z50, Z51, Z54, Z55, Z62, Z63, Z66, Z68, Z70, c35, c7, c89]
  · rename_i h e q x; exact (c35 _ _ _ _ h e q x).2
  · (simp_all [NoDupNat, findPage, updatePage, findPte, updatePte, countPresentPtes, countMigPtes, convertPresentToMig, remapMigPtes, initMigrate, stepMigrate, runMigrate, ValidMigrate, migrateWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z37, Z39, Z40, Z41, Z47, Z50, Z51, Z54, Z55, Z62, Z63, Z66, Z68, Z70, c35, c7, c89]; done)
  · rename_i h e q; exact c7 _ _ _ _ e q
  · rename_i h e q; exact (c89 _ _ _ _ h e q).1
  · rename_i h e q; exact (c89 _ _ _ _ h e q).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
