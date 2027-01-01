/-
  AutoPrize (autoprize.org), problem linux-mm-page-owner-stack-record-conserve-split-order-prop
  Accepted 2026-12-31, proof id 61259, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List PageOwner) (e : PageOwner) (h : findOwner k l = some e) : e ∈ l ∧ e.pfn = k := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z1 (k : Nat) (l : List PageOwner) (h : findOwner k l = none) : ∀ e ∈ l, e.pfn ≠ k := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z2 (k : Nat) (l : List PageOwner) (h : (findOwner k l).isSome = false) : findOwner k l = none := by
  induction l <;> first | grind [findOwner, Option.isSome] | grind (splits := 20) [findOwner, Option.isSome, Option.isSome]
theorem Z3 (k : Nat) (l : List PageOwner) (e : PageOwner) (h : findOwner k l = some e) : ((if e.live then 2 ^ e.order else 0)) ≤ sumLivePages l := by
  induction l <;> first | grind [findOwner, sumLivePages] | grind (splits := 20) [findOwner, sumLivePages, Option.isSome]
theorem Z4 (k : Nat) (l : List StackRecord) (e : StackRecord) (h : findStack k l = some e) : e ∈ l ∧ e.handle = k := by
  induction l <;> first | grind [findStack] | grind (splits := 20) [findStack, Option.isSome]
theorem Z5 (k : Nat) (l : List StackRecord) (h : findStack k l = none) : ∀ e ∈ l, e.handle ≠ k := by
  induction l <;> first | grind [findStack] | grind (splits := 20) [findStack, Option.isSome]
theorem Z6 (k : Nat) (l : List StackRecord) (h : (findStack k l).isSome = false) : findStack k l = none := by
  induction l <;> first | grind [findStack, Option.isSome] | grind (splits := 20) [findStack, Option.isSome, Option.isSome]
theorem Z7 (k : Nat) (l : List StackRecord) (e : StackRecord) (h : findStack k l = some e) : (e.nrBasePages) ≤ sumStackPages l := by
  induction l <;> first | grind [findStack, sumStackPages] | grind (splits := 20) [findStack, sumStackPages, Option.isSome]
theorem Z8 (l m : List PageOwner) : sumLivePages (l ++ m) = sumLivePages l + sumLivePages m := by
  induction l <;> first | grind [sumLivePages] | grind (splits := 20) [sumLivePages, Option.isSome]
theorem Z9 (l m : List StackRecord) : sumStackPages (l ++ m) = sumStackPages l + sumStackPages m := by
  induction l <;> first | grind [sumStackPages] | grind (splits := 20) [sumStackPages, Option.isSome]
theorem Z10 (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z11 (pfn : Nat) (fn : PageOwner → PageOwner) (l : List PageOwner) : (updateOwner pfn fn l).length ≤ l.length := by
  induction l <;> first | grind [updateOwner] | grind (splits := 20) [updateOwner, Option.isSome]
theorem Z12 (pfn : Nat) (fn : PageOwner → PageOwner) (l : List PageOwner) : (updateOwner pfn fn l).length = l.length := by
  induction l <;> first | grind [updateOwner] | grind (splits := 20) [updateOwner, Option.isSome]
theorem Z13 (h delta : Nat) (l : List StackRecord) : (decStack h delta l).length ≤ l.length := by
  induction l <;> first | grind [decStack] | grind (splits := 20) [decStack, Option.isSome]
theorem Z14 (h delta : Nat) (l : List StackRecord) : (decStack h delta l).length = l.length := by
  induction l <;> first | grind [decStack] | grind (splits := 20) [decStack, Option.isSome]
theorem Z15 (h delta : Nat) (l : List StackRecord) : sumStackPages (decStack h delta l) ≤ sumStackPages l := by
  induction l <;> first | grind [decStack, sumStackPages] | grind (splits := 20) [decStack, sumStackPages, Option.isSome]
theorem Z16 (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z17 (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z18 (pfn : Nat) (l : List PageOwner) (x : PageOwner) (h : findOwner pfn l = some x) : x ∈ l ∧ (x.pfn == pfn) := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z19 (pfn : Nat) (l : List PageOwner) (h : findOwner pfn l = none) : ∀ x ∈ l, ¬(x.pfn == pfn) := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z20 (pfn len : Nat) (l : List PageOwner) : anyOverlaps pfn len l = true ↔ ∃ x ∈ l, (pfnOverlaps pfn len x.pfn (2 ^ x.order)) := by
  induction l <;> first | grind [anyOverlaps] | grind (splits := 20) [anyOverlaps, Option.isSome]
theorem Z21 (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z22 (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem Z23 (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem Z24 (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem Z25 (pfn len : Nat) (l m : List PageOwner) : anyOverlaps pfn len (l ++ m) = (anyOverlaps pfn len l || anyOverlaps pfn len m) := by
  induction l <;> first | grind [anyOverlaps] | grind (splits := 20) [anyOverlaps, Option.isSome]
theorem Z26 (h : Nat) (l m : List PageOwner) : livePagesForHandle h (l ++ m) = livePagesForHandle h l + livePagesForHandle h m := by
  induction l <;> first | grind [livePagesForHandle] | grind (splits := 20) [livePagesForHandle, Option.isSome]
theorem Z27  (l m : List PageOwner) : sumLivePages  (l ++ m) = sumLivePages  l + sumLivePages  m := by
  induction l <;> first | grind [sumLivePages] | grind (splits := 20) [sumLivePages, Option.isSome]
theorem Z28  (l m : List StackRecord) : sumStackPages  (l ++ m) = sumStackPages  l + sumStackPages  m := by
  induction l <;> first | grind [sumStackPages] | grind (splits := 20) [sumStackPages, Option.isSome]
theorem Z29 (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem Z30 (a : PageOwner) (l : List PageOwner) (h : NoDupNat (l.map (·.pfn))) (h2 : ∀ x ∈ l, x.pfn ≠ a.pfn) : NoDupNat ((l ++ [a]).map (·.pfn)) := by
  rw [Z29] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z31 (pfn : Nat) (fn : PageOwner → PageOwner) (l : List PageOwner) (hf_fn : ∀ x, (fn x).pfn = x.pfn) : ((updateOwner pfn fn l).map (·.pfn)).Sublist (l.map (·.pfn)) := by
  induction l with
  | nil => simp [updateOwner]
  | cons a0 t ih =>
    simp only [updateOwner, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z32 (pfn : Nat) (fn : PageOwner → PageOwner) (l : List PageOwner) (hf_fn : ∀ x, (fn x).pfn = x.pfn) (h : NoDupNat (l.map (·.pfn))) : NoDupNat ((updateOwner pfn fn l).map (·.pfn)) := by
  rw [Z29] at h ⊢; exact h.sublist (Z31 pfn fn l hf_fn)
theorem Z33 (a : PageOwner) (l : List PageOwner) (h : NoDupNat (l.map (·.handle))) (h2 : ∀ x ∈ l, x.handle ≠ a.handle) : NoDupNat ((l ++ [a]).map (·.handle)) := by
  rw [Z29] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z34 (pfn : Nat) (fn : PageOwner → PageOwner) (l : List PageOwner) (hf_fn : ∀ x, (fn x).handle = x.handle) : ((updateOwner pfn fn l).map (·.handle)).Sublist (l.map (·.handle)) := by
  induction l with
  | nil => simp [updateOwner]
  | cons a0 t ih =>
    simp only [updateOwner, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z35 (pfn : Nat) (fn : PageOwner → PageOwner) (l : List PageOwner) (hf_fn : ∀ x, (fn x).handle = x.handle) (h : NoDupNat (l.map (·.handle))) : NoDupNat ((updateOwner pfn fn l).map (·.handle)) := by
  rw [Z29] at h ⊢; exact h.sublist (Z34 pfn fn l hf_fn)
theorem Z36  (k0 : Nat) (l0 : List PageOwner) (e0 : PageOwner) (h : findOwner k0 l0 = some e0) : (if e0.live then 2 ^ e0.order else 0) ≤ sumLivePages l0 := by
  induction l0 with
  | nil => simp [findOwner] at h
  | cons a0 t0 ih =>
    simp only [findOwner] at h; split at h
    · cases h; simp only [sumLivePages]; omega
    · have := ih h; simp only [sumLivePages]; omega
theorem Z37  (k0 : Nat) (l0 : List StackRecord) (e0 : StackRecord) (h : findStack k0 l0 = some e0) : e0.nrBasePages ≤ sumStackPages l0 := by
  induction l0 with
  | nil => simp [findStack] at h
  | cons a0 t0 ih =>
    simp only [findStack] at h; split at h
    · cases h; simp only [sumStackPages]; omega
    · have := ih h; simp only [sumStackPages]; omega
theorem Z38 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z39 (l : List PageOwner) (hn : NoDupNat (l.map (·.pfn))) (x y : PageOwner) (hx : x ∈ l) (hy : y ∈ l) (e : x.pfn = y.pfn) : x = y := by
  rw [Z29] at hn; exact Z38 _ l hn x y hx hy e
theorem Z43 (l : List StackRecord) (hn : NoDupNat (l.map (·.handle))) (x y : StackRecord) (hx : x ∈ l) (hy : y ∈ l) (e : x.handle = y.handle) : x = y := by
  rw [Z29] at hn; exact Z38 _ l hn x y hx hy e
theorem Z45 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (x : PageOwner) (h : x ∈ updateOwner pfn0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateOwner] at h
  | cons a0 t ih => simp only [updateOwner] at h; grind
theorem Z46 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (h : ∀ y ∈ l, y.pfn ≠ pfn0) : updateOwner pfn0 fn0 l = l := by
  induction l with
  | nil => simp [updateOwner]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateOwner, *]
theorem Z47 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : (l.map (·.pfn)).Nodup) (x : PageOwner) (h : x ∈ updateOwner pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateOwner] at h
  | cons a0 t ih => have hz := Z46 pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateOwner] at h; grind
theorem Z48 (h0 : Nat) (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (e : PageOwner) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : livePagesForHandle h0 (updateOwner pfn0 fn0 l) + livePagesForHandle h0 [e] = livePagesForHandle h0 l + livePagesForHandle h0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z46 pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateOwner, livePagesForHandle, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateOwner, livePagesForHandle, c] at *; omega
theorem Z49 (h0 : Nat) (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (e : PageOwner) (hn : NoDupNat (l.map (·.pfn))) (hm : e ∈ l) (hk : e.pfn = pfn0) : livePagesForHandle h0 (updateOwner pfn0 fn0 l) + livePagesForHandle h0 [e] = livePagesForHandle h0 l + livePagesForHandle h0 [fn0 e] := by
  rw [Z29] at hn; exact Z48 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z49 => livePagesForHandle h0 (updateOwner pfn0 fn0 l), e ∈ l
theorem Z50  (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (e : PageOwner) (hn : (l.map (·.pfn)).Nodup) (hm : e ∈ l) (hk : e.pfn = pfn0) : sumLivePages  (updateOwner pfn0 fn0 l) + sumLivePages  [e] = sumLivePages  l + sumLivePages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z46 pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateOwner, sumLivePages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.pfn = pfn0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateOwner, sumLivePages, c] at *; omega
theorem Z51  (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (e : PageOwner) (hn : NoDupNat (l.map (·.pfn))) (hm : e ∈ l) (hk : e.pfn = pfn0) : sumLivePages  (updateOwner pfn0 fn0 l) + sumLivePages  [e] = sumLivePages  l + sumLivePages  [fn0 e] := by
  rw [Z29] at hn; exact Z50 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z51 => sumLivePages  (updateOwner pfn0 fn0 l), e ∈ l
theorem Z52 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (hf : ∀ y, (fn0 y).pfn = y.pfn) : findOwner pfn0 (updateOwner pfn0 fn0 l) = (findOwner pfn0 l).map fn0 := by
  induction l with
  | nil => simp [updateOwner, findOwner]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> simp [updateOwner, findOwner, c, hf, ih]
theorem Z53 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (j : Nat) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hj : j ≠ pfn0) : findOwner j (updateOwner pfn0 fn0 l) = findOwner j l := by
  induction l with
  | nil => simp [updateOwner, findOwner]
  | cons a0 t ih => by_cases c : a0.pfn = pfn0 <;> by_cases c2 : a0.pfn = j <;> first | (simp [updateOwner, findOwner, c, c2, hf, ih]; done) | (simp [updateOwner, findOwner, c, c2, hf, ih] <;> simp_all; done) | grind [updateOwner, findOwner]
theorem Z54 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (y : PageOwner) (hn : NoDupNat (l.map (·.pfn))) (h : y ∈ l) : (y ∈ updateOwner pfn0 fn0 l ∧ y.pfn ≠ pfn0) ∨ (fn0 y ∈ updateOwner pfn0 fn0 l ∧ y.pfn = pfn0) := by
  rw [Z29] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z46 pfn0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pfn = pfn0
      · exact Or.inr ⟨by simp [updateOwner, c], c⟩
      · exact Or.inl ⟨by simp [updateOwner, c], c⟩
    · by_cases c : a0.pfn = pfn0
      · have e : y.pfn ≠ pfn0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateOwner, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateOwner, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateOwner, c, q.1], q.2⟩
grind_pattern Z54 => updateOwner pfn0 fn0 l, y ∈ l
theorem Z55 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (e x : PageOwner) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupNat (l.map (·.pfn))) (hm : e ∈ l) (hk : e.pfn = pfn0) (h : x ∈ updateOwner pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ x = fn0 e := by
  have q := hn; rw [Z29] at q
  rcases Z47 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z39 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z55 => x ∈ updateOwner pfn0 fn0 l, e ∈ l
theorem Z56 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (hf : ∀ y, (fn0 y).pfn = y.pfn) (hn : NoDupNat (l.map (·.pfn))) (x : PageOwner) (h : x ∈ updateOwner pfn0 fn0 l) : (x ∈ l ∧ x.pfn ≠ pfn0) ∨ ∃ y ∈ l, y.pfn = pfn0 ∧ x = fn0 y := by
  rw [Z29] at hn; exact Z47 (hf := hf) (hn := hn) (h := h) ..
theorem Z57 (h0 delta0 : Nat) (l : List StackRecord) (x : StackRecord) (h : x ∈ decStack h0 delta0 l) : x ∈ l ∨ ∃ y ∈ l, y.handle = h0 ∧ x = (fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y := by
  induction l with
  | nil => simp [decStack] at h
  | cons a0 t ih => simp only [decStack] at h; grind
theorem Z58 (h0 delta0 : Nat) (l : List StackRecord) (h : ∀ y ∈ l, y.handle ≠ h0) : decStack h0 delta0 l = l := by
  induction l with
  | nil => simp [decStack]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [decStack, *]
theorem Z59 (h0 delta0 : Nat) (l : List StackRecord) (hf : ∀ y, ((fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y).handle = y.handle) (hn : (l.map (·.handle)).Nodup) (x : StackRecord) (h : x ∈ decStack h0 delta0 l) : (x ∈ l ∧ x.handle ≠ h0) ∨ ∃ y ∈ l, y.handle = h0 ∧ x = (fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y := by
  induction l with
  | nil => simp [decStack] at h
  | cons a0 t ih => have hz := Z58 h0 delta0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [decStack] at h; grind
theorem Z60  (h0 delta0 : Nat) (l : List StackRecord) (e : StackRecord) (hn : (l.map (·.handle)).Nodup) (hm : e ∈ l) (hk : e.handle = h0) : sumStackPages  (decStack h0 delta0 l) + sumStackPages  [e] = sumStackPages  l + sumStackPages  [(fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z58 h0 delta0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [decStack, sumStackPages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.handle = h0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [decStack, sumStackPages, c] at *; omega
theorem Z61  (h0 delta0 : Nat) (l : List StackRecord) (e : StackRecord) (hn : NoDupNat (l.map (·.handle))) (hm : e ∈ l) (hk : e.handle = h0) : sumStackPages  (decStack h0 delta0 l) + sumStackPages  [e] = sumStackPages  l + sumStackPages  [(fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) e] := by
  rw [Z29] at hn; exact Z60 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z61 => sumStackPages  (decStack h0 delta0 l), e ∈ l
theorem Z62 (h0 delta0 : Nat) (l : List StackRecord) (hf : ∀ y, ((fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y).handle = y.handle) : findStack h0 (decStack h0 delta0 l) = (findStack h0 l).map (fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) := by
  induction l with
  | nil => simp [decStack, findStack]
  | cons a0 t ih => by_cases c : a0.handle = h0 <;> simp [decStack, findStack, c, hf, ih]
theorem Z63 (h0 delta0 : Nat) (l : List StackRecord) (j : Nat) (hf : ∀ y, ((fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y).handle = y.handle) (hj : j ≠ h0) : findStack j (decStack h0 delta0 l) = findStack j l := by
  induction l with
  | nil => simp [decStack, findStack]
  | cons a0 t ih => by_cases c : a0.handle = h0 <;> by_cases c2 : a0.handle = j <;> first | (simp [decStack, findStack, c, c2, hf, ih]; done) | (simp [decStack, findStack, c, c2, hf, ih] <;> simp_all; done) | grind [decStack, findStack]
theorem Z64 (h0 delta0 : Nat) (l : List StackRecord) (y : StackRecord) (hn : NoDupNat (l.map (·.handle))) (h : y ∈ l) : (y ∈ decStack h0 delta0 l ∧ y.handle ≠ h0) ∨ ((fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y ∈ decStack h0 delta0 l ∧ y.handle = h0) := by
  rw [Z29] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z58 h0 delta0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.handle = h0
      · exact Or.inr ⟨by simp [decStack, c], c⟩
      · exact Or.inl ⟨by simp [decStack, c], c⟩
    · by_cases c : a0.handle = h0
      · have e : y.handle ≠ h0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [decStack, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [decStack, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [decStack, c, q.1], q.2⟩
grind_pattern Z64 => decStack h0 delta0 l, y ∈ l
theorem Z65 (h0 delta0 : Nat) (l : List StackRecord) (e x : StackRecord) (hf : ∀ y, ((fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y).handle = y.handle) (hn : NoDupNat (l.map (·.handle))) (hm : e ∈ l) (hk : e.handle = h0) (h : x ∈ decStack h0 delta0 l) : (x ∈ l ∧ x.handle ≠ h0) ∨ x = (fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) e := by
  have q := hn; rw [Z29] at q
  rcases Z59 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z43 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z65 => x ∈ decStack h0 delta0 l, e ∈ l
theorem Z66 (h0 delta0 : Nat) (l : List StackRecord) (hf : ∀ y, ((fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y).handle = y.handle) (hn : NoDupNat (l.map (·.handle))) (x : StackRecord) (h : x ∈ decStack h0 delta0 l) : (x ∈ l ∧ x.handle ≠ h0) ∨ ∃ y ∈ l, y.handle = h0 ∧ x = (fun w1 : StackRecord => { w1 with nrBasePages := w1.nrBasePages - delta0 }) y := by
  rw [Z29] at hn; exact Z59 (hf := hf) (hn := hn) (h := h) ..
theorem Z67 (pfn0 : Nat) (l : List PageOwner) (e : PageOwner) (h : findOwner pfn0 l = some e) : e ∈ l ∧ (e.pfn == pfn0) := by
  induction l generalizing e with
  | nil => simp [findOwner] at h
  | cons a0 t ih => first | grind [findOwner] | (simp only [findOwner] at h; (repeat' split at h) <;> grind)
grind_pattern Z67 => findOwner pfn0 l, some e
theorem Z68 (pfn0 : Nat) (l : List PageOwner) (e : PageOwner) (h : findOwner pfn0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findOwner] at h
  | cons a0 t ih => first | grind [findOwner] | (simp only [findOwner] at h; (repeat' split at h) <;> grind)
theorem Z69 (h0 : Nat) (l : List StackRecord) (e : StackRecord) (h : findStack h0 l = some e) : e ∈ l ∧ (e.handle == h0) := by
  induction l generalizing e with
  | nil => simp [findStack] at h
  | cons a0 t ih => first | grind [findStack] | (simp only [findStack] at h; (repeat' split at h) <;> grind)
grind_pattern Z69 => findStack h0 l, some e
theorem Z70 (h0 : Nat) (l : List StackRecord) (e : StackRecord) (h : findStack h0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findStack] at h
  | cons a0 t ih => first | grind [findStack] | (simp only [findStack] at h; (repeat' split at h) <;> grind)
theorem Z71 (h0 : Nat) (l : List PageOwner) (e : PageOwner) (h : e ∈ l) : livePagesForHandle h0 [e] ≤ livePagesForHandle h0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [livePagesForHandle]; omega
                    · have := ih g; simp only [livePagesForHandle] at *; omega
grind_pattern Z71 => livePagesForHandle h0 l, e ∈ l
theorem Z72  (l : List PageOwner) (e : PageOwner) (h : e ∈ l) : sumLivePages  [e] ≤ sumLivePages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLivePages]; omega
                    · have := ih g; simp only [sumLivePages] at *; omega
grind_pattern Z72 => sumLivePages  l, e ∈ l
theorem Z73  (l : List StackRecord) (e : StackRecord) (h : e ∈ l) : sumStackPages  [e] ≤ sumStackPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumStackPages]; omega
                    · have := ih g; simp only [sumStackPages] at *; omega
grind_pattern Z73 => sumStackPages  l, e ∈ l
theorem Z74 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) : updateOwner pfn0 fn0 l = l.map (fun y => (if y.pfn == pfn0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateOwner, List.map_cons, ih]
theorem Z75 (pfn0 : Nat) (fn0 : PageOwner → PageOwner) (l : List PageOwner) (x : PageOwner) (h : x ∈ updateOwner pfn0 fn0 l) : ∃ y ∈ l, x = (if y.pfn == pfn0 then fn0 y else y) := by
  rw [Z74] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern Z75 => x ∈ updateOwner pfn0 fn0 l
theorem Z76  (h0 delta0 : Nat) (l : List StackRecord) : sumStackPages  (decStack h0 delta0 l) ≤ sumStackPages  l := by
  induction l with
  | nil => simp [decStack, sumStackPages]
  | cons a0 t ih => simp only [decStack, sumStackPages]; (repeat' split) <;> simp_all [sumStackPages] <;> omega
grind_pattern Z76 => sumStackPages  (decStack h0 delta0 l)
def cn (g : PageOwner → Nat) : List PageOwner → Nat | [] => 0 | b :: r => g b + cn g r
theorem uo (i : Nat) (f : PageOwner → PageOwner) (l : List PageOwner) (h : i ∉ l.map (·.pfn)) : updateOwner i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateOwner]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : PageOwner → PageOwner) (l : List PageOwner) (p : PageOwner) (h : findOwner i l = some p) (n : NoDupNat (l.map (·.pfn))) (hk : (f p).pfn = p.pfn) : (p ∈ l ∧ p.pfn = i) ∧ (updateOwner i f l).map (·.pfn) = l.map (·.pfn) ∧ (∀ x ∈ updateOwner i f l, x = f p ∨ (x ∈ l ∧ x.pfn ≠ i)) ∧ (∀ g : PageOwner → Nat, cn g (updateOwner i f l) + g p = cn g l + g (f p)) ∧ findOwner i (updateOwner i f l) = some (f p) ∧ f p ∈ updateOwner i f l ∧ ∀ y ∈ l, y.pfn ≠ i → y ∈ updateOwner i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findOwner] at h; simp only [updateOwner]; split at h
    · rename_i z; cases h; have z' : p.pfn = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findOwner]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.pfn ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findOwner]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
def LP (h : Nat) (p : PageOwner) : Nat := if p.live && p.handle == h then 2 ^ p.order else 0
def LA (p : PageOwner) : Nat := if p.live then 2 ^ p.order else 0
theorem s1 (h : Nat) (l : List PageOwner) : livePagesForHandle h l = cn (LP h) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [livePagesForHandle, cn, ih, LP]
theorem s2 (l : List PageOwner) : sumLivePages l = cn LA l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [sumLivePages, cn, ih, LA]
theorem cl (g : PageOwner → Nat) (l : List PageOwner) (p : PageOwner) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
theorem c0 (h : Nat) (l : List PageOwner) (z : ∀ p ∈ l, p.live = true → p.handle ≠ h) : cn (LP h) l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [cn]; rw [ih fun p m => z p (List.mem_cons_of_mem _ m)]; have := z a (by simp); simp only [LP]; rw [if_neg]; simp only [Bool.and_eq_true, beq_iff_eq]; exact fun k => this k.1 k.2
def SF (F : Nat → Nat) (S : List StackRecord) : Prop := NoDupNat (S.map (·.handle)) ∧ ∀ r ∈ S, r.nrBasePages = F r.handle
theorem ic (h d : Nat) (F : Nat → Nat) (S : List StackRecord) (n : SF F S) (z : h ∉ S.map (·.handle) → F h = 0) : SF (fun k => F k + if k = h then d else 0) (incStack h d S) ∧ (∀ k, k ∈ (incStack h d S).map (·.handle) ↔ k = h ∨ k ∈ S.map (·.handle)) ∧ sumStackPages (incStack h d S) = sumStackPages S + d := by
  induction S with
  | nil => have := z (by simp); refine ⟨⟨⟨by simp, trivial⟩, fun r m => ?_⟩, fun k => by simp [incStack], by simp [incStack, sumStackPages]⟩
           rw [List.mem_singleton.1 m]; simp [this]
  | cons a t ih =>
    obtain ⟨n1, n2⟩ := n; simp only [incStack]; split
    · rename_i y; have y : a.handle = h := by simpa using y
      refine ⟨⟨n1, fun r m => ?_⟩, fun k => ?_, by simp only [sumStackPages]; omega⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp [y]; rw [n2 a (by simp), y]
        · have : r.handle ≠ h := fun q => n1.1 (List.mem_map.2 ⟨r, m, q.trans y.symm⟩)
          simp only [this, if_false]; exact n2 r (List.mem_cons_of_mem _ m)
      · simp only [List.map_cons, List.mem_cons, y]; exact ⟨fun q => Or.inr q, fun q => q.elim Or.inl id⟩
    · rename_i y; have y : a.handle ≠ h := by simpa using y
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih ⟨n1.2, fun r m => n2 r (List.mem_cons_of_mem _ m)⟩ fun q => z fun m => (List.mem_cons.1 m).elim (fun e => y e.symm) q
      refine ⟨⟨⟨fun m => ((i3 _).1 m).elim y n1.1, i1⟩, fun r m => ?_⟩, fun k => ?_, by simp only [sumStackPages, i4]; omega⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp only [y, if_false]; exact n2 a (by simp)
        · exact i2 r m
      · simp only [List.map_cons, List.mem_cons, i3]; exact ⟨fun q => q.elim (fun e => Or.inr (Or.inl e)) (fun q => q.elim Or.inl fun q => Or.inr (Or.inr q)), fun q => q.elim (fun e => Or.inr (Or.inl e)) (fun q => q.elim Or.inl fun q => Or.inr (Or.inr q))⟩
theorem dcs (h d : Nat) (F : Nat → Nat) (S : List StackRecord) (n : SF F S) (z : h ∈ S.map (·.handle)) (le : d ≤ F h) : SF (fun k => F k - if k = h then d else 0) (decStack h d S) ∧ (decStack h d S).map (·.handle) = S.map (·.handle) ∧ sumStackPages (decStack h d S) + d = sumStackPages S := by
  induction S with
  | nil => cases z
  | cons a t ih =>
    obtain ⟨n1, n2⟩ := n; simp only [decStack]; split
    · rename_i y; have y : a.handle = h := by simpa using y
      have q := n2 a (by simp); rw [y] at q
      refine ⟨⟨n1, fun r m => ?_⟩, rfl, by simp only [sumStackPages]; omega⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; simp [y]; rw [q]
      · have : r.handle ≠ h := fun q => n1.1 (List.mem_map.2 ⟨r, m, q.trans y.symm⟩)
        simp only [this, if_false]; exact n2 r (List.mem_cons_of_mem _ m)
    · rename_i y; have y : a.handle ≠ h := by simpa using y
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih ⟨n1.2, fun r m => n2 r (List.mem_cons_of_mem _ m)⟩ ((List.mem_cons.1 z).resolve_left fun e => y e.symm)
      refine ⟨⟨⟨by rw [i3]; exact n1.1, i1⟩, fun r m => ?_⟩, by simp only [List.map_cons, i3], by simp only [sumStackPages]; omega⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; simp only [y, if_false]; exact n2 a (by simp)
      · exact i2 r m
def D (p q : PageOwner) : Prop := p.pfn + 2 ^ p.order ≤ q.pfn ∨ q.pfn + 2 ^ q.order ≤ p.pfn
def B (p : PageOwner) : Prop := p.handle > 0 ∧ p.order ≤ 10 ∧ (p.live = true → p.freeHandle = 0) ∧ (p.live = false → p.freeHandle > 0)
def O1 (O : List PageOwner) : Prop := NoDupNat (O.map (·.pfn)) ∧ (∀ p ∈ O, ∀ q ∈ O, p.pfn ≠ q.pfn → D p q) ∧ ∀ p ∈ O, B p
def SS (S : List StackRecord) (O : List PageOwner) : Prop := SF (fun k => cn (LP k) O) S ∧ (∀ k ∈ S.map (·.handle), 0 < k) ∧ (∀ p ∈ O, p.live = true → p.handle ∈ S.map (·.handle)) ∧ sumStackPages S = cn LA O
theorem kv (s : PageOwnerState) : ValidPageOwner s ↔ O1 s.owners ∧ SS s.stacks s.owners ∧ s.totalLivePages = cn LA s.owners := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; rw [s2] at h7
    exact ⟨⟨h1, h3, h4⟩, ⟨⟨h2, fun r m => by rw [(h5 r m).2, s1]⟩, fun k m => (by obtain ⟨r, m, q⟩ := List.mem_map.1 m; rw [← q]; exact (h5 r m).1), fun p m l => (by obtain ⟨r, m, q⟩ := h6 p m l; exact List.mem_map.2 ⟨r, m, q⟩), by rw [← h8, h7]⟩, h7⟩
  · intro ⟨⟨h1, h3, h4⟩, ⟨⟨h2, h5⟩, h5', h6, h8⟩, h7⟩
    exact ⟨h1, h2, h3, h4, fun r m => ⟨h5' _ (List.mem_map.2 ⟨r, m, rfl⟩), by rw [s1]; exact h5 r m⟩, fun p m l => (by obtain ⟨r, m, q⟩ := List.mem_map.1 (h6 p m l); exact ⟨r, m, q⟩), by rw [s2]; exact h7, by rw [h8]; exact h7⟩
theorem sx (S : List StackRecord) (F G : Nat → Nat) (h : SF F S) (e : ∀ k, F k = G k) : SF G S := ⟨h.1, fun r m => (h.2 r m).trans (e _)⟩
theorem ov (a n : Nat) (l : List PageOwner) (h : ¬ anyOverlaps a n l = true) : ∀ p ∈ l, a + n ≤ p.pfn ∨ p.pfn + 2 ^ p.order ≤ a := by
  induction l with
  | nil => intro p m; cases m
  | cons b t ih => simp only [anyOverlaps, Bool.or_eq_true, not_or, pfnOverlaps, Bool.and_eq_true, decide_eq_true_eq] at h; intro p m; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · exact ih h.2 p m
theorem o1 (O : List PageOwner) (h : O1 O) (i : Nat) (p : PageOwner) (e : findOwner i O = some p) (f : PageOwner → PageOwner) (hk : (f p).pfn = p.pfn) (hb : B (f p)) (ho : 2 ^ (f p).order ≤ 2 ^ p.order) : O1 (updateOwner i f O) := by
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, -⟩ := ku i f _ p e h1 hk
  refine ⟨by rw [a2]; exact h1, fun x mx y my n => ?_, fun x m => ?_⟩
  · rcases a3 x mx with q | q <;> rcases a3 y my with r | r
    · rw [q, r] at n; exact absurd rfl n
    · rw [q]; have := h2 p a1 y r.1 (by rw [a0]; exact Ne.symm r.2); unfold D at this ⊢; omega
    · rw [r]; have := h2 x q.1 p a1 (by rw [a0]; exact q.2); unfold D at this ⊢; omega
    · exact h2 x q.1 y r.1 n
  · rcases a3 x m with q | q
    · rw [q]; exact hb
    · exact h3 x q.1
theorem oc (O : List PageOwner) (h : O1 O) (p : PageOwner) (hb : B p) (n : ∀ q ∈ O, D p q) : O1 (p :: O) := by
  have w := Nat.two_pow_pos p.order
  refine ⟨⟨fun m => ?_, h.1⟩, fun x mx y my k => ?_, fun x m => ?_⟩
  · obtain ⟨q, m, e⟩ := List.mem_map.1 m; have e : q.pfn = p.pfn := e; have := n q m; have := Nat.two_pow_pos q.order; unfold D at *; omega
  · rcases List.mem_cons.1 mx with q | q <;> rcases List.mem_cons.1 my with r | r
    · rw [q, r] at k; exact absurd rfl k
    · rw [q]; exact n y r
    · rw [r]; exact Or.symm (n x q)
    · exact h.2.1 x q y r k
  · rcases List.mem_cons.1 m with m | m
    · rw [m]; exact hb
    · exact h.2.2 x m
theorem Z77 (s : PageOwnerState) (o : PageOwnerOp) (hv : ValidPageOwner s) : ValidPageOwner (stepPageOwner s o) := by
  have h := (kv s).1 hv; obtain ⟨h1, ⟨g1, g2, g3, g4⟩, h3⟩ := h
  cases o with
  | setPageOwner i n h f =>
    simp only [stepPageOwner]; split
    · exact hv
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq, decide_eq_true_eq] at z; have V := ov _ _ _ z.2
      obtain ⟨j1, j2, j3⟩ := ic h (2 ^ n) _ _ g1 fun q => c0 _ _ fun p m l k => q (by rw [← k]; exact g3 p m l)
      refine (kv _).2 ⟨oc _ h1 _ ⟨Nat.pos_of_ne_zero z.1.1, by (try dsimp only); omega, fun _ => rfl, fun k => (by cases k)⟩ fun q m => V q m, ⟨sx _ _ _ j1 fun k => ?_, fun k m => ?_, fun p m l => ?_, ?_⟩, ?_⟩
      · simp only [cn, LP]; by_cases y : k = h
        · simp [y]; omega
        · simp [y, Ne.symm y]
      · rcases (j2 k).1 m with q | q
        · rw [q]; exact Nat.pos_of_ne_zero z.1.1
        · exact g2 k q
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact (j2 _).2 (Or.inl rfl)
        · exact (j2 _).2 (Or.inr (g3 p m l))
      · (try dsimp only); rw [j3, g4]; simp only [cn, LA]; simp; omega
      · simp only [cn, LA]; simp; omega
  | splitPageOwner i =>
    simp only [stepPageOwner]; split
    · exact hv
    · rename_i p e; split
      · exact hv
      · rename_i z; have z : p.live = true ∧ p.order ≠ 0 := by simpa using z
        obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku i (fun x => { x with order := p.order - 1 }) _ p e h1.1 rfl
        have T : 2 ^ p.order = 2 ^ (p.order - 1) + 2 ^ (p.order - 1) := by
          obtain ⟨k, q⟩ : ∃ k, p.order = k + 1 := ⟨p.order - 1, by omega⟩; rw [q, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega
        have P := Nat.two_pow_pos (p.order - 1); obtain ⟨b1, b2, b3, b4⟩ := h1.2.2 p a1
        refine (kv _).2 ⟨oc _ (o1 _ h1 i p e _ (by rfl) ⟨b1, by (try dsimp only); omega, b3, b4⟩ (by (try dsimp only); omega)) _ ⟨b1, by (try dsimp only); omega, fun _ => rfl, fun k => (by cases k)⟩ fun q m => ?_, ⟨sx _ _ _ g1 fun k => ?_, g2, fun q m l => ?_, ?_⟩, ?_⟩
        · rcases a3 q m with r | r
          · rw [r]; unfold D; (try dsimp only); omega
          · have := h1.2.1 p a1 q r.1 (by rw [a0]; exact Ne.symm r.2); unfold D at this ⊢; (try dsimp only); omega
        · have w := a4 (LP k); simp only [cn]; simp only [LP, z.1] at w ⊢; by_cases y : p.handle = k
          · simp [y] at w ⊢; simp only [LP] at *; omega
          · simp [y] at w ⊢; simp only [LP] at *; omega
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact g3 p a1 z.1
          · rcases a3 q m with r | r
            · rw [r]; exact g3 p a1 z.1
            · exact g3 q r.1 l
        · have w := a4 LA; (try dsimp only); rw [g4]; simp only [cn]; simp [LA, z.1] at w ⊢; omega
        · have w := a4 LA; (try dsimp only); rw [h3]; simp only [cn]; simp [LA, z.1] at w ⊢; omega
  | resetPageOwner i f =>
    simp only [stepPageOwner]; split
    · exact hv
    · rename_i p e; split
      · exact hv
      · rename_i z; have z : p.live = true ∧ f ≠ 0 := by simpa using z
        obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku i (fun x => { x with live := false, freeHandle := f }) _ p e h1.1 rfl
        obtain ⟨b1, b2, b3, b4⟩ := h1.2.2 p a1
        have L1 := cl (LP p.handle) _ p a1; have L2 := cl LA _ p a1; rw [show LP p.handle p = 2 ^ p.order from by simp [LP, z.1]] at L1; rw [show LA p = 2 ^ p.order from by simp [LA, z.1]] at L2
        obtain ⟨j1, j2, j3⟩ := dcs p.handle (2 ^ p.order) _ _ g1 (g3 p a1 z.1) L1
        have w := a4 LA; rw [show LA p = 2 ^ p.order from by simp [LA, z.1], show LA { p with live := false, freeHandle := f } = 0 from by simp [LA]] at w
        refine (kv _).2 ⟨o1 _ h1 i p e _ (by rfl) ⟨b1, b2, fun k => (by cases k), fun _ => Nat.pos_of_ne_zero z.2⟩ (Nat.le_refl _), ⟨sx _ _ _ j1 fun k => ?_, by (try dsimp only); rw [j2]; exact g2, fun q m l => ?_, by (try dsimp only); omega⟩, by (try dsimp only); omega⟩
        · have w := a4 (LP k); rw [show LP k { p with live := false, freeHandle := f } = 0 from by simp [LP]] at w; (try dsimp only); by_cases y : k = p.handle
          · rw [y] at w ⊢; rw [show LP p.handle p = 2 ^ p.order from by simp [LP, z.1]] at w; rw [if_pos rfl]; omega
          · rw [show LP k p = 0 from by simp [LP, Ne.symm y]] at w; rw [if_neg y]; omega
        · (try dsimp only); rw [j2]; rcases a3 q m with r | r
          · rw [r] at l; cases l
          · exact g3 q r.1 l
  | copyPageOwner i j =>
    simp only [stepPageOwner]; split
    · exact hv
    · split
      · rename_i p q e1 e2; split
        · exact hv
        · rename_i z; have z : (p.live = true ∧ q.live = true) ∧ p.order = q.order := by simpa using z
          have p1 := (ku i id _ p e1 h1.1 rfl).1.1
          obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku j (fun x => { x with handle := p.handle, gfpMask := p.gfpMask }) _ q e2 h1.1 rfl
          obtain ⟨b1, b2, b3, b4⟩ := h1.2.2 q a1
          have w := a4 LA; rw [show LA { q with handle := p.handle, gfpMask := p.gfpMask } = LA q from rfl] at w
          have X := o1 _ h1 j q e2 (fun x => { x with handle := p.handle, gfpMask := p.gfpMask }) (by rfl) ⟨(h1.2.2 p p1).1, b2, b3, b4⟩ (Nat.le_refl _)
          have Y : ∀ k, cn (LP k) (updateOwner j (fun x => { x with handle := p.handle, gfpMask := p.gfpMask }) s.owners) + (if k = q.handle then 2 ^ q.order else 0) = cn (LP k) s.owners + (if k = p.handle then 2 ^ q.order else 0) := fun k => by
            have w := a4 (LP k); rw [show LP k q = if k = q.handle then 2 ^ q.order else 0 from (by unfold LP; rw [z.1.2]; by_cases u : k = q.handle; all_goals first | (simp [u]; done) | (simp [u, Ne.symm u]; done)), show LP k { q with handle := p.handle, gfpMask := p.gfpMask } = if k = p.handle then 2 ^ q.order else 0 from (by unfold LP; (try dsimp only); rw [z.1.2]; by_cases u : k = p.handle; all_goals first | (simp [u]; done) | (simp [u, Ne.symm u]; done))] at w; exact w
          refine (kv _).2 ⟨X, ?_, by (try dsimp only); omega⟩; (try dsimp only); split
          · rename_i y; have y : p.handle = q.handle := by simpa using y
            refine ⟨sx _ _ _ g1 fun k => ?_, g2, fun u m l => ?_, by omega⟩
            · have := Y k; rw [y] at this ⊢; exact (Nat.add_right_cancel this).symm
            · rcases a3 u m with r | r
              · rw [r]; exact g3 p p1 z.1.1
              · exact g3 u r.1 l
          · rename_i y; have y : ¬ p.handle = q.handle := by simpa using y
            have L1 := cl (LP q.handle) _ q a1; rw [show LP q.handle q = 2 ^ q.order from by simp [LP, z.1.2]] at L1
            obtain ⟨j1, j2, j3⟩ := dcs q.handle (2 ^ q.order) _ _ g1 (g3 q a1 z.1.2) L1
            have km := g3 p p1 z.1.1; obtain ⟨i1, i2, i3⟩ := ic p.handle (2 ^ q.order) _ _ j1 fun k => absurd (by rw [j2]; exact km) k
            refine ⟨sx _ _ _ i1 fun k => ?_, fun k m => ?_, fun u m l => ?_, by omega⟩
            · have := Y k; (try dsimp only); by_cases c : k = q.handle
              · rw [c] at this ⊢; rw [if_pos rfl, if_neg (Ne.symm y)] at this ⊢; omega
              · rw [if_neg c] at this ⊢; omega
            · rcases (i2 k).1 m with r | r
              · rw [r]; exact g2 _ km
              · rw [j2] at r; exact g2 k r
            · rw [i2, j2]; rcases a3 u m with r | r
              · rw [r]; exact Or.inl rfl
              · exact Or.inr (g3 u r.1 l)
      · exact hv



theorem Z78 (ops : List PageOwnerOp) : ∀ s, ValidPageOwner s → ValidPageOwner (runPageOwner s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z77 s a h)
theorem Z79  : ValidPageOwner (initPageOwner ) := by
  first | (simp [ValidPageOwner, initPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done) | grind [ValidPageOwner, initPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70] | (simp [ValidPageOwner, initPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; omega)
theorem Z80  (ops : List PageOwnerOp) : ValidPageOwner (runPageOwner (initPageOwner ) ops) := Z78 ops _ (Z79 )
grind_pattern Z80 => runPageOwner (initPageOwner ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z78)); apply And.intro) | intro _)
  · (with_reducible apply Z78; first | (simp [ValidPageOwner, initPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done) | grind [ValidPageOwner, initPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70] | (simp [ValidPageOwner, initPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; omega))
  · (simp_all [NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, initPageOwner, stepPageOwner, runPageOwner, ValidPageOwner, pageOwnerWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done)
  · (simp_all [NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, initPageOwner, stepPageOwner, runPageOwner, ValidPageOwner, pageOwnerWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done)
  · grind [ValidPageOwner, stepPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]
  · grind [ValidPageOwner, stepPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]
  · (simp_all [NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, initPageOwner, stepPageOwner, runPageOwner, ValidPageOwner, pageOwnerWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done)
  · (simp_all [NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, initPageOwner, stepPageOwner, runPageOwner, ValidPageOwner, pageOwnerWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done)
  · (simp_all [NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, initPageOwner, stepPageOwner, runPageOwner, ValidPageOwner, pageOwnerWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done)
  · (simp_all [NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, initPageOwner, stepPageOwner, runPageOwner, ValidPageOwner, pageOwnerWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]; done)
  · grind [ValidPageOwner, stepPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]
  · grind [ValidPageOwner, stepPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]
  · grind [ValidPageOwner, stepPageOwner, NoDupNat, findOwner, updateOwner, findStack, incStack, decStack, pfnOverlaps, anyOverlaps, livePagesForHandle, sumLivePages, sumStackPages, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z30, Z32, Z33, Z35, Z36, Z37, Z45, Z52, Z53, Z56, Z57, Z62, Z63, Z66, Z68, Z70]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
