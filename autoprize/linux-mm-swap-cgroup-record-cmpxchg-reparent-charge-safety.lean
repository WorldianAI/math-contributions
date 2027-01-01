/-
  AutoPrize (autoprize.org), problem linux-mm-swap-cgroup-record-cmpxchg-reparent-charge-safety
  Accepted 2026-12-31, proof id 60165, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List SwapSlot) (e : SwapSlot) (h : findSwapSlot k l = some e) : e ∈ l ∧ e.slotId = k := by
  induction l <;> first | grind [findSwapSlot] | grind (splits := 20) [findSwapSlot, Option.isSome]
theorem Z1 (k : Nat) (l : List SwapSlot) (h : findSwapSlot k l = none) : ∀ e ∈ l, e.slotId ≠ k := by
  induction l <;> first | grind [findSwapSlot] | grind (splits := 20) [findSwapSlot, Option.isSome]
theorem Z2 (k : Nat) (l : List SwapSlot) (h : (findSwapSlot k l).isSome = false) : findSwapSlot k l = none := by
  induction l <;> first | grind [findSwapSlot, Option.isSome] | grind (splits := 20) [findSwapSlot, Option.isSome, Option.isSome]
theorem Z3 (l : List SwapSlot) (e : SwapSlot) (hn : NoDupSlots l) (h : e ∈ l) : findSwapSlot e.slotId l = some e := by
  induction l <;> first | grind [findSwapSlot, NoDupSlots] | grind (splits := 20) [findSwapSlot, NoDupSlots, Option.isSome]
theorem Z4 (k : Nat) (l : List SwapSlot) (e : SwapSlot) (h : findSwapSlot k l = some e) : ((if e.ownerCg != 0 then 1 else 0)) ≤ countChargedSlots l := by
  induction l <;> first | grind [findSwapSlot, countChargedSlots] | grind (splits := 20) [findSwapSlot, countChargedSlots, Option.isSome]
theorem Z5 (k : Nat) (l : List CgCharge) (e : CgCharge) (h : findCg k l = some e) : e ∈ l ∧ e.cgId = k := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem Z6 (k : Nat) (l : List CgCharge) (h : findCg k l = none) : ∀ e ∈ l, e.cgId ≠ k := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem Z7 (k : Nat) (l : List CgCharge) (h : (findCg k l).isSome = false) : findCg k l = none := by
  induction l <;> first | grind [findCg, Option.isSome] | grind (splits := 20) [findCg, Option.isSome, Option.isSome]
theorem Z8 (l : List CgCharge) (e : CgCharge) (hn : NoDupCgs l) (h : e ∈ l) : findCg e.cgId l = some e := by
  induction l <;> first | grind [findCg, NoDupCgs] | grind (splits := 20) [findCg, NoDupCgs, Option.isSome]
theorem Z9 (k : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (x : CgCharge) (h : x ∈ updCg k fn l) : x ∈ l ∨ ∃ e, findCg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCg, updCg] | grind (splits := 20) [findCg, updCg, Option.isSome]
theorem Z10 (k : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (hf : ∀ e, (fn e).cgId = e.cgId) : findCg k (updCg k fn l) = (findCg k l).map fn := by
  induction l <;> first | grind [findCg, updCg] | grind (splits := 20) [findCg, updCg, Option.isSome]
theorem Z11 (k j : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (hf : ∀ e, (fn e).cgId = e.cgId) (h : j ≠ k) : findCg j (updCg k fn l) = findCg j l := by
  induction l <;> first | grind [findCg, updCg] | grind (splits := 20) [findCg, updCg, Option.isSome]
theorem Z12 (k : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (x : CgCharge) (hf : ∀ e, (fn e).cgId = e.cgId) (hn : NoDupCgs l) (h : x ∈ updCg k fn l) : (x ∈ l ∧ x.cgId ≠ k) ∨ ∃ e, findCg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findCg, updCg, NoDupCgs, Z9, Z5] | grind (splits := 20) [findCg, updCg, NoDupCgs, Z9, Z5, Option.isSome]
theorem Z13 (k : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (e : CgCharge) (h : findCg k l = some e) : sumCgPages (updCg k fn l) + (e.pages) = sumCgPages l + ((fn e).pages) := by
  induction l <;> first | grind [findCg, updCg, sumCgPages] | grind (splits := 20) [findCg, updCg, sumCgPages, Option.isSome]
theorem Z14 (k : Nat) (l : List CgCharge) (e : CgCharge) (h : findCg k l = some e) : (e.pages) ≤ sumCgPages l := by
  induction l <;> first | grind [findCg, sumCgPages] | grind (splits := 20) [findCg, sumCgPages, Option.isSome]
theorem Z15 (k : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) : (updCg k fn l).length = l.length := by
  induction l <;> first | grind [updCg] | grind (splits := 20) [updCg, Option.isSome]
theorem Z16 (k : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (hf : ∀ e, (fn e).cgId = e.cgId) (h : NoDupCgs l) : NoDupCgs (updCg k fn l) := by
  induction l <;> first | grind [updCg, NoDupCgs, Z5, Z9] | grind (splits := 20) [updCg, NoDupCgs, Z5, Z9, Option.isSome]
theorem Z17 (l m : List SwapSlot) : countChargedSlots (l ++ m) = countChargedSlots l + countChargedSlots m := by
  induction l <;> first | grind [countChargedSlots] | grind (splits := 20) [countChargedSlots, Option.isSome]
theorem Z18 (l m : List CgCharge) : sumCgPages (l ++ m) = sumCgPages l + sumCgPages m := by
  induction l <;> first | grind [sumCgPages] | grind (splits := 20) [sumCgPages, Option.isSome]
theorem Z19 (l : List SwapSlot) (a : SwapSlot) (h : NoDupSlots l) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : NoDupSlots (l ++ [a]) := by
  induction l <;> first | grind [NoDupSlots] | grind (splits := 20) [NoDupSlots, Option.isSome]
theorem Z20 (l : List CgCharge) (a : CgCharge) (h : NoDupCgs l) (h2 : ∀ x ∈ l, x.cgId ≠ a.cgId) : NoDupCgs (l ++ [a]) := by
  induction l <;> first | grind [NoDupCgs] | grind (splits := 20) [NoDupCgs, Option.isSome]
theorem Z21 (sid : Nat) (newCg : Nat) (l : List SwapSlot) : (updSwapSlot sid newCg l).length ≤ l.length := by
  induction l <;> first | grind [updSwapSlot] | grind (splits := 20) [updSwapSlot, Option.isSome]
theorem Z22 (sid : Nat) (newCg : Nat) (l : List SwapSlot) : (updSwapSlot sid newCg l).length = l.length := by
  induction l <;> first | grind [updSwapSlot] | grind (splits := 20) [updSwapSlot, Option.isSome]
theorem Z23 (sid : Nat) (newCg : Nat) (l : List SwapSlot) (x : SwapSlot) (h : x ∈ updSwapSlot sid newCg l) : ∃ y ∈ l, y.slotId = x.slotId := by
  induction l <;> first | grind [updSwapSlot] | grind (splits := 20) [updSwapSlot, Option.isSome]
theorem Z24 (sid : Nat) (newCg : Nat) (l : List SwapSlot) (h : NoDupSlots l) : NoDupSlots (updSwapSlot sid newCg l) := by
  induction l <;> first | grind [updSwapSlot, NoDupSlots, Z23] | grind (splits := 20) [updSwapSlot, NoDupSlots, Z23, Option.isSome]
theorem Z25  (l : List SwapSlot) : (clearAllSlots  l).length ≤ l.length := by
  induction l <;> first | grind [clearAllSlots] | grind (splits := 20) [clearAllSlots, Option.isSome]
theorem Z26  (l : List SwapSlot) : (clearAllSlots  l).length = l.length := by
  induction l <;> first | grind [clearAllSlots] | grind (splits := 20) [clearAllSlots, Option.isSome]
theorem Z27  (l : List SwapSlot) : countChargedSlots (clearAllSlots  l) ≤ countChargedSlots l := by
  induction l <;> first | grind [clearAllSlots, countChargedSlots] | grind (splits := 20) [clearAllSlots, countChargedSlots, Option.isSome]
theorem Z28  (l : List SwapSlot) (x : SwapSlot) (h : x ∈ clearAllSlots  l) : ∃ y ∈ l, y.slotId = x.slotId := by
  induction l <;> first | grind [clearAllSlots] | grind (splits := 20) [clearAllSlots, Option.isSome]
theorem Z29  (l : List SwapSlot) (h : NoDupSlots l) : NoDupSlots (clearAllSlots  l) := by
  induction l <;> first | grind [clearAllSlots, NoDupSlots, Z28] | grind (splits := 20) [clearAllSlots, NoDupSlots, Z28, Option.isSome]
theorem Z30  (l : List CgCharge) : (zeroAllCharges  l).length ≤ l.length := by
  induction l <;> first | grind [zeroAllCharges] | grind (splits := 20) [zeroAllCharges, Option.isSome]
theorem Z31  (l : List CgCharge) : (zeroAllCharges  l).length = l.length := by
  induction l <;> first | grind [zeroAllCharges] | grind (splits := 20) [zeroAllCharges, Option.isSome]
theorem Z32  (l : List CgCharge) : sumCgPages (zeroAllCharges  l) ≤ sumCgPages l := by
  induction l <;> first | grind [zeroAllCharges, sumCgPages] | grind (splits := 20) [zeroAllCharges, sumCgPages, Option.isSome]
theorem Z33  (l : List CgCharge) (x : CgCharge) (h : x ∈ zeroAllCharges  l) : ∃ y ∈ l, y.cgId = x.cgId := by
  induction l <;> first | grind [zeroAllCharges] | grind (splits := 20) [zeroAllCharges, Option.isSome]
theorem Z34  (l : List CgCharge) (h : NoDupCgs l) : NoDupCgs (zeroAllCharges  l) := by
  induction l <;> first | grind [zeroAllCharges, NoDupCgs, Z33] | grind (splits := 20) [zeroAllCharges, NoDupCgs, Z33, Option.isSome]
theorem Z35 (l m : List SwapSlot) : NoDupSlots (l ++ m) ↔ NoDupSlots l ∧ NoDupSlots m ∧ ∀ x ∈ l, ∀ y ∈ m, x.slotId ≠ y.slotId := by
  induction l <;> first | grind [NoDupSlots] | grind (splits := 20) [NoDupSlots, Option.isSome]
theorem Z36 (l m : List CgCharge) : NoDupCgs (l ++ m) ↔ NoDupCgs l ∧ NoDupCgs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.cgId ≠ y.cgId := by
  induction l <;> first | grind [NoDupCgs] | grind (splits := 20) [NoDupCgs, Option.isSome]
theorem Z37 (sid : Nat) (l : List SwapSlot) (x : SwapSlot) (h : findSwapSlot sid l = some x) : x ∈ l ∧ (x.slotId == sid) := by
  induction l <;> first | grind [findSwapSlot] | grind (splits := 20) [findSwapSlot, Option.isSome]
theorem Z38 (sid : Nat) (l : List SwapSlot) (h : findSwapSlot sid l = none) : ∀ x ∈ l, ¬(x.slotId == sid) := by
  induction l <;> first | grind [findSwapSlot] | grind (splits := 20) [findSwapSlot, Option.isSome]
theorem Z39 (cid : Nat) (l : List CgCharge) (x : CgCharge) (h : findCg cid l = some x) : x ∈ l ∧ (x.cgId == cid) := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem Z40 (cid : Nat) (l : List CgCharge) (h : findCg cid l = none) : ∀ x ∈ l, ¬(x.cgId == cid) := by
  induction l <;> first | grind [findCg] | grind (splits := 20) [findCg, Option.isSome]
theorem Z41  (l m : List SwapSlot) : countChargedSlots  (l ++ m) = countChargedSlots  l + countChargedSlots  m := by
  induction l <;> first | grind [countChargedSlots] | grind (splits := 20) [countChargedSlots, Option.isSome]
theorem Z42 (cid : Nat) (l m : List SwapSlot) : countSlotsForCg cid (l ++ m) = countSlotsForCg cid l + countSlotsForCg cid m := by
  induction l <;> first | grind [countSlotsForCg] | grind (splits := 20) [countSlotsForCg, Option.isSome]
theorem Z43  (l m : List CgCharge) : sumCgPages  (l ++ m) = sumCgPages  l + sumCgPages  m := by
  induction l <;> first | grind [sumCgPages] | grind (splits := 20) [sumCgPages, Option.isSome]
theorem Z44 (cid : Nat) (k : Nat) (l : List SwapSlot) (e : SwapSlot) (h : findSwapSlot k l = some e) : ((if e.ownerCg == cid then 1 else 0)) ≤ countSlotsForCg cid l := by
  induction l <;> first | grind [findSwapSlot, countSlotsForCg] | grind (splits := 20) [findSwapSlot, countSlotsForCg, Option.isSome]
theorem Z45 (l : List SwapSlot) : (NoDupSlots l) ↔ (l.map (·.slotId)).Nodup := by
  induction l with
  | nil => simp [NoDupSlots]
  | cons a0 t ih => simp only [NoDupSlots, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z46 (l : List CgCharge) : (NoDupCgs l) ↔ (l.map (·.cgId)).Nodup := by
  induction l with
  | nil => simp [NoDupCgs]
  | cons a0 t ih => simp only [NoDupCgs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z47 (a : SwapSlot) (l : List SwapSlot) (h : NoDupSlots l) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : NoDupSlots (l ++ [a]) := by
  rw [Z45] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z48 (sid : Nat) (newCg : Nat) (l : List SwapSlot) : ((updSwapSlot sid newCg l).map (·.slotId)).Sublist (l.map (·.slotId)) := by
  induction l with
  | nil => simp [updSwapSlot]
  | cons a0 t ih =>
    simp only [updSwapSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z49 (sid : Nat) (newCg : Nat) (l : List SwapSlot) (h : NoDupSlots l) : NoDupSlots (updSwapSlot sid newCg l) := by
  rw [Z45] at h ⊢; exact h.sublist (Z48 sid newCg l)
theorem Z50  (l : List SwapSlot) : ((clearAllSlots l).map (·.slotId)).Sublist (l.map (·.slotId)) := by
  induction l with
  | nil => simp [clearAllSlots]
  | cons a0 t ih =>
    simp only [clearAllSlots, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z51  (l : List SwapSlot) (h : NoDupSlots l) : NoDupSlots (clearAllSlots l) := by
  rw [Z45] at h ⊢; exact h.sublist (Z50  l)
theorem Z52 (a : CgCharge) (l : List CgCharge) (h : NoDupCgs l) (h2 : ∀ x ∈ l, x.cgId ≠ a.cgId) : NoDupCgs (l ++ [a]) := by
  rw [Z46] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z53 (cid : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (hf_fn : ∀ x, (fn x).cgId = x.cgId) : ((updCg cid fn l).map (·.cgId)).Sublist (l.map (·.cgId)) := by
  induction l with
  | nil => simp [updCg]
  | cons a0 t ih =>
    simp only [updCg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z54 (cid : Nat) (fn : CgCharge → CgCharge) (l : List CgCharge) (hf_fn : ∀ x, (fn x).cgId = x.cgId) (h : NoDupCgs l) : NoDupCgs (updCg cid fn l) := by
  rw [Z46] at h ⊢; exact h.sublist (Z53 cid fn l hf_fn)
theorem Z55  (l : List CgCharge) : ((zeroAllCharges l).map (·.cgId)).Sublist (l.map (·.cgId)) := by
  induction l with
  | nil => simp [zeroAllCharges]
  | cons a0 t ih =>
    simp only [zeroAllCharges, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z56  (l : List CgCharge) (h : NoDupCgs l) : NoDupCgs (zeroAllCharges l) := by
  rw [Z46] at h ⊢; exact h.sublist (Z55  l)
theorem Z57  (k0 : Nat) (l0 : List SwapSlot) (e0 : SwapSlot) (h : findSwapSlot k0 l0 = some e0) : (if e0.ownerCg != 0 then 1 else 0) ≤ countChargedSlots l0 := by
  induction l0 with
  | nil => simp [findSwapSlot] at h
  | cons a0 t0 ih =>
    simp only [findSwapSlot] at h; split at h
    · cases h; simp only [countChargedSlots]; omega
    · have := ih h; simp only [countChargedSlots]; omega
theorem Z58 (cid : Nat) (k0 : Nat) (l0 : List SwapSlot) (e0 : SwapSlot) (h : findSwapSlot k0 l0 = some e0) : (if e0.ownerCg == cid then 1 else 0) ≤ countSlotsForCg cid l0 := by
  induction l0 with
  | nil => simp [findSwapSlot] at h
  | cons a0 t0 ih =>
    simp only [findSwapSlot] at h; split at h
    · cases h; simp only [countSlotsForCg]; omega
    · have := ih h; simp only [countSlotsForCg]; omega
theorem Z59  (k0 : Nat) (l0 : List CgCharge) (e0 : CgCharge) (h : findCg k0 l0 = some e0) : e0.pages ≤ sumCgPages l0 := by
  induction l0 with
  | nil => simp [findCg] at h
  | cons a0 t0 ih =>
    simp only [findCg] at h; split at h
    · cases h; simp only [sumCgPages]; omega
    · have := ih h; simp only [sumCgPages]; omega
theorem Z60 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z61 (l : List SwapSlot) (hn : NoDupSlots l) (x y : SwapSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.slotId = y.slotId) : x = y := by
  rw [Z45] at hn; exact Z60 _ l hn x y hx hy e
theorem Z62 (l : List CgCharge) (hn : NoDupCgs l) (x y : CgCharge) (hx : x ∈ l) (hy : y ∈ l) (e : x.cgId = y.cgId) : x = y := by
  rw [Z46] at hn; exact Z60 _ l hn x y hx hy e
theorem Z63 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (x : SwapSlot) (h : x ∈ updSwapSlot sid0 newCg0 l) : x ∈ l ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = (fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y := by
  induction l with
  | nil => simp [updSwapSlot] at h
  | cons a0 t ih => simp only [updSwapSlot] at h; grind
theorem Z64 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (h : ∀ y ∈ l, y.slotId ≠ sid0) : updSwapSlot sid0 newCg0 l = l := by
  induction l with
  | nil => simp [updSwapSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updSwapSlot, *]
theorem Z65 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (hf : ∀ y, ((fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y).slotId = y.slotId) (hn : (l.map (·.slotId)).Nodup) (x : SwapSlot) (h : x ∈ updSwapSlot sid0 newCg0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = (fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y := by
  induction l with
  | nil => simp [updSwapSlot] at h
  | cons a0 t ih => have hz := Z64 sid0 newCg0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updSwapSlot] at h; grind
theorem Z66  (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (e : SwapSlot) (hn : (l.map (·.slotId)).Nodup) (hm : e ∈ l) (hk : e.slotId = sid0) : countChargedSlots  (updSwapSlot sid0 newCg0 l) + countChargedSlots  [e] = countChargedSlots  l + countChargedSlots  [(fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z64 sid0 newCg0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSwapSlot, countChargedSlots, w, hk]; try omega
    · have := i g; have c : ¬ (a0.slotId = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSwapSlot, countChargedSlots, c] at *; omega
theorem Z67  (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (e : SwapSlot) (hn : NoDupSlots l) (hm : e ∈ l) (hk : e.slotId = sid0) : countChargedSlots  (updSwapSlot sid0 newCg0 l) + countChargedSlots  [e] = countChargedSlots  l + countChargedSlots  [(fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) e] := by
  rw [Z45] at hn; exact Z66 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z67 => countChargedSlots  (updSwapSlot sid0 newCg0 l), e ∈ l
theorem Z68 (cid0 : Nat) (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (e : SwapSlot) (hn : (l.map (·.slotId)).Nodup) (hm : e ∈ l) (hk : e.slotId = sid0) : countSlotsForCg cid0 (updSwapSlot sid0 newCg0 l) + countSlotsForCg cid0 [e] = countSlotsForCg cid0 l + countSlotsForCg cid0 [(fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z64 sid0 newCg0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSwapSlot, countSlotsForCg, w, hk]; try omega
    · have := i g; have c : ¬ (a0.slotId = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSwapSlot, countSlotsForCg, c] at *; omega
theorem Z69 (cid0 : Nat) (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (e : SwapSlot) (hn : NoDupSlots l) (hm : e ∈ l) (hk : e.slotId = sid0) : countSlotsForCg cid0 (updSwapSlot sid0 newCg0 l) + countSlotsForCg cid0 [e] = countSlotsForCg cid0 l + countSlotsForCg cid0 [(fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) e] := by
  rw [Z45] at hn; exact Z68 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z69 => countSlotsForCg cid0 (updSwapSlot sid0 newCg0 l), e ∈ l
theorem Z70 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (hf : ∀ y, ((fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y).slotId = y.slotId) : findSwapSlot sid0 (updSwapSlot sid0 newCg0 l) = (findSwapSlot sid0 l).map (fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) := by
  induction l with
  | nil => simp [updSwapSlot, findSwapSlot]
  | cons a0 t ih => by_cases c : a0.slotId = sid0 <;> simp [updSwapSlot, findSwapSlot, c, hf, ih]
theorem Z71 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (j : Nat) (hf : ∀ y, ((fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y).slotId = y.slotId) (hj : j ≠ sid0) : findSwapSlot j (updSwapSlot sid0 newCg0 l) = findSwapSlot j l := by
  induction l with
  | nil => simp [updSwapSlot, findSwapSlot]
  | cons a0 t ih => by_cases c : a0.slotId = sid0 <;> by_cases c2 : a0.slotId = j <;> first | (simp [updSwapSlot, findSwapSlot, c, c2, hf, ih]; done) | (simp [updSwapSlot, findSwapSlot, c, c2, hf, ih] <;> simp_all; done) | grind [updSwapSlot, findSwapSlot]
theorem Z72 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (y : SwapSlot) (hn : NoDupSlots l) (h : y ∈ l) : (y ∈ updSwapSlot sid0 newCg0 l ∧ y.slotId ≠ sid0) ∨ ((fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y ∈ updSwapSlot sid0 newCg0 l ∧ y.slotId = sid0) := by
  rw [Z45] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z64 sid0 newCg0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.slotId = sid0
      · exact Or.inr ⟨by simp [updSwapSlot, c], c⟩
      · exact Or.inl ⟨by simp [updSwapSlot, c], c⟩
    · by_cases c : a0.slotId = sid0
      · have e : y.slotId ≠ sid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updSwapSlot, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updSwapSlot, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updSwapSlot, c, q.1], q.2⟩
grind_pattern Z72 => updSwapSlot sid0 newCg0 l, y ∈ l
theorem Z73 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (e x : SwapSlot) (hf : ∀ y, ((fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y).slotId = y.slotId) (hn : NoDupSlots l) (hm : e ∈ l) (hk : e.slotId = sid0) (h : x ∈ updSwapSlot sid0 newCg0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ x = (fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) e := by
  have q := hn; rw [Z45] at q
  rcases Z65 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z61 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z73 => x ∈ updSwapSlot sid0 newCg0 l, e ∈ l
theorem Z74 (sid0 : Nat) (newCg0 : Nat) (l : List SwapSlot) (hf : ∀ y, ((fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y).slotId = y.slotId) (hn : NoDupSlots l) (x : SwapSlot) (h : x ∈ updSwapSlot sid0 newCg0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = (fun w1 : SwapSlot => { w1 with ownerCg := newCg0 }) y := by
  rw [Z45] at hn; exact Z65 (hf := hf) (hn := hn) (h := h) ..
theorem Z75 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (x : CgCharge) (h : x ∈ updCg cid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.cgId = cid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updCg] at h
  | cons a0 t ih => simp only [updCg] at h; grind
theorem Z76 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (h : ∀ y ∈ l, y.cgId ≠ cid0) : updCg cid0 fn0 l = l := by
  induction l with
  | nil => simp [updCg]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updCg, *]
theorem Z77 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (hf : ∀ y, (fn0 y).cgId = y.cgId) (hn : (l.map (·.cgId)).Nodup) (x : CgCharge) (h : x ∈ updCg cid0 fn0 l) : (x ∈ l ∧ x.cgId ≠ cid0) ∨ ∃ y ∈ l, y.cgId = cid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updCg] at h
  | cons a0 t ih => have hz := Z76 cid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updCg] at h; grind
theorem Z78  (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (e : CgCharge) (hn : (l.map (·.cgId)).Nodup) (hm : e ∈ l) (hk : e.cgId = cid0) : sumCgPages  (updCg cid0 fn0 l) + sumCgPages  [e] = sumCgPages  l + sumCgPages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z76 cid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updCg, sumCgPages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cgId = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updCg, sumCgPages, c] at *; omega
theorem Z79  (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (e : CgCharge) (hn : NoDupCgs l) (hm : e ∈ l) (hk : e.cgId = cid0) : sumCgPages  (updCg cid0 fn0 l) + sumCgPages  [e] = sumCgPages  l + sumCgPages  [fn0 e] := by
  rw [Z46] at hn; exact Z78 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z79 => sumCgPages  (updCg cid0 fn0 l), e ∈ l
theorem Z80 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (hf : ∀ y, (fn0 y).cgId = y.cgId) : findCg cid0 (updCg cid0 fn0 l) = (findCg cid0 l).map fn0 := by
  induction l with
  | nil => simp [updCg, findCg]
  | cons a0 t ih => by_cases c : a0.cgId = cid0 <;> simp [updCg, findCg, c, hf, ih]
theorem Z81 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (j : Nat) (hf : ∀ y, (fn0 y).cgId = y.cgId) (hj : j ≠ cid0) : findCg j (updCg cid0 fn0 l) = findCg j l := by
  induction l with
  | nil => simp [updCg, findCg]
  | cons a0 t ih => by_cases c : a0.cgId = cid0 <;> by_cases c2 : a0.cgId = j <;> first | (simp [updCg, findCg, c, c2, hf, ih]; done) | (simp [updCg, findCg, c, c2, hf, ih] <;> simp_all; done) | grind [updCg, findCg]
theorem Z82 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (y : CgCharge) (hn : NoDupCgs l) (h : y ∈ l) : (y ∈ updCg cid0 fn0 l ∧ y.cgId ≠ cid0) ∨ (fn0 y ∈ updCg cid0 fn0 l ∧ y.cgId = cid0) := by
  rw [Z46] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z76 cid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cgId = cid0
      · exact Or.inr ⟨by simp [updCg, c], c⟩
      · exact Or.inl ⟨by simp [updCg, c], c⟩
    · by_cases c : a0.cgId = cid0
      · have e : y.cgId ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updCg, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updCg, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updCg, c, q.1], q.2⟩
grind_pattern Z82 => updCg cid0 fn0 l, y ∈ l
theorem Z83 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (e x : CgCharge) (hf : ∀ y, (fn0 y).cgId = y.cgId) (hn : NoDupCgs l) (hm : e ∈ l) (hk : e.cgId = cid0) (h : x ∈ updCg cid0 fn0 l) : (x ∈ l ∧ x.cgId ≠ cid0) ∨ x = fn0 e := by
  have q := hn; rw [Z46] at q
  rcases Z77 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z62 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z83 => x ∈ updCg cid0 fn0 l, e ∈ l
theorem Z84 (cid0 : Nat) (fn0 : CgCharge → CgCharge) (l : List CgCharge) (hf : ∀ y, (fn0 y).cgId = y.cgId) (hn : NoDupCgs l) (x : CgCharge) (h : x ∈ updCg cid0 fn0 l) : (x ∈ l ∧ x.cgId ≠ cid0) ∨ ∃ y ∈ l, y.cgId = cid0 ∧ x = fn0 y := by
  rw [Z46] at hn; exact Z77 (hf := hf) (hn := hn) (h := h) ..
theorem Z85 (sid0 : Nat) (l : List SwapSlot) (e : SwapSlot) (h : findSwapSlot sid0 l = some e) : e ∈ l ∧ (e.slotId == sid0) := by
  induction l generalizing e with
  | nil => simp [findSwapSlot] at h
  | cons a0 t ih => first | grind [findSwapSlot] | (simp only [findSwapSlot] at h; (repeat' split at h) <;> grind)
grind_pattern Z85 => findSwapSlot sid0 l, some e
theorem Z86 (sid0 : Nat) (l : List SwapSlot) (e : SwapSlot) (h : findSwapSlot sid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSwapSlot] at h
  | cons a0 t ih => first | grind [findSwapSlot] | (simp only [findSwapSlot] at h; (repeat' split at h) <;> grind)
theorem Z87 (cid0 : Nat) (l : List CgCharge) (e : CgCharge) (h : findCg cid0 l = some e) : e ∈ l ∧ (e.cgId == cid0) := by
  induction l generalizing e with
  | nil => simp [findCg] at h
  | cons a0 t ih => first | grind [findCg] | (simp only [findCg] at h; (repeat' split at h) <;> grind)
grind_pattern Z87 => findCg cid0 l, some e
theorem Z88 (cid0 : Nat) (l : List CgCharge) (e : CgCharge) (h : findCg cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findCg] at h
  | cons a0 t ih => first | grind [findCg] | (simp only [findCg] at h; (repeat' split at h) <;> grind)
theorem Z89  (l : List SwapSlot) (e : SwapSlot) (h : e ∈ l) : countChargedSlots  [e] ≤ countChargedSlots  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countChargedSlots]; omega
                    · have := ih g; simp only [countChargedSlots] at *; omega
grind_pattern Z89 => countChargedSlots  l, e ∈ l
theorem Z90 (cid0 : Nat) (l : List SwapSlot) (e : SwapSlot) (h : e ∈ l) : countSlotsForCg cid0 [e] ≤ countSlotsForCg cid0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSlotsForCg]; omega
                    · have := ih g; simp only [countSlotsForCg] at *; omega
grind_pattern Z90 => countSlotsForCg cid0 l, e ∈ l
theorem Z91  (l : List CgCharge) (e : CgCharge) (h : e ∈ l) : sumCgPages  [e] ≤ sumCgPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumCgPages]; omega
                    · have := ih g; simp only [sumCgPages] at *; omega
grind_pattern Z91 => sumCgPages  l, e ∈ l
theorem Z92  (l : List SwapSlot) : clearAllSlots l = l.map (fun y => { y with ownerCg := 0 }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [clearAllSlots, List.map_cons, ih]
theorem Z93  (l : List SwapSlot) (x : SwapSlot) (h : x ∈ clearAllSlots l) : ∃ y ∈ l, x = { y with ownerCg := 0 } := by
  rw [Z92] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern Z93 => x ∈ clearAllSlots l
theorem Z94  (l : List CgCharge) : zeroAllCharges l = l.map (fun y => { y with pages := 0 }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [zeroAllCharges, List.map_cons, ih]
theorem Z95  (l : List CgCharge) (x : CgCharge) (h : x ∈ zeroAllCharges l) : ∃ y ∈ l, x = { y with pages := 0 } := by
  rw [Z94] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern Z95 => x ∈ zeroAllCharges l
theorem Z96   (l : List SwapSlot) : countChargedSlots  (clearAllSlots l) ≤ countChargedSlots  l := by
  induction l with
  | nil => simp [clearAllSlots, countChargedSlots]
  | cons a0 t ih => simp only [clearAllSlots, countChargedSlots]; (repeat' split) <;> simp_all [countChargedSlots] <;> omega
grind_pattern Z96 => countChargedSlots  (clearAllSlots l)
theorem Z97   (l : List CgCharge) : sumCgPages  (zeroAllCharges l) ≤ sumCgPages  l := by
  induction l with
  | nil => simp [zeroAllCharges, sumCgPages]
  | cons a0 t ih => simp only [zeroAllCharges, sumCgPages]; (repeat' split) <;> simp_all [sumCgPages] <;> omega
grind_pattern Z97 => sumCgPages  (zeroAllCharges l)
theorem Z98 (l : List SwapSlot) : NoDupSlots l ↔ l.Pairwise (fun uu vv => uu.slotId ≠ vv.slotId) := by
  induction l with
  | nil => simp [NoDupSlots]
  | cons a t ih => first | (simp only [NoDupSlots, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupSlots]
    | cons c u =>
      simp only [NoDupSlots] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z99 (l m : List SwapSlot) (h : m.Sublist l) (h2 : NoDupSlots l) : NoDupSlots m := by
  rw [Z98] at *; exact h2.sublist h
theorem Z100 (l : List SwapSlot) (h : NoDupSlots l) : NoDupSlots l.tail := Z99 _ _ (List.tail_sublist _) h
theorem Z101 (l : List SwapSlot) (h : NoDupSlots l) : NoDupSlots l.dropLast := Z99 _ _ (List.dropLast_sublist _) h
theorem Z102 (l : List CgCharge) : NoDupCgs l ↔ l.Pairwise (fun uu vv => uu.cgId ≠ vv.cgId) := by
  induction l with
  | nil => simp [NoDupCgs]
  | cons a t ih => first | (simp only [NoDupCgs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupCgs]
    | cons c u =>
      simp only [NoDupCgs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z103 (l m : List CgCharge) (h : m.Sublist l) (h2 : NoDupCgs l) : NoDupCgs m := by
  rw [Z102] at *; exact h2.sublist h
theorem Z104 (l : List CgCharge) (h : NoDupCgs l) : NoDupCgs l.tail := Z103 _ _ (List.tail_sublist _) h
theorem Z105 (l : List CgCharge) (h : NoDupCgs l) : NoDupCgs l.dropLast := Z103 _ _ (List.dropLast_sublist _) h
theorem fs (k : Nat) (l : List CgCharge) (c : CgCharge) (h : findCg k l = some c) : c ∈ l ∧ c.cgId = k := by
  induction l with
  | nil => simp [findCg] at h
  | cons a t ih => simp only [findCg] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem fn (k : Nat) (l : List CgCharge) (h : ¬ (findCg k l).isSome = true) : ∀ x ∈ l, x.cgId ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findCg] at h; split at h
                   · simp at h
                   · rename_i d; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; simpa using d
                     · exact ih h x g
theorem uq (l : List CgCharge) (n : NoDupCgs l) (x y : CgCharge) (hx : x ∈ l) (hy : y ∈ l) (e : x.cgId = y.cgId) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
                   · rw [p, q]
                   · subst p; exact absurd e (n.1 y q)
                   · subst q; exact absurd e.symm (n.1 x p)
                   · exact ih n.2 p q
theorem um (k : Nat) (f : CgCharge → CgCharge) (l : List CgCharge) (n : NoDupCgs l) (x : CgCharge) (h : x ∈ updCg k f l) : (∃ y ∈ l, y.cgId = k ∧ x = f y) ∨ (x ∈ l ∧ x.cgId ≠ k) := by
  induction l with
  | nil => simp [updCg] at h
  | cons a t ih => simp only [updCg] at h; split at h
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inl ⟨a, by simp, d, g⟩
                     · exact Or.inr ⟨by simp [g], fun e => n.1 x g (by rw [d, e])⟩
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inr ⟨by simp [g], by rw [g]; exact d⟩
                     · rcases ih n.2 g with ⟨y, y1, y2⟩ | q
                       · exact Or.inl ⟨y, by simp [y1], y2⟩
                       · exact Or.inr ⟨by simp [q.1], q.2⟩
theorem un (k : Nat) (f : CgCharge → CgCharge) (hf : ∀ x, (f x).cgId = x.cgId) (l : List CgCharge) (n : NoDupCgs l) : NoDupCgs (updCg k f l) := by
  induction l with
  | nil => exact n
  | cons a t ih => simp only [updCg]; split
                   · refine ⟨fun x hx => ?_, n.2⟩; rw [hf]; exact n.1 x hx
                   · refine ⟨fun x hx => ?_, ih n.2⟩; rcases um k f t n.2 x hx with ⟨y, y1, _, y3⟩ | q
                     · rw [y3, hf]; exact n.1 y y1
                     · exact n.1 x q.1
theorem uf (k : Nat) (f : CgCharge → CgCharge) (hf : ∀ x, (f x).cgId = x.cgId) (l : List CgCharge) (j : Nat) : findCg j (updCg k f l) = if j = k then (findCg j l).map f else findCg j l := by
  induction l with
  | nil => simp [updCg, findCg]
  | cons a t ih => simp only [updCg]; split
                   · rename_i d; simp at d; simp only [findCg, hf, d]; by_cases g : j = k
                     · subst g; simp
                     · simp [g, Ne.symm g]
                   · rename_i d; simp only [findCg, ih]; split
                     · rename_i d2; simp at d d2; rw [if_neg (by rw [← d2]; exact d)]
                     · rfl
theorem cu (k n : Nat) (sid : Nat) (l : List SwapSlot) (c : SwapSlot) (h : findSwapSlot sid l = some c) : countSlotsForCg k (updSwapSlot sid n l) + (if c.ownerCg = k then 1 else 0) = countSlotsForCg k l + (if n = k then 1 else 0) := by
  induction l with
  | nil => simp [findSwapSlot] at h
  | cons a t ih => simp only [findSwapSlot] at h; simp only [updSwapSlot]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [countSlotsForCg, beq_iff_eq]; omega
                   · rename_i d; rw [if_neg d]; simp only [countSlotsForCg]; have := ih h; omega
theorem sm (sid : Nat) (l : List SwapSlot) (c : SwapSlot) (h : findSwapSlot sid l = some c) : c ∈ l := by
  induction l with
  | nil => simp [findSwapSlot] at h
  | cons a t ih => simp only [findSwapSlot] at h; split at h
                   · cases h; simp
                   · simp [ih h]
theorem c0 (k : Nat) (l : List SwapSlot) (h : ∀ x ∈ l, x.ownerCg ≠ k) : countSlotsForCg k l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countSlotsForCg, ih (fun x hx => h x (by simp [hx]))]; simp [h a (by simp)]
theorem su (k : Nat) (f : CgCharge → CgCharge) (l : List CgCharge) (c : CgCharge) (h : findCg k l = some c) : sumCgPages (updCg k f l) + c.pages = sumCgPages l + (f c).pages := by
  induction l with
  | nil => simp [findCg] at h
  | cons a t ih => simp only [findCg] at h; simp only [updCg]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [sumCgPages]; omega
                   · rename_i d; rw [if_neg d]; simp only [sumCgPages]; have := ih h; omega
theorem aa (s : SwapCgState) (h : ValidSwapCg s) (sid n : Nat) (c : SwapSlot) (e : findSwapSlot sid s.slots = some c) : ∀ x ∈ adjustCharges c.ownerCg n s.charges, 0 < x.cgId ∧ x.pages = countSlotsForCg x.cgId (updSwapSlot sid n s.slots) := by
  intro x hx; have H := h.2.2.1; unfold adjustCharges at hx
  have base : ∀ x ∈ (if (c.ownerCg == 0) = true then s.charges else updCg c.ownerCg (fun c => { c with pages := c.pages - 1 }) s.charges), 0 < x.cgId ∧ x.pages = countSlotsForCg x.cgId s.slots - (if c.ownerCg = x.cgId then 1 else 0) := by
    intro x hx; split at hx
    · rename_i d; simp at d; have := H x hx; rw [if_neg (by omega)]; exact this
    · rcases um _ _ _ h.2.1 x hx with ⟨y, y1, y2, y3⟩ | g
      · have := H y y1; subst y3; simp only; rw [if_pos y2.symm]; exact ⟨this.1, by rw [this.2]⟩
      · have := H x g.1; rw [if_neg (Ne.symm g.2)]; exact this
  split at hx
  · rename_i d; simp at d; have := H x hx; have q := cu x.cgId n sid _ _ e; rw [d] at q; exact ⟨this.1, by omega⟩
  · rename_i d; simp at d; dsimp only at hx; by_cases d2 : n = 0
    · rw [if_pos (show (n == 0) = true by simpa using d2)] at hx; have := base x hx; have q := cu x.cgId n sid _ _ e; refine ⟨this.1, ?_⟩; rw [if_neg (show ¬ n = x.cgId by omega)] at q; omega
    · rw [if_neg (show ¬ (n == 0) = true by simpa using d2)] at hx
      have nn : NoDupCgs (if (c.ownerCg == 0) = true then s.charges else updCg c.ownerCg (fun c => { c with pages := c.pages - 1 }) s.charges) := by
        split
        · exact h.2.1
        · exact un _ _ (by intro x; rfl) _ h.2.1
      rcases um _ _ _ nn x hx with ⟨y, y1, y2, y3⟩ | g
      · have := base y y1; subst y3; simp only; have q := cu y.cgId n sid _ _ e; rw [if_pos y2.symm, if_neg (by rw [y2]; exact d)] at q; rw [if_neg (by rw [y2]; exact d)] at this; exact ⟨this.1, by omega⟩
      · have := base x g.1; have q := cu x.cgId n sid _ _ e; rw [if_neg (Ne.symm g.2)] at q; exact ⟨this.1, by omega⟩
theorem bb (s : SwapCgState) (h : ValidSwapCg s) (sid n : Nat) (c : SwapSlot) (e : findSwapSlot sid s.slots = some c) (t : ¬ (!validTargetCg n s.charges) = true) : nextCharged s.chargedSlots c.ownerCg n = sumCgPages (adjustCharges c.ownerCg n s.charges) := by
  have T : s.chargedSlots = sumCgPages s.charges := by rw [h.2.2.2.2.2.2, h.2.2.2.2.2.1]
  simp only [validTargetCg, Bool.not_eq_true', Bool.or_eq_false_iff, not_and, beq_eq_false_iff_ne, ne_eq] at t
  have t' : n ≠ 0 → (findCg n s.charges).isSome = true := fun q => by have := t q; cases z : findCg n s.charges <;> simp_all
  have o' : c.ownerCg ≠ 0 → ∃ y, findCg c.ownerCg s.charges = some y ∧ 1 ≤ y.pages := by
    intro q; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h.2.2.2.1 c (sm _ _ _ e) q); have g := fs _ _ _ hy
    refine ⟨y, hy, ?_⟩; rw [(h.2.2.1 y g.1).2, g.2]; have := cu c.ownerCg (c.ownerCg + 1) sid _ _ e; rw [if_pos rfl, if_neg (by omega)] at this; omega
  unfold nextCharged adjustCharges; by_cases d : c.ownerCg = n
  · rw [if_pos (show (c.ownerCg == n) = true by simpa using d), ← T]; by_cases z : n = 0 <;> simp [d, z]
  · rw [if_neg (show ¬ (c.ownerCg == n) = true by simpa using d)]; by_cases z : c.ownerCg = 0
    · have z2 : n ≠ 0 := fun q => d (by rw [z, q]); obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (t' z2)
      have := su n (fun c => { c with pages := c.pages + 1 }) _ _ hy; simp [z, z2]; simp only at this; omega
    · obtain ⟨y, y1, y2⟩ := o' z; have u := su c.ownerCg (fun c => { c with pages := c.pages - 1 }) _ _ y1; simp only at u; by_cases z2 : n = 0
      · simp [z, z2]; omega
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (t' z2)
        have r := uf c.ownerCg (fun c => { c with pages := c.pages - 1 }) (by intro x; rfl) s.charges n; rw [if_neg (Ne.symm d), hv] at r
        have := su n (fun c => { c with pages := c.pages + 1 }) _ _ r; simp only at this; simp [z, z2]; omega
theorem za (l : List CgCharge) (x : CgCharge) (h : x ∈ zeroAllCharges l) : ∃ y ∈ l, x = { y with pages := 0 } := by
  induction l with
  | nil => simp [zeroAllCharges] at h
  | cons a t ih => simp only [zeroAllCharges] at h; rcases List.mem_cons.1 h with g | g
                   · exact ⟨a, by simp, g⟩
                   · obtain ⟨y, y1, y2⟩ := ih g; exact ⟨y, by simp [y1], y2⟩
theorem ca (k : Nat) (hk : 0 < k) (l : List SwapSlot) : countSlotsForCg k (clearAllSlots l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [clearAllSlots, countSlotsForCg, ih]; rw [if_neg (by simp; omega)]
theorem cb (l : List SwapSlot) : countChargedSlots (clearAllSlots l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [clearAllSlots, countChargedSlots, ih]; simp
theorem cz (l : List CgCharge) : sumCgPages (zeroAllCharges l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [zeroAllCharges, sumCgPages, ih]

set_option maxHeartbeats 0 in
theorem Z106 (s : SwapCgState) (op : SwapCgOp) (h : ValidSwapCg s) : ValidSwapCg (stepSwapCg s op) := by
  have hv0 := h
  simp only [ValidSwapCg] at h
  cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSwapCg]); (repeat' apply And.intro)))
  · grind [findCg, NoDupSlots, Z5, Z6, Z7, Z19, Z35, Z39, Z40, Z47, Z88, Z100, Z101]
  · grind [findCg, Z5, Z6, Z7, Z39, Z40, Z88]
  · grind [findCg, NoDupCgs, Z5, Z6, Z7, Z8, Z20, Z36, Z39, Z40, Z52, Z88, Z104, Z105]
  · rename_i k h1; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at h1; intro x hx; rcases List.mem_cons.1 hx with g | g
    · rw [g]; refine ⟨by simp only; omega, (c0 _ _ (fun y hy z => h1.2 ?_)).symm⟩; have := h.2.2.2.1 y hy (by rw [z]; exact h1.1); rw [z] at this; exact this
    · exact h.2.2.1 x g
  · grind [findCg, Z5, Z6, Z7, Z39, Z40, Z88]
  · omega
  · grind [findCg, sumCgPages, Z5, Z6, Z7, Z14, Z18, Z39, Z40, Z43, Z59, Z88]
  · omega
  · grind [findSwapSlot, Z0, Z1, Z2, Z37, Z38, Z86]
  · grind [findSwapSlot, NoDupSlots, Z0, Z1, Z2, Z3, Z19, Z35, Z37, Z38, Z47, Z86, Z100, Z101]
  · grind [findSwapSlot, NoDupCgs, Z0, Z1, Z2, Z20, Z36, Z37, Z38, Z52, Z86, Z104, Z105]
  · grind [findSwapSlot, countSlotsForCg, Z0, Z1, Z2, Z37, Z38, Z42, Z44, Z58, Z86]
  · grind [findSwapSlot, findCg, Z0, Z1, Z2, Z5, Z6, Z7, Z37, Z38, Z39, Z40, Z86, Z88]
  · grind [findSwapSlot, countChargedSlots, Z0, Z1, Z2, Z4, Z17, Z37, Z38, Z41, Z57, Z86]
  · omega
  · omega
  · grind [findSwapSlot, updSwapSlot, findCg, validTargetCg, NoDupSlots, Z0, Z1, Z2, Z3, Z5, Z6, Z7, Z19, Z21, Z22, Z23, Z24, Z35, Z37, Z38, Z39, Z40, Z47, Z49, Z63, Z70, Z71, Z74, Z86, Z88, Z100, Z101]
  · grind [findSwapSlot, findCg, updCg, validTargetCg, adjustCharges, NoDupCgs, Z0, Z1, Z2, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z15, Z16, Z20, Z36, Z37, Z38, Z39, Z40, Z52, Z54, Z75, Z80, Z81, Z84, Z86, Z88, Z104, Z105]
  · exact aa s h _ _ _ (by assumption)
  · grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, Z0, Z1, Z2, Z5, Z6, Z7, Z9, Z10, Z11, Z15, Z21, Z22, Z23, Z37, Z38, Z39, Z40, Z63, Z70, Z71, Z75, Z80, Z81, Z86, Z88]
  · grind [findSwapSlot, updSwapSlot, findCg, validTargetCg, nextCharged, countChargedSlots, Z0, Z1, Z2, Z4, Z5, Z6, Z7, Z17, Z21, Z22, Z23, Z37, Z38, Z39, Z40, Z41, Z57, Z63, Z70, Z71, Z86, Z88]
  · exact bb s h _ _ _ ‹findSwapSlot _ _ = _› (by assumption)
  · grind [findSwapSlot, findCg, validTargetCg, Z0, Z1, Z2, Z5, Z6, Z7, Z37, Z38, Z39, Z40, Z86, Z88]
  · grind [findSwapSlot, updSwapSlot, findCg, validTargetCg, NoDupSlots, Z0, Z1, Z2, Z3, Z5, Z6, Z7, Z19, Z21, Z22, Z23, Z24, Z35, Z37, Z38, Z39, Z40, Z47, Z49, Z63, Z70, Z71, Z74, Z86, Z88, Z100, Z101]
  · grind [findSwapSlot, findCg, updCg, validTargetCg, adjustCharges, NoDupCgs, Z0, Z1, Z2, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z15, Z16, Z20, Z36, Z37, Z38, Z39, Z40, Z52, Z54, Z75, Z80, Z81, Z84, Z86, Z88, Z104, Z105]
  · exact aa s h _ _ _ (by assumption)
  · grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, Z0, Z1, Z2, Z5, Z6, Z7, Z9, Z10, Z11, Z15, Z21, Z22, Z23, Z37, Z38, Z39, Z40, Z63, Z70, Z71, Z75, Z80, Z81, Z86, Z88]
  · grind [findSwapSlot, updSwapSlot, findCg, validTargetCg, nextCharged, countChargedSlots, Z0, Z1, Z2, Z4, Z5, Z6, Z7, Z17, Z21, Z22, Z23, Z37, Z38, Z39, Z40, Z41, Z57, Z63, Z70, Z71, Z86, Z88]
  · exact bb s h _ _ _ ‹findSwapSlot _ _ = _› (by assumption)
  · grind [findSwapSlot, findCg, validTargetCg, Z0, Z1, Z2, Z5, Z6, Z7, Z37, Z38, Z39, Z40, Z86, Z88]
  · grind [clearAllSlots, NoDupSlots, Z19, Z25, Z26, Z28, Z29, Z35, Z47, Z51, Z100, Z101]
  · grind [zeroAllCharges, NoDupCgs, Z20, Z30, Z31, Z33, Z34, Z36, Z52, Z56, Z104, Z105]
  · intro x hx; obtain ⟨y, y1, y2⟩ := za _ _ hx; have v := h.2.2.1 y y1; rw [y2]; exact ⟨v.1, (ca _ v.1 _).symm⟩
  · grind [findCg, clearAllSlots, zeroAllCharges, Z5, Z6, Z7, Z25, Z26, Z28, Z30, Z31, Z33, Z39, Z40, Z88]
  · exact (cb _).symm
  · exact (cz _).symm
  · grind []
theorem Z107 (ops : List SwapCgOp) : ∀ s, ValidSwapCg s → ValidSwapCg (runSwapCg s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z106 s a h)
theorem Z108  : ValidSwapCg (initSwapCg ) := by
  first | (simp [ValidSwapCg, initSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; done) | grind [ValidSwapCg, initSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105] | (simp [ValidSwapCg, initSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; omega)
theorem Z109  (ops : List SwapCgOp) : ValidSwapCg (runSwapCg (initSwapCg ) ops) := Z107 ops _ (Z108 )
grind_pattern Z109 => runSwapCg (initSwapCg ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z107)); apply And.intro) | intro _)
  · (with_reducible apply Z107; first | (simp [ValidSwapCg, initSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; done) | grind [ValidSwapCg, initSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105] | (simp [ValidSwapCg, initSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; omega))
  · (simp_all [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, initSwapCg, stepSwapCg, runSwapCg, NoDupSlots, NoDupCgs, ValidSwapCg, swapCgWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; done)
  · (simp_all [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, initSwapCg, stepSwapCg, runSwapCg, NoDupSlots, NoDupCgs, ValidSwapCg, swapCgWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; done)
  · (simp_all [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, initSwapCg, stepSwapCg, runSwapCg, NoDupSlots, NoDupCgs, ValidSwapCg, swapCgWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; done)
  · grind [ValidSwapCg, stepSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]
  · grind [ValidSwapCg, stepSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]
  · (simp_all [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, initSwapCg, stepSwapCg, runSwapCg, NoDupSlots, NoDupCgs, ValidSwapCg, swapCgWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]; done)
  · rfl
  · rfl
  · grind [ValidSwapCg, stepSwapCg, findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | rfl | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | rfl | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | rfl | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | rfl | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapCg]) <;> (repeat' split) <;> first | rfl | grind [findSwapSlot, updSwapSlot, findCg, updCg, validTargetCg, adjustCharges, nextCharged, countChargedSlots, countSlotsForCg, sumCgPages, clearAllSlots, zeroAllCharges, NoDupSlots, NoDupCgs, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z40, Z41, Z42, Z43, Z44, Z47, Z49, Z51, Z52, Z54, Z56, Z57, Z58, Z59, Z63, Z70, Z71, Z74, Z75, Z80, Z81, Z84, Z86, Z88, Z100, Z101, Z104, Z105]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
