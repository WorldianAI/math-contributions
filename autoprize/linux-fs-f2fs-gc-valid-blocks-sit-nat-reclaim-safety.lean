/-
  AutoPrize (autoprize.org), problem linux-fs-f2fs-gc-valid-blocks-sit-nat-reclaim-safety
  Accepted 2026-12-31, proof id 61100, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List SitEntry) (e : SitEntry) (h : findSit k l = some e) : e ∈ l ∧ e.segNo = k := by
  induction l <;> first | grind [findSit] | grind (splits := 20) [findSit, Option.isSome]
theorem Z1 (k : Nat) (l : List SitEntry) (h : findSit k l = none) : ∀ e ∈ l, e.segNo ≠ k := by
  induction l <;> first | grind [findSit] | grind (splits := 20) [findSit, Option.isSome]
theorem Z2 (k : Nat) (l : List SitEntry) (h : (findSit k l).isSome = false) : findSit k l = none := by
  induction l <;> first | grind [findSit, Option.isSome] | grind (splits := 20) [findSit, Option.isSome, Option.isSome]
theorem Z3 (l : List SitEntry) (e : SitEntry) (hn : NoDupSit l) (h : e ∈ l) : findSit e.segNo l = some e := by
  induction l <;> first | grind [findSit, NoDupSit] | grind (splits := 20) [findSit, NoDupSit, Option.isSome]
theorem Z4 (k : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (x : SitEntry) (h : x ∈ updSit k fn l) : x ∈ l ∨ ∃ e, findSit k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSit, updSit] | grind (splits := 20) [findSit, updSit, Option.isSome]
theorem Z5 (k : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (hf : ∀ e, (fn e).segNo = e.segNo) : findSit k (updSit k fn l) = (findSit k l).map fn := by
  induction l <;> first | grind [findSit, updSit] | grind (splits := 20) [findSit, updSit, Option.isSome]
theorem Z6 (k j : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (hf : ∀ e, (fn e).segNo = e.segNo) (h : j ≠ k) : findSit j (updSit k fn l) = findSit j l := by
  induction l <;> first | grind [findSit, updSit] | grind (splits := 20) [findSit, updSit, Option.isSome]
theorem Z7 (k : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (x : SitEntry) (hf : ∀ e, (fn e).segNo = e.segNo) (hn : NoDupSit l) (h : x ∈ updSit k fn l) : (x ∈ l ∧ x.segNo ≠ k) ∨ ∃ e, findSit k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSit, updSit, NoDupSit, Z4, Z0] | grind (splits := 20) [findSit, updSit, NoDupSit, Z4, Z0, Option.isSome]
theorem Z8 (k : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (e : SitEntry) (h : findSit k l = some e) : sumValidBlocks (updSit k fn l) + (e.validBlocks) = sumValidBlocks l + ((fn e).validBlocks) := by
  induction l <;> first | grind [findSit, updSit, sumValidBlocks] | grind (splits := 20) [findSit, updSit, sumValidBlocks, Option.isSome]
theorem Z9 (k : Nat) (l : List SitEntry) (e : SitEntry) (h : findSit k l = some e) : (e.validBlocks) ≤ sumValidBlocks l := by
  induction l <;> first | grind [findSit, sumValidBlocks] | grind (splits := 20) [findSit, sumValidBlocks, Option.isSome]
theorem Z10 (k : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat k l = some e) : e ∈ l ∧ e.nid = k := by
  induction l <;> first | grind [findNat] | grind (splits := 20) [findNat, Option.isSome]
theorem Z11 (k : Nat) (l : List NatEntry) (h : findNat k l = none) : ∀ e ∈ l, e.nid ≠ k := by
  induction l <;> first | grind [findNat] | grind (splits := 20) [findNat, Option.isSome]
theorem Z12 (k : Nat) (l : List NatEntry) (h : (findNat k l).isSome = false) : findNat k l = none := by
  induction l <;> first | grind [findNat, Option.isSome] | grind (splits := 20) [findNat, Option.isSome, Option.isSome]
theorem Z13 (k : Nat) (fn : NatEntry → NatEntry) (l : List NatEntry) (x : NatEntry) (h : x ∈ updNat k fn l) : x ∈ l ∨ ∃ e, findNat k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findNat, updNat] | grind (splits := 20) [findNat, updNat, Option.isSome]
theorem Z14 (k : Nat) (fn : NatEntry → NatEntry) (l : List NatEntry) (hf : ∀ e, (fn e).nid = e.nid) : findNat k (updNat k fn l) = (findNat k l).map fn := by
  induction l <;> first | grind [findNat, updNat] | grind (splits := 20) [findNat, updNat, Option.isSome]
theorem Z15 (k j : Nat) (fn : NatEntry → NatEntry) (l : List NatEntry) (hf : ∀ e, (fn e).nid = e.nid) (h : j ≠ k) : findNat j (updNat k fn l) = findNat j l := by
  induction l <;> first | grind [findNat, updNat] | grind (splits := 20) [findNat, updNat, Option.isSome]
theorem Z16 (k : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat k l = some e) : (remNatEntry k l).length + 1 = l.length := by
  induction l <;> first | grind [findNat, remNatEntry] | grind (splits := 20) [findNat, remNatEntry, Option.isSome]
theorem Z17 (k : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) : (updSit k fn l).length = l.length := by
  induction l <;> first | grind [updSit] | grind (splits := 20) [updSit, Option.isSome]
theorem Z18 (k : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (hf : ∀ e, (fn e).segNo = e.segNo) (h : NoDupSit l) : NoDupSit (updSit k fn l) := by
  induction l <;> first | grind [updSit, NoDupSit, Z0, Z4] | grind (splits := 20) [updSit, NoDupSit, Z0, Z4, Option.isSome]
theorem Z19 (k : Nat) (fn : NatEntry → NatEntry) (l : List NatEntry) : (updNat k fn l).length = l.length := by
  induction l <;> first | grind [updNat] | grind (splits := 20) [updNat, Option.isSome]
theorem Z20 (k : Nat) (l : List NatEntry) (x : NatEntry) (h : x ∈ remNatEntry k l) : x ∈ l := by
  induction l <;> first | grind [remNatEntry] | grind (splits := 20) [remNatEntry, Option.isSome]
theorem Z21 (l m : List SitEntry) : sumValidBlocks (l ++ m) = sumValidBlocks l + sumValidBlocks m := by
  induction l <;> first | grind [sumValidBlocks] | grind (splits := 20) [sumValidBlocks, Option.isSome]
theorem Z22 (l : List SitEntry) (a : SitEntry) (h : NoDupSit l) (h2 : ∀ x ∈ l, x.segNo ≠ a.segNo) : NoDupSit (l ++ [a]) := by
  induction l <;> first | grind [NoDupSit] | grind (splits := 20) [NoDupSit, Option.isSome]
theorem Z23 (l m : List SitEntry) : NoDupSit (l ++ m) ↔ NoDupSit l ∧ NoDupSit m ∧ ∀ x ∈ l, ∀ y ∈ m, x.segNo ≠ y.segNo := by
  induction l <;> first | grind [NoDupSit] | grind (splits := 20) [NoDupSit, Option.isSome]
theorem Z24 (segNo : Nat) (l : List SitEntry) (x : SitEntry) (h : findSit segNo l = some x) : x ∈ l ∧ (x.segNo == segNo) := by
  induction l <;> first | grind [findSit] | grind (splits := 20) [findSit, Option.isSome]
theorem Z25 (segNo : Nat) (l : List SitEntry) (h : findSit segNo l = none) : ∀ x ∈ l, ¬(x.segNo == segNo) := by
  induction l <;> first | grind [findSit] | grind (splits := 20) [findSit, Option.isSome]
theorem Z26 (nid : Nat) (l : List NatEntry) (x : NatEntry) (h : findNat nid l = some x) : x ∈ l ∧ (x.nid == nid) := by
  induction l <;> first | grind [findNat] | grind (splits := 20) [findNat, Option.isSome]
theorem Z27 (nid : Nat) (l : List NatEntry) (h : findNat nid l = none) : ∀ x ∈ l, ¬(x.nid == nid) := by
  induction l <;> first | grind [findNat] | grind (splits := 20) [findNat, Option.isSome]
theorem Z28 (nid : Nat) (l : List NatEntry) (x : NatEntry) (h : x ∈ remNatEntry nid l) : x ∈ l := by
  induction l <;> first | grind [remNatEntry] | grind (splits := 20) [remNatEntry, Option.isSome]
theorem Z29 (nid : Nat) (l : List NatEntry) (x : NatEntry) (h : x ∈ l) (hc : ¬(x.nid == nid)) : x ∈ remNatEntry nid l := by
  induction l <;> first | grind [remNatEntry] | grind (splits := 20) [remNatEntry, Option.isSome]
theorem Z30 (nid : Nat) (l : List NatEntry) (h : (findNat nid l).isSome = true) : (remNatEntry nid l).length + 1 = l.length := by
  induction l <;> first | grind [remNatEntry, findNat, Option.isSome] | grind (splits := 20) [remNatEntry, findNat, Option.isSome, Option.isSome]
theorem Z31 (segNo blkOff : Nat) (l : List NatEntry) : physUsed segNo blkOff l = true ↔ ∃ x ∈ l, ((x.segNo == segNo && x.blkOff == blkOff)) := by
  induction l <;> first | grind [physUsed] | grind (splits := 20) [physUsed, Option.isSome]
theorem Z32 (segNo blkOff : Nat) (l m : List NatEntry) : physUsed segNo blkOff (l ++ m) = (physUsed segNo blkOff l || physUsed segNo blkOff m) := by
  induction l <;> first | grind [physUsed] | grind (splits := 20) [physUsed, Option.isSome]
theorem Z33 (segNo : Nat) (l m : List NatEntry) : countNatInSeg segNo (l ++ m) = countNatInSeg segNo l + countNatInSeg segNo m := by
  induction l <;> first | grind [countNatInSeg] | grind (splits := 20) [countNatInSeg, Option.isSome]
theorem Z34 (st : SegState) (l m : List SitEntry) : countSegState st (l ++ m) = countSegState st l + countSegState st m := by
  induction l <;> first | grind [countSegState] | grind (splits := 20) [countSegState, Option.isSome]
theorem Z35  (l m : List SitEntry) : sumValidBlocks  (l ++ m) = sumValidBlocks  l + sumValidBlocks  m := by
  induction l <;> first | grind [sumValidBlocks] | grind (splits := 20) [sumValidBlocks, Option.isSome]
theorem Z36 (segNo : Nat) (k : Nat) (fn : NatEntry → NatEntry) (l : List NatEntry) (e : NatEntry) (h : findNat k l = some e) : countNatInSeg segNo (updNat k fn l) + ((if e.segNo == segNo then 1 else 0)) = countNatInSeg segNo l + ((if (fn e).segNo == segNo then 1 else 0)) := by
  induction l <;> first | grind [findNat, updNat, countNatInSeg] | grind (splits := 20) [findNat, updNat, countNatInSeg, Option.isSome]
theorem Z37 (st : SegState) (k : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (e : SitEntry) (h : findSit k l = some e) : countSegState st (updSit k fn l) + ((if e.state == st then 1 else 0)) = countSegState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findSit, updSit, countSegState] | grind (splits := 20) [findSit, updSit, countSegState, Option.isSome]
theorem Z38 (segNo : Nat) (k : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat k l = some e) : ((if e.segNo == segNo then 1 else 0)) ≤ countNatInSeg segNo l := by
  induction l <;> first | grind [findNat, countNatInSeg] | grind (splits := 20) [findNat, countNatInSeg, Option.isSome]
theorem Z39 (st : SegState) (k : Nat) (l : List SitEntry) (e : SitEntry) (h : findSit k l = some e) : ((if e.state == st then 1 else 0)) ≤ countSegState st l := by
  induction l <;> first | grind [findSit, countSegState] | grind (splits := 20) [findSit, countSegState, Option.isSome]
theorem Z40 (l : List SitEntry) : (NoDupSit l) ↔ (l.map (·.segNo)).Nodup := by
  induction l with
  | nil => simp [NoDupSit]
  | cons a0 t ih => simp only [NoDupSit, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z41 (a : SitEntry) (l : List SitEntry) (h : NoDupSit l) (h2 : ∀ x ∈ l, x.segNo ≠ a.segNo) : NoDupSit (l ++ [a]) := by
  rw [Z40] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z42 (segNo : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (hf_fn : ∀ x, (fn x).segNo = x.segNo) : ((updSit segNo fn l).map (·.segNo)).Sublist (l.map (·.segNo)) := by
  induction l with
  | nil => simp [updSit]
  | cons a0 t ih =>
    simp only [updSit, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z43 (segNo : Nat) (fn : SitEntry → SitEntry) (l : List SitEntry) (hf_fn : ∀ x, (fn x).segNo = x.segNo) (h : NoDupSit l) : NoDupSit (updSit segNo fn l) := by
  rw [Z40] at h ⊢; exact h.sublist (Z42 segNo fn l hf_fn)
theorem Z44 (segNo : Nat) (k0 : Nat) (l0 : List NatEntry) (e0 : NatEntry) (h : findNat k0 l0 = some e0) : (if e0.segNo == segNo then 1 else 0) ≤ countNatInSeg segNo l0 := by
  induction l0 with
  | nil => simp [findNat] at h
  | cons a0 t0 ih =>
    simp only [findNat] at h; split at h
    · cases h; simp only [countNatInSeg]; omega
    · have := ih h; simp only [countNatInSeg]; omega
theorem Z45 (segNo : Nat) (k0 : Nat) (l0 : List NatEntry) (e0 : NatEntry) (h : findNat k0 l0 = some e0) : countNatInSeg segNo (remNatEntry k0 l0) + (if e0.segNo == segNo then 1 else 0) = countNatInSeg segNo l0 := by
  induction l0 with
  | nil => simp [findNat] at h
  | cons a0 t0 ih =>
    simp only [findNat] at h; simp only [remNatEntry]; split at h
    · rename_i c; cases h; simp only [c, if_true, countNatInSeg]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countNatInSeg]; omega
theorem Z46 (st : SegState) (k0 : Nat) (l0 : List SitEntry) (e0 : SitEntry) (h : findSit k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countSegState st l0 := by
  induction l0 with
  | nil => simp [findSit] at h
  | cons a0 t0 ih =>
    simp only [findSit] at h; split at h
    · cases h; simp only [countSegState]; omega
    · have := ih h; simp only [countSegState]; omega
theorem Z47  (k0 : Nat) (l0 : List SitEntry) (e0 : SitEntry) (h : findSit k0 l0 = some e0) : e0.validBlocks ≤ sumValidBlocks l0 := by
  induction l0 with
  | nil => simp [findSit] at h
  | cons a0 t0 ih =>
    simp only [findSit] at h; split at h
    · cases h; simp only [sumValidBlocks]; omega
    · have := ih h; simp only [sumValidBlocks]; omega
theorem Z48 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z49 (l : List SitEntry) (hn : NoDupSit l) (x y : SitEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.segNo = y.segNo) : x = y := by
  rw [Z40] at hn; exact Z48 _ l hn x y hx hy e
theorem Z50 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (x : SitEntry) (h : x ∈ updSit segNo0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.segNo = segNo0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSit] at h
  | cons a0 t ih => simp only [updSit] at h; grind
theorem Z51 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (h : ∀ y ∈ l, y.segNo ≠ segNo0) : updSit segNo0 fn0 l = l := by
  induction l with
  | nil => simp [updSit]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updSit, *]
theorem Z52 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (hf : ∀ y, (fn0 y).segNo = y.segNo) (hn : (l.map (·.segNo)).Nodup) (x : SitEntry) (h : x ∈ updSit segNo0 fn0 l) : (x ∈ l ∧ x.segNo ≠ segNo0) ∨ ∃ y ∈ l, y.segNo = segNo0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSit] at h
  | cons a0 t ih => have hz := Z51 segNo0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updSit] at h; grind
theorem Z53 (st0 : SegState) (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (e : SitEntry) (hn : (l.map (·.segNo)).Nodup) (hm : e ∈ l) (hk : e.segNo = segNo0) : countSegState st0 (updSit segNo0 fn0 l) + countSegState st0 [e] = countSegState st0 l + countSegState st0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z51 segNo0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSit, countSegState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.segNo = segNo0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSit, countSegState, c] at *; omega
theorem Z54 (st0 : SegState) (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (e : SitEntry) (hn : NoDupSit l) (hm : e ∈ l) (hk : e.segNo = segNo0) : countSegState st0 (updSit segNo0 fn0 l) + countSegState st0 [e] = countSegState st0 l + countSegState st0 [fn0 e] := by
  rw [Z40] at hn; exact Z53 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z54 => countSegState st0 (updSit segNo0 fn0 l), e ∈ l
theorem Z55  (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (e : SitEntry) (hn : (l.map (·.segNo)).Nodup) (hm : e ∈ l) (hk : e.segNo = segNo0) : sumValidBlocks  (updSit segNo0 fn0 l) + sumValidBlocks  [e] = sumValidBlocks  l + sumValidBlocks  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z51 segNo0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSit, sumValidBlocks, w, hk]; try omega
    · have := i g; have c : ¬ (a0.segNo = segNo0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSit, sumValidBlocks, c] at *; omega
theorem Z56  (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (e : SitEntry) (hn : NoDupSit l) (hm : e ∈ l) (hk : e.segNo = segNo0) : sumValidBlocks  (updSit segNo0 fn0 l) + sumValidBlocks  [e] = sumValidBlocks  l + sumValidBlocks  [fn0 e] := by
  rw [Z40] at hn; exact Z55 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z56 => sumValidBlocks  (updSit segNo0 fn0 l), e ∈ l
theorem Z57 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (hf : ∀ y, (fn0 y).segNo = y.segNo) : findSit segNo0 (updSit segNo0 fn0 l) = (findSit segNo0 l).map fn0 := by
  induction l with
  | nil => simp [updSit, findSit]
  | cons a0 t ih => by_cases c : a0.segNo = segNo0 <;> simp [updSit, findSit, c, hf, ih]
theorem Z58 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (j : Nat) (hf : ∀ y, (fn0 y).segNo = y.segNo) (hj : j ≠ segNo0) : findSit j (updSit segNo0 fn0 l) = findSit j l := by
  induction l with
  | nil => simp [updSit, findSit]
  | cons a0 t ih => by_cases c : a0.segNo = segNo0 <;> by_cases c2 : a0.segNo = j <;> first | (simp [updSit, findSit, c, c2, hf, ih]; done) | (simp [updSit, findSit, c, c2, hf, ih] <;> simp_all; done) | grind [updSit, findSit]
theorem Z59 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (y : SitEntry) (hn : NoDupSit l) (h : y ∈ l) : (y ∈ updSit segNo0 fn0 l ∧ y.segNo ≠ segNo0) ∨ (fn0 y ∈ updSit segNo0 fn0 l ∧ y.segNo = segNo0) := by
  rw [Z40] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z51 segNo0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.segNo = segNo0
      · exact Or.inr ⟨by simp [updSit, c], c⟩
      · exact Or.inl ⟨by simp [updSit, c], c⟩
    · by_cases c : a0.segNo = segNo0
      · have e : y.segNo ≠ segNo0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updSit, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updSit, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updSit, c, q.1], q.2⟩
grind_pattern Z59 => updSit segNo0 fn0 l, y ∈ l
theorem Z60 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (e x : SitEntry) (hf : ∀ y, (fn0 y).segNo = y.segNo) (hn : NoDupSit l) (hm : e ∈ l) (hk : e.segNo = segNo0) (h : x ∈ updSit segNo0 fn0 l) : (x ∈ l ∧ x.segNo ≠ segNo0) ∨ x = fn0 e := by
  have q := hn; rw [Z40] at q
  rcases Z52 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z49 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z60 => x ∈ updSit segNo0 fn0 l, e ∈ l
theorem Z61 (segNo0 : Nat) (fn0 : SitEntry → SitEntry) (l : List SitEntry) (hf : ∀ y, (fn0 y).segNo = y.segNo) (hn : NoDupSit l) (x : SitEntry) (h : x ∈ updSit segNo0 fn0 l) : (x ∈ l ∧ x.segNo ≠ segNo0) ∨ ∃ y ∈ l, y.segNo = segNo0 ∧ x = fn0 y := by
  rw [Z40] at hn; exact Z52 (hf := hf) (hn := hn) (h := h) ..
theorem Z62 (nid0 : Nat) (fn0 : NatEntry → NatEntry) (l : List NatEntry) (x : NatEntry) (h : x ∈ updNat nid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.nid = nid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updNat] at h
  | cons a0 t ih => simp only [updNat] at h; grind
theorem Z66 (nid0 : Nat) (fn0 : NatEntry → NatEntry) (l : List NatEntry) (hf : ∀ y, (fn0 y).nid = y.nid) : findNat nid0 (updNat nid0 fn0 l) = (findNat nid0 l).map fn0 := by
  induction l with
  | nil => simp [updNat, findNat]
  | cons a0 t ih => by_cases c : a0.nid = nid0 <;> simp [updNat, findNat, c, hf, ih]
theorem Z67 (nid0 : Nat) (fn0 : NatEntry → NatEntry) (l : List NatEntry) (j : Nat) (hf : ∀ y, (fn0 y).nid = y.nid) (hj : j ≠ nid0) : findNat j (updNat nid0 fn0 l) = findNat j l := by
  induction l with
  | nil => simp [updNat, findNat]
  | cons a0 t ih => by_cases c : a0.nid = nid0 <;> by_cases c2 : a0.nid = j <;> first | (simp [updNat, findNat, c, c2, hf, ih]; done) | (simp [updNat, findNat, c, c2, hf, ih] <;> simp_all; done) | grind [updNat, findNat]
theorem Z68 (segNo0 : Nat) (l : List SitEntry) (e : SitEntry) (h : findSit segNo0 l = some e) : e ∈ l ∧ (e.segNo == segNo0) := by
  induction l generalizing e with
  | nil => simp [findSit] at h
  | cons a0 t ih => first | grind [findSit] | (simp only [findSit] at h; (repeat' split at h) <;> grind)
grind_pattern Z68 => findSit segNo0 l, some e
theorem Z69 (segNo0 : Nat) (l : List SitEntry) (e : SitEntry) (h : findSit segNo0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSit] at h
  | cons a0 t ih => first | grind [findSit] | (simp only [findSit] at h; (repeat' split at h) <;> grind)
theorem Z70 (nid0 : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat nid0 l = some e) : e ∈ l ∧ (e.nid == nid0) := by
  induction l generalizing e with
  | nil => simp [findNat] at h
  | cons a0 t ih => first | grind [findNat] | (simp only [findNat] at h; (repeat' split at h) <;> grind)
grind_pattern Z70 => findNat nid0 l, some e
theorem Z71 (nid0 : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat nid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findNat] at h
  | cons a0 t ih => first | grind [findNat] | (simp only [findNat] at h; (repeat' split at h) <;> grind)
theorem Z72 (segNo0 : Nat) (l : List NatEntry) (e : NatEntry) (h : e ∈ l) : countNatInSeg segNo0 [e] ≤ countNatInSeg segNo0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countNatInSeg]; omega
                    · have := ih g; simp only [countNatInSeg] at *; omega
grind_pattern Z72 => countNatInSeg segNo0 l, e ∈ l
theorem Z73 (st0 : SegState) (l : List SitEntry) (e : SitEntry) (h : e ∈ l) : countSegState st0 [e] ≤ countSegState st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSegState]; omega
                    · have := ih g; simp only [countSegState] at *; omega
grind_pattern Z73 => countSegState st0 l, e ∈ l
theorem Z74  (l : List SitEntry) (e : SitEntry) (h : e ∈ l) : sumValidBlocks  [e] ≤ sumValidBlocks  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumValidBlocks]; omega
                    · have := ih g; simp only [sumValidBlocks] at *; omega
grind_pattern Z74 => sumValidBlocks  l, e ∈ l
theorem Z79 (segNo1 : Nat) (nid0 : Nat) (l : List NatEntry) : countNatInSeg segNo1 (remNatEntry nid0 l) ≤ countNatInSeg segNo1 l := by
  induction l with
  | nil => simp [remNatEntry, countNatInSeg]
  | cons a0 t ih => simp only [remNatEntry, countNatInSeg]; (repeat' split) <;> simp_all [countNatInSeg] <;> omega
grind_pattern Z79 => countNatInSeg segNo1 (remNatEntry nid0 l)
theorem Z80 (l : List SitEntry) : NoDupSit l ↔ l.Pairwise (fun uu vv => uu.segNo ≠ vv.segNo) := by
  induction l with
  | nil => simp [NoDupSit]
  | cons a t ih => first | (simp only [NoDupSit, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupSit]
    | cons c u =>
      simp only [NoDupSit] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z81 (l m : List SitEntry) (h : m.Sublist l) (h2 : NoDupSit l) : NoDupSit m := by
  rw [Z80] at *; exact h2.sublist h
theorem Z82 (l : List SitEntry) (h : NoDupSit l) : NoDupSit l.tail := Z81 _ _ (List.tail_sublist _) h
theorem Z83 (l : List SitEntry) (h : NoDupSit l) : NoDupSit l.dropLast := Z81 _ _ (List.dropLast_sublist _) h
theorem Z84 (l : List NatEntry) : NoDupNat l ↔ l.Pairwise (fun uu vv => uu.nid ≠ vv.nid ∧ ¬(uu.segNo = vv.segNo ∧ uu.blkOff = vv.blkOff)) := by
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
theorem Z85 (l m : List NatEntry) (h : m.Sublist l) (h2 : NoDupNat l) : NoDupNat m := by
  rw [Z84] at *; exact h2.sublist h
theorem Z86 (l : List NatEntry) (h : NoDupNat l) : NoDupNat l.tail := Z85 _ _ (List.tail_sublist _) h
theorem Z87 (l : List NatEntry) (h : NoDupNat l) : NoDupNat l.dropLast := Z85 _ _ (List.dropLast_sublist _) h
theorem Z88 (nid0 : Nat) (l : List NatEntry) : (remNatEntry nid0 l).Sublist l := by
  induction l with
  | nil => simp [remNatEntry]
  | cons a0 t ih => simp only [remNatEntry]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem Z89 (nid0 : Nat) (l : List NatEntry) (h : NoDupNat l) : NoDupNat (remNatEntry nid0 l) := Z85 _ _ (Z88 nid0 l) h
def A (st : SegState) (b : SitEntry) : Nat := if b.state == st then 1 else 0
def P (m : Nat) (p : SitEntry) : Prop := p.validBlocks ≤ m ∧ (p.state = .free → p.validBlocks = 0) ∧ (p.state = .active → p.validBlocks < m)
theorem bq (a b : SegState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def cn (g : SitEntry → Nat) : List SitEntry → Nat | [] => 0 | b :: r => g b + cn g r
theorem fm (i : Nat) (l : List SitEntry) (p : SitEntry) (h : findSit i l = some p) : p ∈ l ∧ p.segNo = i := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findSit] at h; split at h
                   · rename_i z; cases h; exact ⟨by simp, by simpa using z⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem mf (l : List SitEntry) (h : NoDupSit l) (p : SitEntry) (m : p ∈ l) : findSit p.segNo l = some p := by
  induction l with
  | nil => cases m
  | cons a r ih => simp only [findSit]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by have := h.1 p m; simp only [beq_iff_eq]; intro e; first | exact this e | exact this e.symm)]; exact ih h.2 m
theorem up (i : Nat) (fn : SitEntry → SitEntry) (g : SitEntry → Nat) (l : List SitEntry) (p : SitEntry) (h : findSit i l = some p) : cn g (updSit i fn l) + g p = cn g l + g (fn p) ∧ g p ≤ cn g l := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findSit] at h; simp only [updSit]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [cn]; omega
                   · rename_i z; rw [if_neg z]; have := ih h; simp only [cn]; omega
theorem pr (i : Nat) (fn : SitEntry → SitEntry) (P : SitEntry → Prop) (l : List SitEntry) (p : SitEntry) (h : findSit i l = some p) (a : ∀ x ∈ l, P x) (q : P (fn p)) : ∀ x ∈ updSit i fn l, P x := by
  induction l with
  | nil => cases h
  | cons c r ih => simp only [findSit] at h; simp only [updSit]; split at h
                   · rename_i z; cases h; rw [if_pos z]; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact q
                     · exact a x (List.mem_cons_of_mem _ m)
                   · rename_i z; rw [if_neg z]; intro x m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact a c (by simp)
                     · exact ih h (fun x m => a x (List.mem_cons_of_mem _ m)) x m
theorem mi (i : Nat) (fn : SitEntry → SitEntry) (hi : ∀ x, (fn x).segNo = x.segNo) (l : List SitEntry) : ∀ x ∈ updSit i fn l, ∃ y ∈ l, y.segNo = x.segNo ∧ (x = y ∨ (y.segNo = i ∧ x = fn y)) := by
  induction l with
  | nil => intro x m; cases m
  | cons c r ih => simp only [updSit]; split
                   · rename_i z; intro x m; rcases List.mem_cons.1 m with m | m
                     · exact ⟨c, by simp, by rw [m, hi], Or.inr ⟨by simpa using z, m⟩⟩
                     · exact ⟨x, List.mem_cons_of_mem _ m, rfl, Or.inl rfl⟩
                   · intro x m; rcases List.mem_cons.1 m with m | m
                     · exact ⟨c, by simp, by rw [m], Or.inl m⟩
                     · obtain ⟨y, a, e⟩ := ih x m; exact ⟨y, List.mem_cons_of_mem _ a, e⟩
theorem ndu (i : Nat) (fn : SitEntry → SitEntry) (hi : ∀ x, (fn x).segNo = x.segNo) (l : List SitEntry) (h : NoDupSit l) : NoDupSit (updSit i fn l) := by
  induction l with
  | nil => trivial
  | cons c r ih => simp only [updSit]; split
                   · exact ⟨fun x m => by rw [hi]; exact h.1 x m, h.2⟩
                   · refine ⟨fun x m => ?_, ih h.2⟩; obtain ⟨y, a, e, _⟩ := mi i fn hi r x m; rw [← e]; exact h.1 y a
theorem fo (i j : Nat) (n : j ≠ i) (fn : SitEntry → SitEntry) (hi : ∀ x, (fn x).segNo = x.segNo) (l : List SitEntry) : findSit j (updSit i fn l) = findSit j l := by
  induction l with
  | nil => rfl
  | cons c r ih => simp only [updSit]; split
                   · rename_i z; have z : c.segNo = i := by simpa using z
                     simp only [findSit, hi]; rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by simp only [beq_iff_eq]; omega)]
                   · simp only [findSit, ih]
theorem fu (i : Nat) (fn : SitEntry → SitEntry) (hi : ∀ x, (fn x).segNo = x.segNo) (l : List SitEntry) (p : SitEntry) (h : findSit i l = some p) : findSit i (updSit i fn l) = some (fn p) := by
  induction l with
  | nil => cases h
  | cons c r ih => simp only [findSit] at h; simp only [updSit]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [findSit, hi]; rw [if_pos z]
                   · rename_i z; rw [if_neg z]; simp only [findSit]; rw [if_neg z]; exact ih h
def C (l : List SitEntry) (w : Nat) (n0 n1 n2 n3 n4 : Nat) : Prop := NoDupSit l ∧ (∀ x ∈ l, P w x) ∧ n0 = cn (A .free) l ∧ n1 = cn (A .active) l ∧ n2 = cn (A .dirty) l ∧ n3 = cn (A .gcVictim) l ∧ n4 = cn (fun x => x.validBlocks) l
theorem U {l : List SitEntry} {w : Nat} {n0 n1 n2 n3 n4 m0 m1 m2 m3 m4 : Nat} {i : Nat} {fn : SitEntry → SitEntry} {p : SitEntry} (h : C l w n0 n1 n2 n3 n4) (e : findSit i l = some p) (hi : ∀ x, (fn x).segNo = x.segNo) (q : P w (fn p)) (c0 : m0 + (A .free) p = n0 + (A .free) (fn p)) (c1 : m1 + (A .active) p = n1 + (A .active) (fn p)) (c2 : m2 + (A .dirty) p = n2 + (A .dirty) (fn p)) (c3 : m3 + (A .gcVictim) p = n3 + (A .gcVictim) (fn p)) (c4 : m4 + (p.validBlocks) = n4 + ((fn p).validBlocks)) : C (updSit i fn l) w m0 m1 m2 m3 m4 := by
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := h
  refine ⟨ndu _ _ hi _ a, pr _ _ _ _ _ e b q, ?_, ?_, ?_, ?_, ?_⟩
  · have := (up i fn (A .free) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (A .active) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (A .dirty) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (A .gcVictim) l p e).1; try dsimp only at this
    omega
  · have := (up i fn (fun x => x.validBlocks) l p e).1; try dsimp only at this
    omega
theorem K {l : List SitEntry} {w : Nat} {n0 n1 n2 n3 n4 : Nat} {i : Nat} {p : SitEntry} (h : C l w n0 n1 n2 n3 n4) (e : findSit i l = some p) : P w p ∧ (A .free) p ≤ n0 ∧ (A .active) p ≤ n1 ∧ (A .dirty) p ≤ n2 ∧ (A .gcVictim) p ≤ n3 ∧ (p.validBlocks) ≤ n4 := by
  obtain ⟨a, b, h0, h1, h2, h3, h4⟩ := h
  exact ⟨b p (fm _ _ _ e).1, by rw [h0]; exact (up i id (A .free) l p e).2, by rw [h1]; exact (up i id (A .active) l p e).2, by rw [h2]; exact (up i id (A .dirty) l p e).2, by rw [h3]; exact (up i id (A .gcVictim) l p e).2, by rw [h4]; exact (up i id (fun x => x.validBlocks) l p e).2⟩
theorem N {l : List SitEntry} {w w1 : Nat} {n0 n1 n2 n3 n4 m0 m1 m2 m3 m4 : Nat} {p : SitEntry} (h : C l w n0 n1 n2 n3 n4) (e : ∀ x ∈ l, x.segNo ≠ p.segNo) (mo : ∀ x, P w x → P w1 x) (q : P w1 p) (c0 : m0 = n0 + (A .free) p) (c1 : m1 = n1 + (A .active) p) (c2 : m2 = n2 + (A .dirty) p) (c3 : m3 = n3 + (A .gcVictim) p) (c4 : m4 = n4 + (p.validBlocks)) : C (p :: l) w1 m0 m1 m2 m3 m4 := by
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
theorem e0 (l : List SitEntry) : countSegState .free l = cn (A .free) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countSegState, cn, ih] <;> rfl
theorem e1 (l : List SitEntry) : countSegState .active l = cn (A .active) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countSegState, cn, ih] <;> rfl
theorem e2 (l : List SitEntry) : countSegState .dirty l = cn (A .dirty) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countSegState, cn, ih] <;> rfl
theorem e3 (l : List SitEntry) : countSegState .gcVictim l = cn (A .gcVictim) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countSegState, cn, ih] <;> rfl
theorem e4 (l : List SitEntry) : sumValidBlocks l = cn (fun x => x.validBlocks) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumValidBlocks, cn, ih] <;> rfl
theorem len (l : List SitEntry) : cn (A .free) l + cn (A .active) l + cn (A .dirty) l + cn (A .gcVictim) l = l.length := by
  induction l with
  | nil => rfl
  | cons p r ih =>
    have : A .free p + A .active p + A .dirty p + A .gcVictim p = 1 := by simp only [A]; cases p.state <;> rfl
    simp only [cn, List.length_cons]; omega
def J (l : List SitEntry) (c : Nat → Nat) : Prop := ∀ x ∈ l, x.validBlocks = c x.segNo
theorem ju (l : List SitEntry) (c d : Nat → Nat) (i : Nat) (fn : SitEntry → SitEntry) (p : SitEntry) (n : NoDupSit l) (h : J l c) (hi : ∀ x, (fn x).segNo = x.segNo) (e : findSit i l = some p) (q : (fn p).validBlocks = d i) (o : ∀ k, k ≠ i → d k = c k) : J (updSit i fn l) d := by
  intro x m; by_cases z : x.segNo = i
  · have a := mf _ (ndu i fn hi l n) x m; rw [z, fu i fn hi l p e] at a; cases a; rw [z]; exact q
  · obtain ⟨y, m, e, k⟩ := mi i fn hi l x m; rcases k with k | ⟨k, _⟩
    · rw [o _ z, k]; exact h y m
    · exact absurd (e.symm.trans k) z
def L (l : List SitEntry) (k : Nat) : Prop := ∃ y, findSit k l = some y ∧ y.state ≠ .free
theorem lk (l : List SitEntry) (i k : Nat) (fn : SitEntry → SitEntry) (p : SitEntry) (hi : ∀ x, (fn x).segNo = x.segNo) (e : findSit i l = some p) (q : k = i → (fn p).state ≠ .free) (h : L l k) : L (updSit i fn l) k := by
  by_cases z : k = i
  · subst z; exact ⟨_, fu k fn hi l p e, q rfl⟩
  · unfold L; rw [fo i k z fn hi l]; exact h
def N1 (k : Nat) (e : NatEntry) : Nat := if e.segNo = k then 1 else 0
theorem cc (k : Nat) (e : NatEntry) (l : List NatEntry) : countNatInSeg k (e :: l) = N1 k e + countNatInSeg k l := by
  simp only [countNatInSeg, N1, beq_iff_eq]
theorem nm (i : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat i l = some e) : e ∈ l ∧ e.nid = i := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findNat] at h; split at h
                   · rename_i z; cases h; exact ⟨by simp, by simpa using z⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem ph (a b : Nat) (l : List NatEntry) (h : physUsed a b l = false) : ∀ x ∈ l, ¬ (a = x.segNo ∧ b = x.blkOff) := by
  induction l with
  | nil => intro x m; cases m
  | cons c r ih => simp only [physUsed, Bool.or_eq_false_iff] at h; intro x m; rcases List.mem_cons.1 m with m | m
                   · rw [m]; intro ⟨p, q⟩; rw [← p, ← q] at h; simp at h
                   · exact ih h.2 x m
theorem nr (i : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat i l = some e) (n : NoDupNat l) : NoDupNat (remNatEntry i l) ∧ (∀ k, countNatInSeg k (remNatEntry i l) + N1 k e = countNatInSeg k l) ∧ (remNatEntry i l).length + 1 = l.length ∧ ∀ x ∈ remNatEntry i l, x ∈ l := by
  induction l with
  | nil => cases h
  | cons a r ih => simp only [findNat] at h; simp only [remNatEntry]; split at h
                   · rename_i z; cases h; rw [if_pos z]; exact ⟨n.2, fun k => by rw [cc]; omega, rfl, fun x m => List.mem_cons_of_mem _ m⟩
                   · rename_i z; rw [if_neg z]; obtain ⟨a1, a2, a3, a4⟩ := ih h n.2
                     refine ⟨⟨fun x m => n.1 x (a4 x m), a1⟩, fun k => by have := a2 k; rw [cc, cc]; omega, by simp only [List.length_cons]; omega, fun x m => ?_⟩
                     rcases List.mem_cons.1 m with m | m
                     · rw [m]; simp
                     · exact List.mem_cons_of_mem _ (a4 x m)
theorem nu (i a b : Nat) (l : List NatEntry) (e : NatEntry) (h : findNat i l = some e) (n : NoDupNat l) (u : ∀ x ∈ l, ¬ (a = x.segNo ∧ b = x.blkOff)) : NoDupNat (updNat i (fun x => { x with segNo := a, blkOff := b }) l) ∧ (∀ k, countNatInSeg k (updNat i (fun x => { x with segNo := a, blkOff := b }) l) + N1 k e = countNatInSeg k l + if a = k then 1 else 0) ∧ (updNat i (fun x => { x with segNo := a, blkOff := b }) l).length = l.length ∧ ∀ x ∈ updNat i (fun x => { x with segNo := a, blkOff := b }) l, x ∈ l ∨ (x.nid = e.nid ∧ x.segNo = a ∧ x.blkOff = b) := by
  induction l with
  | nil => cases h
  | cons c r ih => simp only [findNat] at h; simp only [updNat]; split at h
                   · rename_i z; cases h; rw [if_pos z]
                     refine ⟨⟨fun x m => ⟨(n.1 x m).1, u x (List.mem_cons_of_mem _ m)⟩, n.2⟩, fun k => by rw [cc, cc]; show (if a = k then 1 else 0) + _ + _ = _; omega, rfl, fun x m => ?_⟩
                     rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact Or.inr ⟨rfl, rfl, rfl⟩
                     · exact Or.inl (List.mem_cons_of_mem _ m)
                   · rename_i z; rw [if_neg z]; obtain ⟨a1, a2, a3, a4⟩ := ih h n.2 (fun x m => u x (List.mem_cons_of_mem _ m))
                     refine ⟨⟨fun x m => ?_, a1⟩, fun k => by have := a2 k; rw [cc, cc]; omega, by simp only [List.length_cons]; omega, fun x m => ?_⟩
                     · rcases a4 x m with m | ⟨m1, m2, m3⟩
                       · exact n.1 x m
                       · have q := (n.1 e (nm _ _ _ h).1).1; have w := u c (by simp)
                         rw [m1, m2, m3]; exact ⟨q, fun k => w ⟨k.1.symm, k.2.symm⟩⟩
                     · rcases List.mem_cons.1 m with m | m
                       · rw [m]; exact Or.inl (by simp)
                       · exact (a4 x m).imp (List.mem_cons_of_mem _) id
def I (s : F2fsGcState) : Prop := C s.sit s.blocksPerSeg s.freeSegCount s.activeSegCount s.dirtySegCount s.victimSegCount s.totalValidBlocks ∧ 1 ≤ s.blocksPerSeg ∧ NoDupNat s.nat ∧ (∀ e ∈ s.nat, e.nid < s.nextNid ∧ e.blkOff < s.blocksPerSeg ∧ L s.sit e.segNo) ∧ J s.sit (fun k => countNatInSeg k s.nat) ∧ s.totalValidBlocks = s.nat.length
theorem vk (s : F2fsGcState) : ValidF2fsGc s ↔ I s := by
  simp only [ValidF2fsGc, I, e0, e1, e2, e3, e4]; constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩; exact ⟨⟨h2, fun x m => ⟨(h5 x m).1, (h5 x m).2.2⟩, h6, h7, h8, h9, h11⟩, h1, h3, h4, fun x m => (h5 x m).2.1, h12⟩
  · intro ⟨⟨h2, h5, h6, h7, h8, h9, h11⟩, h1, h3, h4, j, h12⟩; exact ⟨h1, h2, h3, h4, fun x m => ⟨(h5 x m).1, j x m, (h5 x m).2⟩, h6, h7, h8, h9, by have := len s.sit; omega, h11, h12⟩
theorem Z91 (s : F2fsGcState) (o : F2fsGcOp) (h0 : ValidF2fsGc s) : ValidF2fsGc (stepF2fsGc s o) := by
  obtain ⟨c0, h1, h2, h3, h4, h5⟩ := (vk _).1 h0
  cases o with
  | openActiveSeg i =>
    simp only [stepF2fsGc]; rcases e : findSit i s.sit with _ | p
    · exact h0
    · have k := K c0 e; have q := k.1; dsimp only; cases z : p.state
      case free =>
        have v := q.2.1 z; have m := fm _ _ _ e
        refine (vk _).2 ⟨U (fn := fun x => { x with state := .active }) c0 e (fun _ => rfl) ⟨q.1, fun e => (by cases e), fun _ => by show p.validBlocks < _; rw [v]; exact h1⟩ ?_ ?_ ?_ ?_ ?_, h1, h2, fun a b => ⟨(h3 a b).1, (h3 a b).2.1, lk _ _ _ _ _ (fun _ => rfl) e (fun _ e => (by cases e)) (h3 a b).2.2⟩, ju _ _ _ _ _ _ c0.1 h4 (fun _ => rfl) e (by have := h4 p m.1; rw [m.2] at this; exact this) (fun _ _ => rfl), h5⟩ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
      all_goals exact h0
  | selectVictim i =>
    simp only [stepF2fsGc]; rcases e : findSit i s.sit with _ | p
    · exact h0
    · have k := K c0 e; have q := k.1; dsimp only; cases z : p.state
      case dirty =>
        have m := fm _ _ _ e
        refine (vk _).2 ⟨U (fn := fun x => { x with state := .gcVictim }) c0 e (fun _ => rfl) ⟨q.1, fun e => (by cases e), fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_, h1, h2, fun a b => ⟨(h3 a b).1, (h3 a b).2.1, lk _ _ _ _ _ (fun _ => rfl) e (fun _ e => (by cases e)) (h3 a b).2.2⟩, ju _ _ _ _ _ _ c0.1 h4 (fun _ => rfl) e (by have := h4 p m.1; rw [m.2] at this; exact this) (fun _ _ => rfl), h5⟩ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
      all_goals exact h0
  | reclaimVictim i =>
    simp only [stepF2fsGc]; rcases e : findSit i s.sit with _ | p
    · exact h0
    · have k := K c0 e; have q := k.1; dsimp only; cases z : p.state
      case gcVictim =>
        have m := fm _ _ _ e; have v := h4 p m.1; rw [m.2] at v; dsimp only at v
        show ValidF2fsGc (if 0 < p.validBlocks then _ else _); split
        · exact h0
        · rename_i y; have y : p.validBlocks = 0 := by omega
          have ex : ∀ a ∈ s.nat, a.segNo ≠ i := by
            have : ∀ l : List NatEntry, countNatInSeg i l = 0 → ∀ a ∈ l, a.segNo ≠ i := by
              intro l; induction l with
              | nil => intro _ a m; cases m
              | cons a r ih => intro w b m; rw [cc] at w; rcases List.mem_cons.1 m with m | m
                               · rw [m]; intro x; simp only [N1, if_pos x] at w; omega
                               · exact ih (by omega) b m
            exact this _ (by omega)
          refine (vk _).2 ⟨U (fn := fun x => { x with state := .free }) c0 e (fun _ => rfl) ⟨q.1, fun _ => y, fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_, h1, h2, fun a b => ⟨(h3 a b).1, (h3 a b).2.1, lk _ _ _ _ _ (fun _ => rfl) e (fun x => absurd x (ex a b)) (h3 a b).2.2⟩, ju _ _ _ _ _ _ c0.1 h4 (fun _ => rfl) e v (fun _ _ => rfl), h5⟩ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
      all_goals exact h0
  | invalidateNode i =>
    simp only [stepF2fsGc]; rcases e : findNat i s.nat with _ | t
    · exact h0
    · obtain ⟨t1, t2⟩ := nm _ _ _ e; obtain ⟨p, e1, y⟩ := (h3 t t1).2.2; obtain ⟨r1, r2, r3, r4⟩ := nr _ _ _ e h2
      have k := K c0 e1; have q := k.1; have k5 := k.2.2.2.2.2; have m := fm _ _ _ e1; have v := h4 p m.1; rw [m.2] at v; dsimp only at v
      have w := r2 t.segNo; have w1 : N1 t.segNo t = 1 := if_pos rfl
      dsimp only
      refine (vk _).2 ⟨U (fn := fun x => { x with validBlocks := x.validBlocks - 1 }) c0 e1 (fun _ => rfl) ⟨by have := q.1; dsimp only; omega, fun e => absurd e y, fun e => by have := q.2.2 e; dsimp only; omega⟩ rfl rfl rfl rfl (by dsimp only; omega), h1, r1, fun a b => ⟨(h3 a (r4 a b)).1, (h3 a (r4 a b)).2.1, lk _ _ _ _ _ (fun _ => rfl) e1 (fun _ => y) (h3 a (r4 a b)).2.2⟩, ju _ _ _ _ _ _ c0.1 h4 (fun _ => rfl) e1 (by dsimp only; omega) (fun j n => ?_), by dsimp only; omega⟩
      have := r2 j; have n1 : N1 j t = 0 := if_neg (fun e => n e.symm); dsimp only; omega
  | allocNodeBlock i b =>
    simp only [stepF2fsGc]; split
    · exact h0
    · rename_i y; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true] at y; obtain ⟨y1, y2⟩ := y
      rcases e : findSit i s.sit with _ | p
      · exact h0
      · have k := K c0 e; have q := k.1; dsimp only; cases z : p.state
        case active =>
          have m := fm _ _ _ e; have v := h4 p m.1; rw [m.2] at v; dsimp only at v; have q3 := q.2.2 z; have u := ph _ _ _ y2
          show ValidF2fsGc { s with sit := updSit i (fun x => { x with validBlocks := x.validBlocks + 1, state := if (p.validBlocks + 1 == s.blocksPerSeg) = true then .dirty else .active }) s.sit, nat := { nid := s.nextNid, segNo := i, blkOff := b } :: s.nat, nextNid := s.nextNid + 1, activeSegCount := s.activeSegCount - (if (p.validBlocks + 1 == s.blocksPerSeg) = true then 1 else 0), dirtySegCount := s.dirtySegCount + (if (p.validBlocks + 1 == s.blocksPerSeg) = true then 1 else 0), totalValidBlocks := s.totalValidBlocks + 1, allocBlockCount := s.allocBlockCount + 1 }
          have base : ∀ fn : SitEntry → SitEntry, (∀ x, (fn x).segNo = x.segNo) → (fn p).validBlocks = p.validBlocks + 1 → (fn p).state ≠ .free → NoDupNat ({ nid := s.nextNid, segNo := i, blkOff := b } :: s.nat) ∧ (∀ a ∈ ({ nid := s.nextNid, segNo := i, blkOff := b } :: s.nat : List NatEntry), a.nid < s.nextNid + 1 ∧ a.blkOff < s.blocksPerSeg ∧ L (updSit i fn s.sit) a.segNo) ∧ J (updSit i fn s.sit) (fun k => countNatInSeg k ({ nid := s.nextNid, segNo := i, blkOff := b } :: s.nat)) := by
            intro fn hi hv hs; refine ⟨⟨fun x m => ⟨fun e => by have := (h3 x m).1; (try dsimp only at e); omega, u x m⟩, h2⟩, fun a m => ?_, ju _ _ _ _ _ _ c0.1 h4 hi e (by rw [hv, cc]; simp only [N1, if_true]; omega) (fun j n => by (try dsimp only); rw [cc]; simp only [N1]; rw [if_neg (fun e => n e.symm)]; omega)⟩
            rcases List.mem_cons.1 m with m | m
            · rw [m]; exact ⟨Nat.lt_succ_self _, by dsimp only; omega, _, fu i fn hi _ _ e, hs⟩
            · exact ⟨Nat.lt_succ_of_lt (h3 a m).1, (h3 a m).2.1, lk _ _ _ _ _ hi e (fun _ => hs) (h3 a m).2.2⟩
          by_cases f : (p.validBlocks + 1 == s.blocksPerSeg) = true
          · simp only [if_pos f]
            obtain ⟨b1, b2, b3⟩ := base (fun x => { x with validBlocks := x.validBlocks + 1, state := .dirty }) (fun _ => rfl) rfl (fun e => (by cases e))
            refine (vk _).2 ⟨U (fn := fun x => { x with validBlocks := x.validBlocks + 1, state := .dirty }) c0 e (fun _ => rfl) ⟨q3, fun e => (by cases e), fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_, h1, b1, b2, b3, congrArg (· + 1) h5⟩ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
          · simp only [if_neg f]; simp only [beq_iff_eq] at f
            obtain ⟨b1, b2, b3⟩ := base (fun x => { x with validBlocks := x.validBlocks + 1, state := .active }) (fun _ => rfl) rfl (fun e => (by cases e))
            refine (vk _).2 ⟨U (fn := fun x => { x with validBlocks := x.validBlocks + 1, state := .active }) c0 e (fun _ => rfl) ⟨q3, fun e => (by cases e), fun _ => by dsimp only; omega⟩ ?_ ?_ ?_ ?_ ?_, h1, b1, b2, b3, congrArg (· + 1) h5⟩ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
        all_goals exact h0
  | gcMigrateBlock i d b =>
    simp only [stepF2fsGc]; split
    · exact h0
    · rename_i y; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Bool.not_eq_true] at y; obtain ⟨y1, y2⟩ := y
      rcases e : findNat i s.nat with _ | t
      · exact h0
      · dsimp only; split
        · exact h0
        · rename_i x; have x : t.segNo ≠ d := by simpa using x
          rcases e1 : findSit t.segNo s.sit with _ | p <;> rcases e2 : findSit d s.sit with _ | r <;> try exact h0
          dsimp only; split
          · exact h0
          · rename_i w; simp only [Bool.or_eq_true, not_or, bne, bq, Bool.not_eq_true', Bool.not_eq_true, decide_eq_false_iff_not, Decidable.not_not, Bool.not_eq_false', decide_eq_true_eq] at w; obtain ⟨w1, w2⟩ := w
            obtain ⟨t1, t2⟩ := nm _ _ _ e; have u := ph _ _ _ y2; obtain ⟨r1, r2, r3, r4⟩ := nu i d b _ _ e h2 u
            have k := K c0 e1; have q := k.1; have k5 := k.2.2.2.2.2; have m := fm _ _ _ e1; have v := h4 p m.1; rw [m.2] at v; dsimp only at v
            have m' := fm _ _ _ e2; have v' := h4 r m'.1; rw [m'.2] at v'; dsimp only at v'
            have g1 := r2 t.segNo; rw [if_neg (fun e => x e.symm), show N1 t.segNo t = 1 from if_pos rfl] at g1
            have g2 := r2 d; rw [if_pos rfl, show N1 d t = 0 from if_neg x] at g2
            have c1 := U (fn := fun x => { x with validBlocks := x.validBlocks - 1 }) (m0 := s.freeSegCount) (m1 := s.activeSegCount) (m2 := s.dirtySegCount) (m3 := s.victimSegCount) (m4 := s.totalValidBlocks - 1) c0 e1 (fun _ => rfl) ⟨by have := q.1; dsimp only; omega, fun e => (by have a := w1.symm.trans e; cases a), fun e => (by have a := w1.symm.trans e; cases a)⟩ rfl rfl rfl rfl (by dsimp only; omega)
            have j1 := ju _ _ (fun j => if j = t.segNo then countNatInSeg j s.nat - 1 else countNatInSeg j s.nat) _ (fun x => { x with validBlocks := x.validBlocks - 1 }) _ c0.1 h4 (fun _ => rfl) e1 (by dsimp only; rw [if_pos rfl]; omega) (fun j n => if_neg n)
            have e3 := (fo t.segNo d (fun e => x e.symm) (fun x => { x with validBlocks := x.validBlocks - 1 }) (fun _ => rfl) s.sit).trans e2
            have k' := K c1 e3; have q3 := k'.1.2.2 w2; have z := w2; have k := k'
            have base : ∀ fn : SitEntry → SitEntry, (∀ x, (fn x).segNo = x.segNo) → (fn r).validBlocks = r.validBlocks + 1 → (fn r).state ≠ .free → (∀ a ∈ updNat i (fun x => { x with segNo := d, blkOff := b }) s.nat, a.nid < s.nextNid ∧ a.blkOff < s.blocksPerSeg ∧ L (updSit d fn (updSit t.segNo (fun x => { x with validBlocks := x.validBlocks - 1 }) s.sit)) a.segNo) ∧ J (updSit d fn (updSit t.segNo (fun x => { x with validBlocks := x.validBlocks - 1 }) s.sit)) (fun k => countNatInSeg k (updNat i (fun x => { x with segNo := d, blkOff := b }) s.nat)) := by
              intro fn hi hv hs; refine ⟨fun a m => ?_, ju _ _ _ _ _ _ c1.1 j1 hi e3 (by rw [hv]; (try dsimp only); omega) (fun j n => ?_)⟩
              · rcases r4 a m with m | ⟨n1, n2, n3⟩
                · exact ⟨(h3 a m).1, (h3 a m).2.1, lk _ _ _ _ _ hi e3 (fun _ => hs) (lk _ _ _ _ _ (fun _ => rfl) e1 (fun _ => by show p.state ≠ _; rw [w1]; intro e; cases e) (h3 a m).2.2)⟩
                · rw [n1, n2, n3]; exact ⟨(h3 t t1).1, by omega, _, fu d fn hi _ _ e3, hs⟩
              · have := r2 j; rw [if_neg (fun e => n e.symm)] at this; split
                · rename_i f; subst f; omega
                · rename_i f; rw [show N1 j t = 0 from if_neg (fun e => f e.symm)] at this; omega
            have tp : 1 ≤ s.totalValidBlocks := by omega
            by_cases f : (r.validBlocks + 1 == s.blocksPerSeg) = true
            · simp only [if_pos f]
              obtain ⟨b2, b3⟩ := base (fun x => { x with validBlocks := x.validBlocks + 1, state := .dirty }) (fun _ => rfl) rfl (fun e => (by cases e))
              refine (vk _).2 ⟨U (fn := fun x => { x with validBlocks := x.validBlocks + 1, state := .dirty }) c1 e3 (fun _ => rfl) ⟨q3, fun e => (by cases e), fun e => (by cases e)⟩ ?_ ?_ ?_ ?_ ?_, h1, r1, b2, b3, h5.trans r3.symm⟩ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
            · simp only [if_neg f]; simp only [beq_iff_eq] at f
              obtain ⟨b2, b3⟩ := base (fun x => { x with validBlocks := x.validBlocks + 1, state := .active }) (fun _ => rfl) rfl (fun e => (by cases e))
              refine (vk _).2 ⟨U (fn := fun x => { x with validBlocks := x.validBlocks + 1, state := .active }) c1 e3 (fun _ => rfl) ⟨q3, fun e => (by cases e), fun _ => by dsimp only; omega⟩ ?_ ?_ ?_ ?_ ?_, h1, r1, b2, b3, h5.trans r3.symm⟩ <;> first | rfl | omega | (simp [A, bq, z] at k ⊢; omega) | (simp [A, bq, z]; done) | (simp [A, bq, z]; omega)
theorem mk (n w : Nat) : C (mkInitSit n) w n 0 0 0 0 ∧ ∀ x ∈ mkInitSit n, x.segNo < n ∧ x.validBlocks = 0 := by
  induction n with
  | zero => exact ⟨⟨trivial, fun x m => (by cases m), rfl, rfl, rfl, rfl, rfl⟩, fun x m => (by cases m)⟩
  | succ n ih =>
    refine ⟨N ih.1 (fun x m => Nat.ne_of_lt (ih.2 x m).1) (fun _ h => h) ⟨Nat.zero_le _, fun _ => rfl, fun e => (by cases e)⟩ rfl rfl rfl rfl rfl, fun x m => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · rw [m]; exact ⟨Nat.lt_succ_self _, rfl⟩
    · exact ⟨Nat.lt_succ_of_lt (ih.2 x m).1, (ih.2 x m).2⟩
theorem ini (n b : Nat) (h : 1 ≤ b) : ValidF2fsGc (initF2fsGc n b) := (vk _).2 ⟨(mk n b).1, h, trivial, fun x m => (by cases m), fun x m => ((mk n b).2 x m).2, rfl⟩



theorem Z92 (ops : List F2fsGcOp) : ∀ s, ValidF2fsGc s → ValidF2fsGc (runF2fsGc s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z91 s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z92)); apply And.intro) | intro _)
  · exact Z92 _ _ (ini _ _ (by assumption))
  · grind [ValidF2fsGc, stepF2fsGc, findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]
  · (simp_all [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, initF2fsGc, stepF2fsGc, runF2fsGc, NoDupSit, NoDupNat, ValidF2fsGc, f2fsGcWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]; done)
  · (simp_all [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, initF2fsGc, stepF2fsGc, runF2fsGc, NoDupSit, NoDupNat, ValidF2fsGc, f2fsGcWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]; done)
  · (simp_all [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, initF2fsGc, stepF2fsGc, runF2fsGc, NoDupSit, NoDupNat, ValidF2fsGc, f2fsGcWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | rfl | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | rfl | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | rfl | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | rfl | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepF2fsGc]) <;> (repeat' split) <;> first | rfl | grind [findSit, updSit, findNat, updNat, remNatEntry, physUsed, countNatInSeg, countSegState, sumValidBlocks, mkInitSit, NoDupSit, NoDupNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z33, Z34, Z35, Z36, Z37, Z38, Z39, Z41, Z43, Z44, Z45, Z46, Z47, Z50, Z57, Z58, Z61, Z62, Z66, Z67, Z69, Z71, Z82, Z83, Z86, Z87, Z89]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
