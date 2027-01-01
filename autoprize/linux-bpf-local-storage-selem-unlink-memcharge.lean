/-
  AutoPrize (autoprize.org), problem linux-bpf-local-storage-selem-unlink-memcharge
  Accepted 2026-12-31, proof id 61239, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List OwnerStorage) (e : OwnerStorage) (h : findOwner k l = some e) : e ∈ l ∧ e.oid = k := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z1 (k : Nat) (l : List OwnerStorage) (h : findOwner k l = none) : ∀ e ∈ l, e.oid ≠ k := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z2 (k : Nat) (l : List OwnerStorage) (h : (findOwner k l).isSome = false) : findOwner k l = none := by
  induction l <;> first | grind [findOwner, Option.isSome] | grind (splits := 20) [findOwner, Option.isSome, Option.isSome]
theorem Z3 (k : Nat) (fn : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (x : OwnerStorage) (h : x ∈ modOwner k fn l) : x ∈ l ∨ ∃ e, findOwner k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findOwner, modOwner] | grind (splits := 20) [findOwner, modOwner, Option.isSome]
theorem Z4 (k : Nat) (fn : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (hf : ∀ e, (fn e).oid = e.oid) : findOwner k (modOwner k fn l) = (findOwner k l).map fn := by
  induction l <;> first | grind [findOwner, modOwner] | grind (splits := 20) [findOwner, modOwner, Option.isSome]
theorem Z5 (k j : Nat) (fn : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (hf : ∀ e, (fn e).oid = e.oid) (h : j ≠ k) : findOwner j (modOwner k fn l) = findOwner j l := by
  induction l <;> first | grind [findOwner, modOwner] | grind (splits := 20) [findOwner, modOwner, Option.isSome]
theorem Z6 (k : Nat) (l : List SmapEntry) (e : SmapEntry) (h : findMap k l = some e) : e ∈ l ∧ e.mapId = k := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem Z7 (k : Nat) (l : List SmapEntry) (h : findMap k l = none) : ∀ e ∈ l, e.mapId ≠ k := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem Z8 (k : Nat) (l : List SmapEntry) (h : (findMap k l).isSome = false) : findMap k l = none := by
  induction l <;> first | grind [findMap, Option.isSome] | grind (splits := 20) [findMap, Option.isSome, Option.isSome]
theorem Z9 (k : Nat) (fn : SmapEntry → SmapEntry) (l : List SmapEntry) (x : SmapEntry) (h : x ∈ modMap k fn l) : x ∈ l ∨ ∃ e, findMap k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMap, modMap] | grind (splits := 20) [findMap, modMap, Option.isSome]
theorem Z10 (k : Nat) (fn : SmapEntry → SmapEntry) (l : List SmapEntry) (hf : ∀ e, (fn e).mapId = e.mapId) : findMap k (modMap k fn l) = (findMap k l).map fn := by
  induction l <;> first | grind [findMap, modMap] | grind (splits := 20) [findMap, modMap, Option.isSome]
theorem Z11 (k j : Nat) (fn : SmapEntry → SmapEntry) (l : List SmapEntry) (hf : ∀ e, (fn e).mapId = e.mapId) (h : j ≠ k) : findMap j (modMap k fn l) = findMap j l := by
  induction l <;> first | grind [findMap, modMap] | grind (splits := 20) [findMap, modMap, Option.isSome]
theorem Z12 (k : Nat) (fn : OwnerStorage → OwnerStorage) (l : List OwnerStorage) : (modOwner k fn l).length = l.length := by
  induction l <;> first | grind [modOwner] | grind (splits := 20) [modOwner, Option.isSome]
theorem Z13 (k : Nat) (fn : SmapEntry → SmapEntry) (l : List SmapEntry) : (modMap k fn l).length = l.length := by
  induction l <;> first | grind [modMap] | grind (splits := 20) [modMap, Option.isSome]
theorem Z14 (k : Nat) (fn : BpfSelem → BpfSelem) (l : List BpfSelem) : (modSelem k fn l).length = l.length := by
  induction l <;> first | grind [modSelem] | grind (splits := 20) [modSelem, Option.isSome]
theorem Z15 (l m : List BpfSelem) : countLiveSelem (l ++ m) = countLiveSelem l + countLiveSelem m := by
  induction l <;> first | grind [countLiveSelem] | grind (splits := 20) [countLiveSelem, Option.isSome]
theorem Z16 (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z17 (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z18 (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z19 (oid : Nat) (l : List OwnerStorage) (x : OwnerStorage) (h : findOwner oid l = some x) : x ∈ l ∧ (x.oid == oid) := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z20 (oid : Nat) (l : List OwnerStorage) (h : findOwner oid l = none) : ∀ x ∈ l, ¬(x.oid == oid) := by
  induction l <;> first | grind [findOwner] | grind (splits := 20) [findOwner, Option.isSome]
theorem Z21 (mid : Nat) (l : List SmapEntry) (x : SmapEntry) (h : findMap mid l = some x) : x ∈ l ∧ (x.mapId == mid) := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem Z22 (mid : Nat) (l : List SmapEntry) (h : findMap mid l = none) : ∀ x ∈ l, ¬(x.mapId == mid) := by
  induction l <;> first | grind [findMap] | grind (splits := 20) [findMap, Option.isSome]
theorem Z23 (oid mid : Nat) (l : List BpfSelem) (x : BpfSelem) (h : findLiveSelem oid mid l = some x) : x ∈ l ∧ (x.linkedOwner && x.oid == oid && x.mapId == mid) := by
  induction l <;> first | grind [findLiveSelem] | grind (splits := 20) [findLiveSelem, Option.isSome]
theorem Z24 (oid mid : Nat) (l : List BpfSelem) (h : findLiveSelem oid mid l = none) : ∀ x ∈ l, ¬(x.linkedOwner && x.oid == oid && x.mapId == mid) := by
  induction l <;> first | grind [findLiveSelem] | grind (splits := 20) [findLiveSelem, Option.isSome]
theorem Z31 (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem Z45 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z46 (l : List OwnerStorage) (hn : NoDupNat (l.map (·.oid))) (x y : OwnerStorage) (hx : x ∈ l) (hy : y ∈ l) (e : x.oid = y.oid) : x = y := by
  rw [Z31] at hn; exact Z45 _ l hn x y hx hy e
theorem Z50 (l : List SmapEntry) (hn : NoDupNat (l.map (·.mapId))) (x y : SmapEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.mapId = y.mapId) : x = y := by
  rw [Z31] at hn; exact Z45 _ l hn x y hx hy e
theorem Z52 (l : List BpfSelem) (hn : NoDupNat (l.map (·.sid))) (x y : BpfSelem) (hx : x ∈ l) (hy : y ∈ l) (e : x.sid = y.sid) : x = y := by
  rw [Z31] at hn; exact Z45 _ l hn x y hx hy e
theorem Z59 (oid0 : Nat) (f0 : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (h : ∀ y ∈ l, y.oid ≠ oid0) : modOwner oid0 f0 l = l := by
  induction l with
  | nil => simp [modOwner]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [modOwner, *]
theorem Z60 (oid0 : Nat) (f0 : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (hf : ∀ y, (f0 y).oid = y.oid) (hn : (l.map (·.oid)).Nodup) (x : OwnerStorage) (h : x ∈ modOwner oid0 f0 l) : (x ∈ l ∧ x.oid ≠ oid0) ∨ ∃ y ∈ l, y.oid = oid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modOwner] at h
  | cons a0 t ih => have hz := Z59 oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [modOwner] at h; grind
theorem Z61 (oid0 : Nat) (f0 : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (hf : ∀ y, (f0 y).oid = y.oid) : findOwner oid0 (modOwner oid0 f0 l) = (findOwner oid0 l).map f0 := by
  induction l with
  | nil => simp [modOwner, findOwner]
  | cons a0 t ih => by_cases c : a0.oid = oid0 <;> simp [modOwner, findOwner, c, hf, ih]
theorem Z62 (oid0 : Nat) (f0 : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (j : Nat) (hf : ∀ y, (f0 y).oid = y.oid) (hj : j ≠ oid0) : findOwner j (modOwner oid0 f0 l) = findOwner j l := by
  induction l with
  | nil => simp [modOwner, findOwner]
  | cons a0 t ih => by_cases c : a0.oid = oid0 <;> by_cases c2 : a0.oid = j <;> first | (simp [modOwner, findOwner, c, c2, hf, ih]; done) | (simp [modOwner, findOwner, c, c2, hf, ih] <;> simp_all; done) | grind [modOwner, findOwner]
theorem Z63 (oid0 : Nat) (f0 : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (y : OwnerStorage) (hn : NoDupNat (l.map (·.oid))) (h : y ∈ l) : (y ∈ modOwner oid0 f0 l ∧ y.oid ≠ oid0) ∨ (f0 y ∈ modOwner oid0 f0 l ∧ y.oid = oid0) := by
  rw [Z31] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z59 oid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.oid = oid0
      · exact Or.inr ⟨by simp [modOwner, c], c⟩
      · exact Or.inl ⟨by simp [modOwner, c], c⟩
    · by_cases c : a0.oid = oid0
      · have e : y.oid ≠ oid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [modOwner, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [modOwner, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [modOwner, c, q.1], q.2⟩
grind_pattern Z63 => modOwner oid0 f0 l, y ∈ l
theorem Z64 (oid0 : Nat) (f0 : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (e x : OwnerStorage) (hf : ∀ y, (f0 y).oid = y.oid) (hn : NoDupNat (l.map (·.oid))) (hm : e ∈ l) (hk : e.oid = oid0) (h : x ∈ modOwner oid0 f0 l) : (x ∈ l ∧ x.oid ≠ oid0) ∨ x = f0 e := by
  have q := hn; rw [Z31] at q
  rcases Z60 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z46 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z64 => x ∈ modOwner oid0 f0 l, e ∈ l
theorem Z67 (mid0 : Nat) (f0 : SmapEntry → SmapEntry) (l : List SmapEntry) (h : ∀ y ∈ l, y.mapId ≠ mid0) : modMap mid0 f0 l = l := by
  induction l with
  | nil => simp [modMap]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [modMap, *]
theorem Z68 (mid0 : Nat) (f0 : SmapEntry → SmapEntry) (l : List SmapEntry) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : (l.map (·.mapId)).Nodup) (x : SmapEntry) (h : x ∈ modMap mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ ∃ y ∈ l, y.mapId = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modMap] at h
  | cons a0 t ih => have hz := Z67 mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [modMap] at h; grind
theorem Z69 (mid0 : Nat) (f0 : SmapEntry → SmapEntry) (l : List SmapEntry) (hf : ∀ y, (f0 y).mapId = y.mapId) : findMap mid0 (modMap mid0 f0 l) = (findMap mid0 l).map f0 := by
  induction l with
  | nil => simp [modMap, findMap]
  | cons a0 t ih => by_cases c : a0.mapId = mid0 <;> simp [modMap, findMap, c, hf, ih]
theorem Z70 (mid0 : Nat) (f0 : SmapEntry → SmapEntry) (l : List SmapEntry) (j : Nat) (hf : ∀ y, (f0 y).mapId = y.mapId) (hj : j ≠ mid0) : findMap j (modMap mid0 f0 l) = findMap j l := by
  induction l with
  | nil => simp [modMap, findMap]
  | cons a0 t ih => by_cases c : a0.mapId = mid0 <;> by_cases c2 : a0.mapId = j <;> first | (simp [modMap, findMap, c, c2, hf, ih]; done) | (simp [modMap, findMap, c, c2, hf, ih] <;> simp_all; done) | grind [modMap, findMap]
theorem Z71 (mid0 : Nat) (f0 : SmapEntry → SmapEntry) (l : List SmapEntry) (y : SmapEntry) (hn : NoDupNat (l.map (·.mapId))) (h : y ∈ l) : (y ∈ modMap mid0 f0 l ∧ y.mapId ≠ mid0) ∨ (f0 y ∈ modMap mid0 f0 l ∧ y.mapId = mid0) := by
  rw [Z31] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z67 mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mapId = mid0
      · exact Or.inr ⟨by simp [modMap, c], c⟩
      · exact Or.inl ⟨by simp [modMap, c], c⟩
    · by_cases c : a0.mapId = mid0
      · have e : y.mapId ≠ mid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [modMap, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [modMap, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [modMap, c, q.1], q.2⟩
grind_pattern Z71 => modMap mid0 f0 l, y ∈ l
theorem Z72 (mid0 : Nat) (f0 : SmapEntry → SmapEntry) (l : List SmapEntry) (e x : SmapEntry) (hf : ∀ y, (f0 y).mapId = y.mapId) (hn : NoDupNat (l.map (·.mapId))) (hm : e ∈ l) (hk : e.mapId = mid0) (h : x ∈ modMap mid0 f0 l) : (x ∈ l ∧ x.mapId ≠ mid0) ∨ x = f0 e := by
  have q := hn; rw [Z31] at q
  rcases Z68 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z50 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z72 => x ∈ modMap mid0 f0 l, e ∈ l
theorem Z75 (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (h : ∀ y ∈ l, y.sid ≠ sid0) : modSelem sid0 f0 l = l := by
  induction l with
  | nil => simp [modSelem]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [modSelem, *]
theorem Z76 (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (hf : ∀ y, (f0 y).sid = y.sid) (hn : (l.map (·.sid)).Nodup) (x : BpfSelem) (h : x ∈ modSelem sid0 f0 l) : (x ∈ l ∧ x.sid ≠ sid0) ∨ ∃ y ∈ l, y.sid = sid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [modSelem] at h
  | cons a0 t ih => have hz := Z75 sid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [modSelem] at h; grind
theorem Z77 (oid0 : Nat) (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (e : BpfSelem) (hn : (l.map (·.sid)).Nodup) (hm : e ∈ l) (hk : e.sid = sid0) : sumOwnerCharged oid0 (modSelem sid0 f0 l) + sumOwnerCharged oid0 [e] = sumOwnerCharged oid0 l + sumOwnerCharged oid0 [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z75 sid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [modSelem, sumOwnerCharged, w, hk]; try omega
    · have := i g; have c : ¬ (a0.sid = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [modSelem, sumOwnerCharged, c] at *; omega
theorem Z78 (oid0 : Nat) (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (e : BpfSelem) (hn : NoDupNat (l.map (·.sid))) (hm : e ∈ l) (hk : e.sid = sid0) : sumOwnerCharged oid0 (modSelem sid0 f0 l) + sumOwnerCharged oid0 [e] = sumOwnerCharged oid0 l + sumOwnerCharged oid0 [f0 e] := by
  rw [Z31] at hn; exact Z77 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z78 => sumOwnerCharged oid0 (modSelem sid0 f0 l), e ∈ l
theorem Z79  (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (e : BpfSelem) (hn : (l.map (·.sid)).Nodup) (hm : e ∈ l) (hk : e.sid = sid0) : countLiveSelem  (modSelem sid0 f0 l) + countLiveSelem  [e] = countLiveSelem  l + countLiveSelem  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z75 sid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [modSelem, countLiveSelem, w, hk]; try omega
    · have := i g; have c : ¬ (a0.sid = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [modSelem, countLiveSelem, c] at *; omega
theorem Z80  (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (e : BpfSelem) (hn : NoDupNat (l.map (·.sid))) (hm : e ∈ l) (hk : e.sid = sid0) : countLiveSelem  (modSelem sid0 f0 l) + countLiveSelem  [e] = countLiveSelem  l + countLiveSelem  [f0 e] := by
  rw [Z31] at hn; exact Z79 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z80 => countLiveSelem  (modSelem sid0 f0 l), e ∈ l
theorem Z81 (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (y : BpfSelem) (hn : NoDupNat (l.map (·.sid))) (h : y ∈ l) : (y ∈ modSelem sid0 f0 l ∧ y.sid ≠ sid0) ∨ (f0 y ∈ modSelem sid0 f0 l ∧ y.sid = sid0) := by
  rw [Z31] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z75 sid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.sid = sid0
      · exact Or.inr ⟨by simp [modSelem, c], c⟩
      · exact Or.inl ⟨by simp [modSelem, c], c⟩
    · by_cases c : a0.sid = sid0
      · have e : y.sid ≠ sid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [modSelem, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [modSelem, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [modSelem, c, q.1], q.2⟩
grind_pattern Z81 => modSelem sid0 f0 l, y ∈ l
theorem Z82 (sid0 : Nat) (f0 : BpfSelem → BpfSelem) (l : List BpfSelem) (e x : BpfSelem) (hf : ∀ y, (f0 y).sid = y.sid) (hn : NoDupNat (l.map (·.sid))) (hm : e ∈ l) (hk : e.sid = sid0) (h : x ∈ modSelem sid0 f0 l) : (x ∈ l ∧ x.sid ≠ sid0) ∨ x = f0 e := by
  have q := hn; rw [Z31] at q
  rcases Z76 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z52 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z82 => x ∈ modSelem sid0 f0 l, e ∈ l
theorem Z84 (oid0 : Nat) (l : List OwnerStorage) (e : OwnerStorage) (h : findOwner oid0 l = some e) : e ∈ l ∧ (e.oid == oid0) := by
  induction l generalizing e with
  | nil => simp [findOwner] at h
  | cons a0 t ih => first | grind [findOwner] | (simp only [findOwner] at h; (repeat' split at h) <;> grind)
grind_pattern Z84 => findOwner oid0 l, some e
theorem Z85 (oid0 : Nat) (l : List OwnerStorage) (e : OwnerStorage) (h : findOwner oid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findOwner] at h
  | cons a0 t ih => first | grind [findOwner] | (simp only [findOwner] at h; (repeat' split at h) <;> grind)
theorem Z86 (mid0 : Nat) (l : List SmapEntry) (e : SmapEntry) (h : findMap mid0 l = some e) : e ∈ l ∧ (e.mapId == mid0) := by
  induction l generalizing e with
  | nil => simp [findMap] at h
  | cons a0 t ih => first | grind [findMap] | (simp only [findMap] at h; (repeat' split at h) <;> grind)
grind_pattern Z86 => findMap mid0 l, some e
theorem Z87 (mid0 : Nat) (l : List SmapEntry) (e : SmapEntry) (h : findMap mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMap] at h
  | cons a0 t ih => first | grind [findMap] | (simp only [findMap] at h; (repeat' split at h) <;> grind)
theorem Z88 (oid0 mid0 : Nat) (l : List BpfSelem) (e : BpfSelem) (h : findLiveSelem oid0 mid0 l = some e) : e ∈ l ∧ (e.linkedOwner && e.oid == oid0 && e.mapId == mid0) := by
  induction l generalizing e with
  | nil => simp [findLiveSelem] at h
  | cons a0 t ih => first | grind [findLiveSelem] | (simp only [findLiveSelem] at h; (repeat' split at h) <;> grind)
grind_pattern Z88 => findLiveSelem oid0 mid0 l, some e
theorem Z89 (oid0 mid0 : Nat) (l : List BpfSelem) (e : BpfSelem) (h : findLiveSelem oid0 mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findLiveSelem] at h
  | cons a0 t ih => first | grind [findLiveSelem] | (simp only [findLiveSelem] at h; (repeat' split at h) <;> grind)
theorem Z90 (oid0 : Nat) (l : List BpfSelem) (e : BpfSelem) (h : e ∈ l) : sumOwnerCharged oid0 [e] ≤ sumOwnerCharged oid0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumOwnerCharged]; omega
                    · have := ih g; simp only [sumOwnerCharged] at *; omega
grind_pattern Z90 => sumOwnerCharged oid0 l, e ∈ l
theorem Z91  (l : List BpfSelem) (e : BpfSelem) (h : e ∈ l) : countLiveSelem  [e] ≤ countLiveSelem  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countLiveSelem]; omega
                    · have := ih g; simp only [countLiveSelem] at *; omega
grind_pattern Z91 => countLiveSelem  l, e ∈ l
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem fp (i : Nat) (l : List Nat) (h : NoDupNat l) (m : i ∈ l) : l.Perm (i :: l.filter (· != i)) := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    by_cases e : a = i
    · rw [List.filter_cons, if_neg (by simp [e]), List.filter_eq_self.2 (fun x k => by simp; intro q; exact h.1 (by rw [e, ← q]; exact k)), e]
    · rw [List.filter_cons, if_pos (by simp [e])]; rcases List.mem_cons.1 m with m | m
      · exact absurd m.symm e
      · exact ((ih h.2 m).cons a).trans (List.Perm.swap _ _ _)
def gS (i : Nat) : List BpfSelem → Option BpfSelem | [] => none | x :: t => if x.sid == i then some x else gS i t
def cn (g : BpfSelem → Nat) : List BpfSelem → Nat | [] => 0 | b :: r => g b + cn g r
theorem ku (i : Nat) (f : BpfSelem → BpfSelem) (l : List BpfSelem) (p : BpfSelem) (h : gS i l = some p) (n : NoDupNat (l.map (·.sid))) (hk : (f p).sid = p.sid) : (p ∈ l ∧ p.sid = i) ∧ (modSelem i f l).map (·.sid) = l.map (·.sid) ∧ (∀ x ∈ modSelem i f l, x = f p ∨ (x ∈ l ∧ x.sid ≠ i)) ∧ (∀ g : BpfSelem → Nat, cn g (modSelem i f l) + g p = cn g l + g (f p)) ∧ gS i (modSelem i f l) = some (f p) ∧ f p ∈ modSelem i f l ∧ ∀ y ∈ l, y.sid ≠ i → y ∈ modSelem i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [gS] at h; simp only [modSelem]; split at h
    · rename_i z; cases h; have z' : p.sid = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [gS]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.sid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [gS]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List BpfSelem) (h : NoDupNat (l.map (·.sid))) (d : BpfSelem) (m : d ∈ l) : gS d.sid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [gS]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def t_cn (g : OwnerStorage → Nat) : List OwnerStorage → Nat | [] => 0 | b :: r => g b + t_cn g r
theorem t_ku (i : Nat) (f : OwnerStorage → OwnerStorage) (l : List OwnerStorage) (p : OwnerStorage) (h : findOwner i l = some p) (n : NoDupNat (l.map (·.oid))) (hk : (f p).oid = p.oid) : (p ∈ l ∧ p.oid = i) ∧ (modOwner i f l).map (·.oid) = l.map (·.oid) ∧ (∀ x ∈ modOwner i f l, x = f p ∨ (x ∈ l ∧ x.oid ≠ i)) ∧ (∀ g : OwnerStorage → Nat, t_cn g (modOwner i f l) + g p = t_cn g l + g (f p)) ∧ findOwner i (modOwner i f l) = some (f p) ∧ f p ∈ modOwner i f l ∧ ∀ y ∈ l, y.oid ≠ i → y ∈ modOwner i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findOwner] at h; simp only [modOwner]; split at h
    · rename_i z; cases h; have z' : p.oid = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [t_cn]; omega, by simp only [findOwner]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.oid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [t_cn]; omega, by simp only [findOwner]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem t_gn (i : Nat) (l : List OwnerStorage) (h : findOwner i l = none) : ∀ r ∈ l, r.oid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findOwner] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem t_gk (i : Nat) (l : List OwnerStorage) (h : findOwner i l = none) : i ∉ l.map (·.oid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact t_gn i l h x m q
theorem t_mf (l : List OwnerStorage) (h : NoDupNat (l.map (·.oid))) (d : OwnerStorage) (m : d ∈ l) : findOwner d.oid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findOwner]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def v_cn (g : SmapEntry → Nat) : List SmapEntry → Nat | [] => 0 | b :: r => g b + v_cn g r
theorem v_ku (i : Nat) (f : SmapEntry → SmapEntry) (l : List SmapEntry) (p : SmapEntry) (h : findMap i l = some p) (n : NoDupNat (l.map (·.mapId))) (hk : (f p).mapId = p.mapId) : (p ∈ l ∧ p.mapId = i) ∧ (modMap i f l).map (·.mapId) = l.map (·.mapId) ∧ (∀ x ∈ modMap i f l, x = f p ∨ (x ∈ l ∧ x.mapId ≠ i)) ∧ (∀ g : SmapEntry → Nat, v_cn g (modMap i f l) + g p = v_cn g l + g (f p)) ∧ findMap i (modMap i f l) = some (f p) ∧ f p ∈ modMap i f l ∧ ∀ y ∈ l, y.mapId ≠ i → y ∈ modMap i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findMap] at h; simp only [modMap]; split at h
    · rename_i z; cases h; have z' : p.mapId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [v_cn]; omega, by simp only [findMap]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.mapId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [v_cn]; omega, by simp only [findMap]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem v_gn (i : Nat) (l : List SmapEntry) (h : findMap i l = none) : ∀ r ∈ l, r.mapId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findMap] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem v_gk (i : Nat) (l : List SmapEntry) (h : findMap i l = none) : i ∉ l.map (·.mapId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact v_gn i l h x m q
theorem v_mf (l : List SmapEntry) (h : NoDupNat (l.map (·.mapId))) (d : SmapEntry) (m : d ∈ l) : findMap d.mapId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findMap]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def I (i : Nat) (x : BpfSelem) : Nat := if x.linkedOwner && x.oid == i then 1 else 0
def C (i : Nat) (x : BpfSelem) : Nat := if x.linkedOwner && x.oid == i then x.chargedBytes else 0
def LV (x : BpfSelem) : Nat := if x.linkedOwner then 1 else 0
theorem s1 (i : Nat) (l : List BpfSelem) : sumOwnerCharged i l = cn (C i) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [sumOwnerCharged, cn, ih, C]
theorem s2 (l : List BpfSelem) : countLiveSelem l = cn LV l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [countLiveSelem, cn, ih, LV]
theorem fl (i j : Nat) (l : List BpfSelem) (p : BpfSelem) (h : findLiveSelem i j l = some p) : p ∈ l ∧ p.linkedOwner = true ∧ p.oid = i ∧ p.mapId = j := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [findLiveSelem] at h; split at h
                   · rename_i z; cases h; simp only [Bool.and_eq_true, beq_iff_eq] at z; exact ⟨by simp, z.1.1, z.1.2, z.2⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem fz (i j : Nat) (l : List BpfSelem) (h : findLiveSelem i j l = none) : ∀ x ∈ l, x.linkedOwner = true → x.oid = i → x.mapId = j → False := by
  induction l with
  | nil => intro x m; cases m
  | cons a t ih => simp only [findLiveSelem] at h; split at h
                   · cases h
                   · rename_i z; intro x m a1 a2 a3; rcases List.mem_cons.1 m with m | m
                     · rw [m] at a1 a2 a3; exact z (by simp [a1, a2, a3])
                     · exact ih h x m a1 a2 a3
theorem sf (l : List Nat) (p : Nat → Bool) (h : NoDupNat l) : NoDupNat (l.filter p) := ns _ _ h List.filter_sublist
def B (n : Nat) (O : List OwnerStorage) (M : List SmapEntry) (x : BpfSelem) : Prop := x.sid < n ∧ 1 ≤ x.chargedBytes ∧ x.linkedOwner = x.linkedMap ∧ x.rcuFreed = !x.linkedOwner ∧ (x.linkedOwner = true → (∃ o ∈ O, o.oid = x.oid ∧ x.sid ∈ o.selemIds) ∧ ∃ m ∈ M, m.mapId = x.mapId ∧ x.sid ∈ m.selemIds ∧ x.chargedBytes = m.elemSize)
def P (S : List BpfSelem) (o : OwnerStorage) : Prop := 1 ≤ o.memLimit ∧ o.memCharged ≤ o.memLimit ∧ o.memCharged = cn (C o.oid) S ∧ NoDupNat o.selemIds ∧ (∀ x ∈ o.selemIds, ∃ y ∈ S, y.sid = x ∧ y.linkedOwner = true ∧ y.oid = o.oid) ∧ o.selemIds.length = cn (I o.oid) S
def Q (S : List BpfSelem) (m : SmapEntry) : Prop := 1 ≤ m.elemSize ∧ NoDupNat m.selemIds ∧ ∀ x ∈ m.selemIds, ∃ y ∈ S, y.sid = x ∧ y.linkedOwner = true ∧ y.mapId = m.mapId
def U (S : List BpfSelem) : Prop := ∀ a ∈ S, ∀ b ∈ S, a.linkedOwner = true → b.linkedOwner = true → a.oid = b.oid → a.mapId = b.mapId → a.sid = b.sid
def K (s : LocalStorageState) : Prop := NoDupNat (s.owners.map (·.oid)) ∧ NoDupNat (s.maps.map (·.mapId)) ∧ NoDupNat (s.selems.map (·.sid)) ∧ (∀ x ∈ s.selems, B s.nextSid s.owners s.maps x) ∧ U s.selems ∧ (∀ o ∈ s.owners, P s.selems o) ∧ (∀ m ∈ s.maps, Q s.selems m) ∧ s.totalAllocated = cn LV s.selems + s.unlinkedCount
theorem eqs (S : List BpfSelem) (h : NoDupNat (S.map (·.sid))) (a b : BpfSelem) (ma : a ∈ S) (mb : b ∈ S) (q : a.sid = b.sid) : a = b := by
  have x := mf _ h a ma; have y := mf _ h b mb; rw [q, y] at x; cases x; rfl
theorem kv (s : LocalStorageState) (h : K s) : ValidLocalStorage s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, fun x m => ?_, h5, fun o m => ?_, fun o m => ⟨(h7 o m).1, (h7 o m).2.1⟩, by rw [s2]; exact h8⟩
  · obtain ⟨b1, b2, b3, b4, b5⟩ := h4 x m; refine ⟨b1, b2, b3, b4, b5, fun k => ⟨fun o mo j => ?_, fun o mo j => ?_⟩⟩
    · obtain ⟨y, y1, y2, y3, -⟩ := (h6 o mo).2.2.2.2.1 _ j; rw [eqs _ h3 y x y1 m y2, k] at y3; cases y3
    · obtain ⟨y, y1, y2, y3, -⟩ := (h7 o mo).2.2 _ j; rw [eqs _ h3 y x y1 m y2, k] at y3; cases y3
  · obtain ⟨b1, b2, b3, b4, -⟩ := h6 o m; exact ⟨b1, b2, by rw [s1]; exact b3, b4⟩
theorem ini : K initLocalStorage := ⟨trivial, trivial, trivial, fun x m => (by cases m), fun x m => (by cases m), fun x m => (by cases m), fun x m => (by cases m), rfl⟩
theorem oq (O : List OwnerStorage) (h : NoDupNat (O.map (·.oid))) (a b : OwnerStorage) (ma : a ∈ O) (mb : b ∈ O) (q : a.oid = b.oid) : a = b := by
  have x := t_mf _ h a ma; have y := t_mf _ h b mb; rw [q, y] at x; cases x; rfl
def kill (i : Nat) (x : BpfSelem) : BpfSelem := if x.linkedOwner && x.oid == i then { x with linkedOwner := false, linkedMap := false, rcuFreed := true } else x
theorem k0 (i : Nat) (x : BpfSelem) : (kill i x).sid = x.sid ∧ (kill i x).oid = x.oid ∧ (kill i x).mapId = x.mapId ∧ (kill i x).chargedBytes = x.chargedBytes := by
  unfold kill; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem k1 (i : Nat) (x : BpfSelem) (h : (kill i x).linkedOwner = true) : kill i x = x ∧ x.linkedOwner = true ∧ x.oid ≠ i := by
  unfold kill at h ⊢; split at h
  · cases h
  · rename_i z; rw [if_neg z]; exact ⟨rfl, h, fun q => z (by simp [h, q])⟩
theorem k2 (i : Nat) (x : BpfSelem) (n : x.oid ≠ i) : kill i x = x := by unfold kill; rw [if_neg (by simp [n])]
theorem k3 (i : Nat) (l : List BpfSelem) : cn (C i) (l.map (kill i)) = 0 ∧ cn (I i) (l.map (kill i)) = 0 ∧ cn LV l = cn LV (l.map (kill i)) + cn (I i) l ∧ ∀ j, j ≠ i → cn (C j) (l.map (kill i)) = cn (C j) l ∧ cn (I j) (l.map (kill i)) = cn (I j) l := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons a t ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih; simp only [List.map_cons, cn]; by_cases z : a.oid = i
    · by_cases y : a.linkedOwner = true
      · refine ⟨by simp [kill, C, y, z, i1], by simp [kill, I, y, z, i2], by simp [kill, I, LV, y, z] at i3 ⊢; omega, fun j n => ?_⟩
        rw [(i4 j n).1, (i4 j n).2]; simp [kill, C, I, y, z, Ne.symm n]
      · refine ⟨by simp [kill, C, y, i1], by simp [kill, I, y, i2], by simp [kill, I, LV, y] at i3 ⊢; omega, fun j n => ?_⟩
        rw [(i4 j n).1, (i4 j n).2]; simp [kill, y]
    · rw [k2 i a z]; refine ⟨by simp [C, z, i1], by simp [I, z, i2], by simp [I, z]; omega, fun j n => ?_⟩
      rw [(i4 j n).1, (i4 j n).2]; exact ⟨rfl, rfl⟩
theorem sk (s : LocalStorageState) (o : LocalStorageOp) (h : K s) : K (stepLocalStorage s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases o with
  | registerOwner i k l =>
    simp only [stepLocalStorage]; split
    · exact h
    · rename_i e; have ng := t_gk _ _ e
      have Z : ∀ x ∈ s.selems, C i x = 0 ∧ I i x = 0 := fun x m => by
        by_cases y : x.linkedOwner = true
        · obtain ⟨o, m1, q, -⟩ := ((h4 x m).2.2.2.2 y).1; have : x.oid ≠ i := fun j => ng (List.mem_map.2 ⟨o, m1, q.trans j⟩); simp [C, I, this]
        · simp [C, I, y]
      have ZZ : ∀ (g : BpfSelem → Nat) (l : List BpfSelem), (∀ x ∈ l, g x = 0) → cn g l = 0 := fun g l a => by
        induction l with
        | nil => rfl
        | cons b t ih => simp only [cn, a b (by simp), ih fun x m => a x (List.mem_cons_of_mem _ m)]
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 ng, h2, h3, fun x m => ?_, h5, fun x m => ?_, h7, h8⟩
      · obtain ⟨b1, b2, b3, b4, b5⟩ := h4 x m; exact ⟨b1, b2, b3, b4, fun y => ⟨let ⟨o, m1, q⟩ := (b5 y).1; ⟨o, List.mem_append_left _ m1, q⟩, (b5 y).2⟩⟩
      · rcases List.mem_append.1 m with m | m
        · exact h6 x m
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.le_max_left _ _, Nat.zero_le _, (ZZ _ _ fun x m => (Z x m).1).symm, trivial, fun x m => (by cases m), (ZZ _ _ fun x m => (Z x m).2).symm⟩
  | registerMap i z =>
    simp only [stepLocalStorage]; split
    · exact h
    · rename_i e; refine ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (v_gk _ _ e), h3, fun x m => ?_, h5, h6, fun x m => ?_, h8⟩
      · obtain ⟨b1, b2, b3, b4, b5⟩ := h4 x m; exact ⟨b1, b2, b3, b4, fun y => ⟨(b5 y).1, let ⟨o, m1, q⟩ := (b5 y).2; ⟨o, List.mem_append_left _ m1, q⟩⟩⟩
      · rcases List.mem_append.1 m with m | m
        · exact h7 x m
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.le_max_left _ _, trivial, fun x m => (by cases m)⟩
  | upsertSelem i j v =>
    simp only [stepLocalStorage]; split
    · rename_i o m e1 e2; split
      · rename_i p e; have p1 := (fl _ _ _ _ e).1
        obtain ⟨-, a2, a3, a4, -, a6, a7⟩ := ku p.sid (fun x => { x with val := v }) _ p (mf _ h3 p p1) h3 rfl
        have c1 : ∀ k, cn (C k) (modSelem p.sid (fun x => { x with val := v }) s.selems) = cn (C k) s.selems := fun k => Nat.add_right_cancel (a4 (C k))
        have c2 : ∀ k, cn (I k) (modSelem p.sid (fun x => { x with val := v }) s.selems) = cn (I k) s.selems := fun k => Nat.add_right_cancel (a4 (I k))
        have T : ∀ y ∈ s.selems, ∃ z ∈ modSelem p.sid (fun x => { x with val := v }) s.selems, z.sid = y.sid ∧ z.linkedOwner = y.linkedOwner ∧ z.oid = y.oid ∧ z.mapId = y.mapId := fun y m => by
          by_cases q : y.sid = p.sid
          · rw [eqs _ h3 y p m p1 q]; exact ⟨_, a6, rfl, rfl, rfl, rfl⟩
          · exact ⟨y, a7 y m q, rfl, rfl, rfl, rfl⟩
        have T' : ∀ z ∈ modSelem p.sid (fun x => { x with val := v }) s.selems, ∃ y ∈ s.selems, y.sid = z.sid ∧ y.linkedOwner = z.linkedOwner ∧ y.oid = z.oid ∧ y.mapId = z.mapId := fun z m => by
          rcases a3 z m with q | q
          · rw [q]; exact ⟨p, p1, rfl, rfl, rfl, rfl⟩
          · exact ⟨z, q.1, rfl, rfl, rfl, rfl⟩
        refine ⟨h1, h2, by rw [a2]; exact h3, fun x m => ?_, fun a ma b mb l1 l2 l3 l4 => ?_, fun x m => ?_, fun x m => ?_, h8.trans (congrArg (· + s.unlinkedCount) (Nat.add_right_cancel (a4 LV)).symm)⟩
        · rcases a3 x m with q | q
          · rw [q]; exact h4 p p1
          · exact h4 x q.1
        · obtain ⟨a', x1, x2, x3, x4, x5⟩ := T' a ma; obtain ⟨b', y1, y2, y3, y4, y5⟩ := T' b mb
          rw [← x2, ← y2]; exact h5 a' x1 b' y1 (x3.trans l1) (y3.trans l2) (x4.trans (l3.trans y4.symm)) (x5.trans (l4.trans y5.symm))
        · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h6 x m; refine ⟨b1, b2, by rw [c1]; exact b3, b4, fun k mk => ?_, by rw [c2]; exact b6⟩
          obtain ⟨y, y1, y2, y3, y4⟩ := b5 k mk; obtain ⟨z, z1, z2, z3, z4, -⟩ := T y y1; exact ⟨z, z1, z2.trans y2, z3.trans y3, z4.trans y4⟩
        · obtain ⟨b1, b2, b3⟩ := h7 x m; refine ⟨b1, b2, fun k mk => ?_⟩
          obtain ⟨y, y1, y2, y3, y4⟩ := b3 k mk; obtain ⟨z, z1, z2, z3, -, z4⟩ := T y y1; exact ⟨z, z1, z2.trans y2, z3.trans y3, z4.trans y4⟩
      · rename_i e; have fz := fz _ _ _ e; split
        · exact h
        · rename_i lim
          obtain ⟨⟨o1, o0⟩, o2, o3, -, -, o6, o7⟩ := t_ku i (fun x => { x with memCharged := x.memCharged + m.elemSize, selemIds := s.nextSid :: x.selemIds }) _ o e1 h1 rfl
          obtain ⟨⟨m1, m0⟩, m2, m3, -, -, m6, m7⟩ := v_ku j (fun x => { x with selemIds := s.nextSid :: x.selemIds }) _ m e2 h2 rfl
          have N : ∀ y ∈ s.selems, y.sid ≠ s.nextSid := fun y my q => by have := (h4 y my).1; omega
          refine ⟨by rw [o2]; exact h1, by rw [m2]; exact h2, ⟨fun k => (by obtain ⟨y, y1, y2⟩ := List.mem_map.1 k; exact N y y1 y2), h3⟩, fun x mx => ?_, fun a ma b mb l1 l2 l3 l4 => ?_, fun x mx => ?_, fun x mx => ?_, ?_⟩
          · rcases List.mem_cons.1 mx with q | q
            · rw [q]; exact ⟨Nat.lt_succ_self _, (h7 m m1).1, rfl, rfl, fun _ => ⟨⟨_, o6, o0, by simp⟩, ⟨_, m6, m0, by simp, rfl⟩⟩⟩
            · obtain ⟨b1, b2, b3, b4, b5⟩ := h4 x q; refine ⟨Nat.lt_succ_of_lt b1, b2, b3, b4, fun y => ⟨?_, ?_⟩⟩
              · obtain ⟨u, u1, u2, u3⟩ := (b5 y).1; by_cases z : u.oid = i
                · have := oq _ h1 u o u1 o1 (z.trans o0.symm); rw [this] at u2 u3; exact ⟨_, o6, u2, List.mem_cons_of_mem _ u3⟩
                · exact ⟨u, o7 u u1 z, u2, u3⟩
              · obtain ⟨u, u1, u2, u3, u4⟩ := (b5 y).2; by_cases z : u.mapId = j
                · have w := v_mf _ h2 u u1; rw [z, e2] at w; cases w; exact ⟨_, m6, u2, List.mem_cons_of_mem _ u3, u4⟩
                · exact ⟨u, m7 u u1 z, u2, u3, u4⟩
          · rcases List.mem_cons.1 ma with qa | qa <;> rcases List.mem_cons.1 mb with qb | qb
            · rw [qa, qb]
            · rw [qa] at l3 l4; exact (fz b qb l2 l3.symm l4.symm).elim
            · rw [qb] at l3 l4; exact (fz a qa l1 l3 l4).elim
            · exact h5 a qa b qb l1 l2 l3 l4
          · rcases o3 x mx with q | ⟨q, n⟩
            · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h6 o o1; rw [q]; refine ⟨b1, by (try dsimp only); omega, ?_, ⟨fun k => (by obtain ⟨y, y1, y2, -⟩ := b5 _ k; exact N y y1 y2), b4⟩, fun k mk => ?_, ?_⟩
              · rw [o0] at b3; simp [cn, C, o0]; omega
              · rcases List.mem_cons.1 mk with r | r
                · exact ⟨_, List.mem_cons_self, r.symm, rfl, o0.symm⟩
                · obtain ⟨y, y1, y2⟩ := b5 k r; exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩
              · rw [o0] at b6; simp [cn, I, o0]; omega
            · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h6 x q; refine ⟨b1, b2, ?_, b4, fun k mk => ?_, ?_⟩
              · simp only [cn]; rw [← b3]; simp [C, Ne.symm n]
              · obtain ⟨y, y1, y2⟩ := b5 k mk; exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩
              · simp only [cn]; rw [← b6]; simp [I, Ne.symm n]
          · rcases m3 x mx with q | ⟨q, n⟩
            · obtain ⟨b1, b4, b5⟩ := h7 m m1; rw [q]; refine ⟨b1, ⟨fun k => (by obtain ⟨y, y1, y2, -⟩ := b5 _ k; exact N y y1 y2), b4⟩, fun k mk => ?_⟩
              rcases List.mem_cons.1 mk with r | r
              · exact ⟨_, List.mem_cons_self, r.symm, rfl, m0.symm⟩
              · obtain ⟨y, y1, y2⟩ := b5 k r; exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩
            · obtain ⟨b1, b4, b5⟩ := h7 x q; refine ⟨b1, b4, fun k mk => ?_⟩
              obtain ⟨y, y1, y2⟩ := b5 k mk; exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩
          · simp [cn, LV]; omega
    · exact h
  | unlinkSelem i j =>
    simp only [stepLocalStorage]; split
    · exact h
    · rename_i p e; obtain ⟨p1, p2, p3, p4⟩ := fl _ _ _ _ e
      obtain ⟨⟨o, o1, oa, ob⟩, ⟨m, m1, ma, mb, mc⟩⟩ := (h4 p p1).2.2.2.2 p2
      have e1 := t_mf _ h1 o o1; rw [oa, p3] at e1; have e2 := v_mf _ h2 m m1; rw [ma, p4] at e2
      obtain ⟨⟨-, o0⟩, o2, o3, -, -, o6, o7⟩ := t_ku i (fun x => { x with memCharged := x.memCharged - p.chargedBytes, selemIds := x.selemIds.filter (· != p.sid) }) _ o e1 h1 rfl
      obtain ⟨⟨-, m0⟩, m2, m3, -, -, m6, m7⟩ := v_ku j (fun x => { x with selemIds := x.selemIds.filter (· != p.sid) }) _ m e2 h2 rfl
      obtain ⟨-, a2, a3, a4, -, a6, a7⟩ := ku p.sid (fun x => { x with linkedOwner := false, linkedMap := false, rcuFreed := true }) _ p (mf _ h3 p p1) h3 rfl
      have L : ∀ z ∈ modSelem p.sid (fun x => { x with linkedOwner := false, linkedMap := false, rcuFreed := true }) s.selems, z.linkedOwner = true → z ∈ s.selems ∧ z.sid ≠ p.sid := fun z mz k => by
        rcases a3 z mz with q | q
        · rw [q] at k; cases k
        · exact q
      have FF : ∀ (l : List Nat) k, k ∈ l.filter (· != p.sid) → k ∈ l ∧ k ≠ p.sid := fun l k q => by simpa using q
      have FG : ∀ (l : List Nat) k, k ∈ l → k ≠ p.sid → k ∈ l.filter (· != p.sid) := fun l k q r => by simpa using ⟨q, r⟩
      refine ⟨by rw [o2]; exact h1, by rw [m2]; exact h2, by rw [a2]; exact h3, fun x mx => ?_, fun a ma b mb l1 l2 => h5 a (L a ma l1).1 b (L b mb l2).1 l1 l2, fun x mx => ?_, fun x mx => ?_, ?_⟩
      · rcases a3 x mx with q | ⟨q, n⟩
        · rw [q]; exact ⟨(h4 p p1).1, (h4 p p1).2.1, rfl, rfl, fun k => (by cases k)⟩
        · obtain ⟨b1, b2, b3, b4, b5⟩ := h4 x q; refine ⟨b1, b2, b3, b4, fun y => ⟨?_, ?_⟩⟩
          · obtain ⟨u, u1, u2, u3⟩ := (b5 y).1; by_cases z : u.oid = i
            · have := oq _ h1 u o u1 o1 (z.trans o0.symm); rw [this] at u2 u3; exact ⟨_, o6, u2, FG _ _ u3 n⟩
            · exact ⟨u, o7 u u1 z, u2, u3⟩
          · obtain ⟨u, u1, u2, u3, u4⟩ := (b5 y).2; by_cases z : u.mapId = j
            · have w := v_mf _ h2 u u1; rw [z, e2] at w; cases w; exact ⟨_, m6, u2, FG _ _ u3 n, u4⟩
            · exact ⟨u, m7 u u1 z, u2, u3, u4⟩
      · rcases o3 x mx with q | ⟨q, n⟩
        · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h6 o o1; rw [q]; refine ⟨b1, by (try dsimp only); omega, ?_, sf _ _ b4, fun k mk => ?_, ?_⟩
          · have w := a4 (C o.oid); simp [C, p2, p3, o0] at w; rw [o0] at b3; simp only [o0]; omega
          · obtain ⟨r1, r2⟩ := FF _ _ mk; obtain ⟨y, y1, y2, y3⟩ := b5 k r1; exact ⟨y, a7 y y1 (by rw [y2]; exact r2), y2, y3⟩
          · have w := a4 (I o.oid); simp [I, p2, p3, o0] at w; have w2 := (fp p.sid _ b4 ob).length_eq; rw [List.length_cons] at w2; rw [o0] at b6; simp only [o0]; omega
        · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h6 x q; have np : p.oid ≠ x.oid := by rw [p3]; exact Ne.symm n
          have w1 := a4 (C x.oid); have w2 := a4 (I x.oid); simp [C, np] at w1; simp [I, np] at w2
          refine ⟨b1, b2, by rw [b3]; exact w1.symm, b4, fun k mk => ?_, by rw [b6]; exact w2.symm⟩
          obtain ⟨y, y1, y2, y3, y4⟩ := b5 k mk; exact ⟨y, a7 y y1 fun r => np (by rw [← y4, eqs _ h3 y p y1 p1 r]), y2, y3, y4⟩
      · rcases m3 x mx with q | ⟨q, n⟩
        · obtain ⟨b1, b4, b5⟩ := h7 m m1; rw [q]; refine ⟨b1, sf _ _ b4, fun k mk => ?_⟩
          obtain ⟨r1, r2⟩ := FF _ _ mk; obtain ⟨y, y1, y2, y3⟩ := b5 k r1; exact ⟨y, a7 y y1 (by rw [y2]; exact r2), y2, y3⟩
        · obtain ⟨b1, b4, b5⟩ := h7 x q; refine ⟨b1, b4, fun k mk => ?_⟩
          obtain ⟨y, y1, y2, y3, y4⟩ := b5 k mk; exact ⟨y, a7 y y1 fun r => n (by rw [← y4, eqs _ h3 y p y1 p1 r]; exact p4), y2, y3, y4⟩
      · have w := a4 LV; simp [LV, p2] at w; (try dsimp only); omega
  | destroyOwner i =>
    simp only [stepLocalStorage]; split
    · exact h
    · rename_i o e
      obtain ⟨⟨o1, o0⟩, o2, o3, -, -, o6, o7⟩ := t_ku i (fun x => { x with memCharged := 0, selemIds := [] }) _ o e h1 rfl
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h6 o o1; obtain ⟨c1, c2, c3, c4⟩ := k3 i s.selems
      have E : (s.selems.map fun x => if x.linkedOwner && x.oid == i then { x with linkedOwner := false, linkedMap := false, rcuFreed := true } else x) = s.selems.map (kill i) := rfl
      have G : ∀ y ∈ s.selems, y.oid ≠ i → y ∈ s.selems.map (kill i) := fun y m n => List.mem_map.2 ⟨y, m, k2 i y n⟩
      have D : ∀ y ∈ s.selems, y.linkedOwner = true → (y.oid = i ↔ y.sid ∈ o.selemIds) := fun y m l => ⟨fun q => by
        obtain ⟨u, u1, u2, u3⟩ := ((h4 y m).2.2.2.2 l).1; rw [oq _ h1 u o u1 o1 (u2.trans (q.trans o0.symm))] at u3; exact u3, fun q => by
        obtain ⟨z, z1, z2, z3, z4⟩ := b5 _ q; rw [← eqs _ h3 z y z1 m z2, z4, o0]⟩
      have FG : ∀ (l : List Nat) k, k ∈ l.filter (fun x => !o.selemIds.contains x) ↔ k ∈ l ∧ k ∉ o.selemIds := fun l k => by simp
      rw [E]; refine ⟨by rw [o2]; exact h1, by (try dsimp only); rw [List.map_map]; exact h2, by (try dsimp only); rw [List.map_map]; exact (List.map_congr_left fun x _ => (k0 i x).1) ▸ h3, fun x mx => ?_, fun a ma b mb l1 l2 => ?_, fun x mx => ?_, fun x mx => ?_, ?_⟩
      · obtain ⟨y, my, q⟩ := List.mem_map.1 mx; obtain ⟨d1, d2, d3, d4, d5⟩ := h4 y my; rw [← q]; by_cases l : (kill i y).linkedOwner = true
        · obtain ⟨l1, l2, l3⟩ := k1 i y l; rw [l1]; refine ⟨d1, d2, d3, d4, fun _ => ⟨?_, ?_⟩⟩
          · obtain ⟨u, u1, u2, u3⟩ := (d5 l2).1; exact ⟨u, o7 u u1 (by rw [u2]; exact l3), u2, u3⟩
          · obtain ⟨u, u1, u2, u3, u4⟩ := (d5 l2).2; exact ⟨_, List.mem_map.2 ⟨u, u1, rfl⟩, u2, (FG _ _).2 ⟨u3, fun r => l3 ((D y my l2).2 r)⟩, u4⟩
        · refine ⟨by rw [(k0 i y).1]; exact d1, by rw [(k0 i y).2.2.2]; exact d2, ?_, ?_, fun r => absurd r l⟩
          · unfold kill; split
            · rfl
            · exact d3
          · unfold kill; split
            · rfl
            · exact d4
      · obtain ⟨y, my, q⟩ := List.mem_map.1 ma; obtain ⟨z, mz, r⟩ := List.mem_map.1 mb; rw [← q] at l1 ⊢; rw [← r] at l2 ⊢
        obtain ⟨u1, u2, u3⟩ := k1 i y l1; obtain ⟨v1, v2, v3⟩ := k1 i z l2; rw [u1, v1]; exact h5 y my z mz u2 v2
      · rcases o3 x mx with q | ⟨q, n⟩
        · rw [q]; exact ⟨b1, Nat.zero_le _, by (try dsimp only); rw [o0]; exact c1.symm, trivial, fun k mk => (by cases mk), by (try dsimp only); rw [o0]; exact c2.symm⟩
        · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h6 x q; refine ⟨d1, d2, by rw [(c4 _ n).1]; exact d3, d4, fun k mk => ?_, by rw [(c4 _ n).2]; exact d6⟩
          obtain ⟨y, y1, y2, y3, y4⟩ := d5 k mk; exact ⟨y, G y y1 (by rw [y4]; exact n), y2, y3, y4⟩
      · obtain ⟨u, mu, q⟩ := List.mem_map.1 mx; obtain ⟨d1, d2, d3⟩ := h7 u mu; rw [← q]; refine ⟨d1, sf _ _ d2, fun k mk => ?_⟩
        obtain ⟨r1, r2⟩ := (FG _ _).1 mk; obtain ⟨y, y1, y2, y3, y4⟩ := d3 k r1; exact ⟨y, G y y1 fun j => r2 (by rw [← y2]; exact (D y y1 y3).1 j), y2, y3, y4⟩
      · (try dsimp only); rw [b6, o0]; omega
theorem V (l : List LocalStorageOp) (s : LocalStorageState) (h : K s) : ValidLocalStorage (runLocalStorage s l) := by
  induction l generalizing s with
  | nil => exact kv _ h
  | cons o t ih => exact ih _ (sk s o h)
theorem fn (i j : Nat) (l : List BpfSelem) (h : ∀ x ∈ l, x.linkedOwner = true → x.oid = i → x.mapId = j → False) : findLiveSelem i j l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [findLiveSelem]; split
                   · rename_i z; simp only [Bool.and_eq_true, beq_iff_eq] at z; exact (h a (by simp) z.1.1 z.1.2 z.2).elim
                   · exact ih fun x m => h x (List.mem_cons_of_mem _ m)
theorem c5 (s : LocalStorageState) (i j : Nat) (p : BpfSelem) (h : ValidLocalStorage s) (e : findLiveSelem i j s.selems = some p) : findLiveSelem i j (stepLocalStorage s (.unlinkSelem i j)).selems = none := by
  obtain ⟨p1, p2, p3, p4⟩ := fl _ _ _ _ e; have h3 := h.2.2.1; have h5 := h.2.2.2.2.1
  simp only [stepLocalStorage, e]; refine fn _ _ _ fun x m l1 l2 l3 => ?_
  rcases (ku p.sid (fun x => { x with linkedOwner := false, linkedMap := false, rcuFreed := true }) _ p (mf _ h3 p p1) h3 rfl).2.2.1 x m with q | q
  · rw [q] at l1; cases l1
  · exact q.2 (h5 x q.1 p p1 l1 p2 (l2.trans p3.symm) (l3.trans p4.symm))



theorem Z92 (ops : List LocalStorageOp) (s : LocalStorageState) (h : ValidLocalStorage s) (hf : False) : ValidLocalStorage (runLocalStorage s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z92)); apply And.intro) | intro _)
  · exact V _ _ ini
  · (simp_all [NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, lsWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]; done)
  · (simp_all [NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, lsWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]; done)
  · (simp_all [NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, lsWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]; done)
  · (simp_all [NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, lsWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]; done)
  · rename_i h e; exact c5 _ _ _ _ h e
  · (simp_all [NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, initLocalStorage, stepLocalStorage, runLocalStorage, ValidLocalStorage, lsWitness, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]; done)
  · grind [ValidLocalStorage, stepLocalStorage, NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]
  · grind [ValidLocalStorage, stepLocalStorage, NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]
  · grind [ValidLocalStorage, stepLocalStorage, NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]
  · grind [ValidLocalStorage, stepLocalStorage, NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]
  · grind [ValidLocalStorage, stepLocalStorage, NoDupNat, findOwner, modOwner, findMap, modMap, findLiveSelem, modSelem, sumOwnerCharged, countLiveSelem, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z61, Z62, Z69, Z70, Z85, Z87, Z89]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
