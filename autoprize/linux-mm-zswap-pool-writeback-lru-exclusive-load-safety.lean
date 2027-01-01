/-
  AutoPrize (autoprize.org), problem linux-mm-zswap-pool-writeback-lru-exclusive-load-safety
  Accepted 2026-12-31, proof id 60769, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List ZswapEntry) (e : ZswapEntry) (h : findZswap k l = some e) : e ∈ l ∧ e.swpOffset = k := by
  induction l <;> first | grind [findZswap] | grind (splits := 20) [findZswap, Option.isSome]
theorem Z1 (k : Nat) (l : List ZswapEntry) (h : findZswap k l = none) : ∀ e ∈ l, e.swpOffset ≠ k := by
  induction l <;> first | grind [findZswap] | grind (splits := 20) [findZswap, Option.isSome]
theorem Z2 (k : Nat) (l : List ZswapEntry) (h : (findZswap k l).isSome = false) : findZswap k l = none := by
  induction l <;> first | grind [findZswap, Option.isSome] | grind (splits := 20) [findZswap, Option.isSome, Option.isSome]
theorem Z3 (l : List ZswapEntry) (e : ZswapEntry) (hn : NoDupZswap l) (h : e ∈ l) : findZswap e.swpOffset l = some e := by
  induction l <;> first | grind [findZswap, NoDupZswap] | grind (splits := 20) [findZswap, NoDupZswap, Option.isSome]
theorem Z4 (k : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (x : ZswapEntry) (h : x ∈ updZswap k fn l) : x ∈ l ∨ ∃ e, findZswap k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findZswap, updZswap] | grind (splits := 20) [findZswap, updZswap, Option.isSome]
theorem Z5 (k : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf : ∀ e, (fn e).swpOffset = e.swpOffset) : findZswap k (updZswap k fn l) = (findZswap k l).map fn := by
  induction l <;> first | grind [findZswap, updZswap] | grind (splits := 20) [findZswap, updZswap, Option.isSome]
theorem Z6 (k j : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf : ∀ e, (fn e).swpOffset = e.swpOffset) (h : j ≠ k) : findZswap j (updZswap k fn l) = findZswap j l := by
  induction l <;> first | grind [findZswap, updZswap] | grind (splits := 20) [findZswap, updZswap, Option.isSome]
theorem Z7 (k : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (x : ZswapEntry) (hf : ∀ e, (fn e).swpOffset = e.swpOffset) (hn : NoDupZswap l) (h : x ∈ updZswap k fn l) : (x ∈ l ∧ x.swpOffset ≠ k) ∨ ∃ e, findZswap k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findZswap, updZswap, NoDupZswap, Z4, Z0] | grind (splits := 20) [findZswap, updZswap, NoDupZswap, Z4, Z0, Option.isSome]
theorem Z8 (k : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (h : findZswap k l = some e) : sumZswapPool (updZswap k fn l) + ((if e.loc == .inZswap then e.compPages else 0)) = sumZswapPool l + ((if (fn e).loc == .inZswap then (fn e).compPages else 0)) := by
  induction l <;> first | grind [findZswap, updZswap, sumZswapPool] | grind (splits := 20) [findZswap, updZswap, sumZswapPool, Option.isSome]
theorem Z9 (k : Nat) (l : List ZswapEntry) (e : ZswapEntry) (h : findZswap k l = some e) : ((if e.loc == .inZswap then e.compPages else 0)) ≤ sumZswapPool l := by
  induction l <;> first | grind [findZswap, sumZswapPool] | grind (splits := 20) [findZswap, sumZswapPool, Option.isSome]
theorem Z10 (k : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) : (updZswap k fn l).length = l.length := by
  induction l <;> first | grind [updZswap] | grind (splits := 20) [updZswap, Option.isSome]
theorem Z11 (k : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf : ∀ e, (fn e).swpOffset = e.swpOffset) (h : NoDupZswap l) : NoDupZswap (updZswap k fn l) := by
  induction l <;> first | grind [updZswap, NoDupZswap, Z0, Z4] | grind (splits := 20) [updZswap, NoDupZswap, Z0, Z4, Option.isSome]
theorem Z12 (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ remNat k l) : x ∈ l := by
  induction l <;> first | grind [remNat] | grind (splits := 20) [remNat, Option.isSome]
theorem Z13 (k : Nat) (l : List Nat) (h : k ∈ l) : (remNat k l).length + 1 = l.length := by
  induction l <;> first | grind [remNat] | grind (splits := 20) [remNat, Option.isSome]
theorem Z14 (k : Nat) (l : List Nat) (h : k ∉ l) : remNat k l = l := by
  induction l <;> first | grind [remNat] | grind (splits := 20) [remNat, Option.isSome]
theorem Z15 (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ remNat k l := by
  induction l <;> first | grind [remNat] | grind (splits := 20) [remNat, Option.isSome]
theorem Z16 (k : Nat) (l : List Nat) (h : NoDupLru l) : NoDupLru (remNat k l) := by
  induction l <;> first | grind [remNat, NoDupLru, Z12] | grind (splits := 20) [remNat, NoDupLru, Z12, Option.isSome]
theorem Z17 (k : Nat) (l : List Nat) (h : NoDupLru l) : k ∉ remNat k l := by
  induction l <;> first | grind [remNat, NoDupLru, Z12] | grind (splits := 20) [remNat, NoDupLru, Z12, Option.isSome]
theorem Z18 (l m : List ZswapEntry) : sumZswapPool (l ++ m) = sumZswapPool l + sumZswapPool m := by
  induction l <;> first | grind [sumZswapPool] | grind (splits := 20) [sumZswapPool, Option.isSome]
theorem Z19 (l : List ZswapEntry) (a : ZswapEntry) (h : NoDupZswap l) (h2 : ∀ x ∈ l, x.swpOffset ≠ a.swpOffset) : NoDupZswap (l ++ [a]) := by
  induction l <;> first | grind [NoDupZswap] | grind (splits := 20) [NoDupZswap, Option.isSome]
theorem Z20 (l : List Nat) (a : Nat) (h : NoDupLru l) (h2 : a ∉ l) : NoDupLru (l ++ [a]) := by
  induction l <;> first | grind [NoDupLru] | grind (splits := 20) [NoDupLru, Option.isSome]
theorem Z21 (l : List Nat) (m : List Nat) (h : NoDupLru (l ++ m)) : NoDupLru l := by
  induction l <;> first | grind [NoDupLru] | grind (splits := 20) [NoDupLru, Option.isSome]
theorem Z22 (l m : List ZswapEntry) : NoDupZswap (l ++ m) ↔ NoDupZswap l ∧ NoDupZswap m ∧ ∀ x ∈ l, ∀ y ∈ m, x.swpOffset ≠ y.swpOffset := by
  induction l <;> first | grind [NoDupZswap] | grind (splits := 20) [NoDupZswap, Option.isSome]
theorem Z23 (l m : List Nat) : NoDupLru (l ++ m) ↔ NoDupLru l ∧ NoDupLru m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupLru] | grind (splits := 20) [NoDupLru, Option.isSome]
theorem Z24 (off : Nat) (l : List ZswapEntry) (x : ZswapEntry) (h : findZswap off l = some x) : x ∈ l ∧ (x.swpOffset == off) := by
  induction l <;> first | grind [findZswap] | grind (splits := 20) [findZswap, Option.isSome]
theorem Z25 (off : Nat) (l : List ZswapEntry) (h : findZswap off l = none) : ∀ x ∈ l, ¬(x.swpOffset == off) := by
  induction l <;> first | grind [findZswap] | grind (splits := 20) [findZswap, Option.isSome]
theorem Z26  (l m : List ZswapEntry) : sumZswapPool  (l ++ m) = sumZswapPool  l + sumZswapPool  m := by
  induction l <;> first | grind [sumZswapPool] | grind (splits := 20) [sumZswapPool, Option.isSome]
theorem Z27 (loc : ZswapLoc) (l m : List ZswapEntry) : countZswapLoc loc (l ++ m) = countZswapLoc loc l + countZswapLoc loc m := by
  induction l <;> first | grind [countZswapLoc] | grind (splits := 20) [countZswapLoc, Option.isSome]
theorem Z28 (loc : ZswapLoc) (k : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (h : findZswap k l = some e) : countZswapLoc loc (updZswap k fn l) + ((if e.loc == loc then 1 else 0)) = countZswapLoc loc l + ((if (fn e).loc == loc then 1 else 0)) := by
  induction l <;> first | grind [findZswap, updZswap, countZswapLoc] | grind (splits := 20) [findZswap, updZswap, countZswapLoc, Option.isSome]
theorem Z29 (loc : ZswapLoc) (k : Nat) (l : List ZswapEntry) (e : ZswapEntry) (h : findZswap k l = some e) : ((if e.loc == loc then 1 else 0)) ≤ countZswapLoc loc l := by
  induction l <;> first | grind [findZswap, countZswapLoc] | grind (splits := 20) [findZswap, countZswapLoc, Option.isSome]
theorem Z30 (l : List ZswapEntry) : (NoDupZswap l) ↔ (l.map (·.swpOffset)).Nodup := by
  induction l with
  | nil => simp [NoDupZswap]
  | cons a0 t ih => simp only [NoDupZswap, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z31 (l : List Nat) : (NoDupLru l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupLru]
  | cons a0 t ih => first | (simp only [NoDupLru, List.nodup_cons, ih]; done) | grind [NoDupLru, List.nodup_cons]
theorem Z32 (a : ZswapEntry) (l : List ZswapEntry) (h : NoDupZswap l) (h2 : ∀ x ∈ l, x.swpOffset ≠ a.swpOffset) : NoDupZswap (l ++ [a]) := by
  rw [Z30] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z33 (off : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf_fn : ∀ x, (fn x).swpOffset = x.swpOffset) : ((updZswap off fn l).map (·.swpOffset)).Sublist (l.map (·.swpOffset)) := by
  induction l with
  | nil => simp [updZswap]
  | cons a0 t ih =>
    simp only [updZswap, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z34 (off : Nat) (fn : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf_fn : ∀ x, (fn x).swpOffset = x.swpOffset) (h : NoDupZswap l) : NoDupZswap (updZswap off fn l) := by
  rw [Z30] at h ⊢; exact h.sublist (Z33 off fn l hf_fn)
theorem Z35  (k0 : Nat) (l0 : List ZswapEntry) (e0 : ZswapEntry) (h : findZswap k0 l0 = some e0) : (if e0.loc == .inZswap then e0.compPages else 0) ≤ sumZswapPool l0 := by
  induction l0 with
  | nil => simp [findZswap] at h
  | cons a0 t0 ih =>
    simp only [findZswap] at h; split at h
    · cases h; simp only [sumZswapPool]; omega
    · have := ih h; simp only [sumZswapPool]; omega
theorem Z36 (loc : ZswapLoc) (k0 : Nat) (l0 : List ZswapEntry) (e0 : ZswapEntry) (h : findZswap k0 l0 = some e0) : (if e0.loc == loc then 1 else 0) ≤ countZswapLoc loc l0 := by
  induction l0 with
  | nil => simp [findZswap] at h
  | cons a0 t0 ih =>
    simp only [findZswap] at h; split at h
    · cases h; simp only [countZswapLoc]; omega
    · have := ih h; simp only [countZswapLoc]; omega
theorem Z37 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z38 (l : List ZswapEntry) (hn : NoDupZswap l) (x y : ZswapEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.swpOffset = y.swpOffset) : x = y := by
  rw [Z30] at hn; exact Z37 _ l hn x y hx hy e
theorem Z39 (l : List ZswapEntry) (hn : NoDupLru (l.map (·.swpOffset))) (x y : ZswapEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.swpOffset = y.swpOffset) : x = y := by
  rw [Z31] at hn; exact Z37 _ l hn x y hx hy e
theorem Z40 (l : List ZswapEntry) (a : ZswapEntry) (hn : NoDupLru (l.map (·.swpOffset))) (h : ∀ y ∈ l, y.swpOffset ≠ a.swpOffset) : NoDupLru ((l ++ [a]).map (·.swpOffset)) := by
  rw [Z31] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem Z41 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (x : ZswapEntry) (h : x ∈ updZswap off0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.swpOffset = off0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updZswap] at h
  | cons a0 t ih => simp only [updZswap] at h; grind
theorem Z42 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (h : ∀ y ∈ l, y.swpOffset ≠ off0) : updZswap off0 fn0 l = l := by
  induction l with
  | nil => simp [updZswap]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updZswap, *]
theorem Z43 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf : ∀ y, (fn0 y).swpOffset = y.swpOffset) (hn : (l.map (·.swpOffset)).Nodup) (x : ZswapEntry) (h : x ∈ updZswap off0 fn0 l) : (x ∈ l ∧ x.swpOffset ≠ off0) ∨ ∃ y ∈ l, y.swpOffset = off0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updZswap] at h
  | cons a0 t ih => have hz := Z42 off0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updZswap] at h; grind
theorem Z44  (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (hn : (l.map (·.swpOffset)).Nodup) (hm : e ∈ l) (hk : e.swpOffset = off0) : sumZswapPool  (updZswap off0 fn0 l) + sumZswapPool  [e] = sumZswapPool  l + sumZswapPool  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z42 off0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updZswap, sumZswapPool, w, hk]; try omega
    · have := i g; have c : ¬ (a0.swpOffset = off0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updZswap, sumZswapPool, c] at *; omega
theorem Z45  (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (hn : NoDupZswap l) (hm : e ∈ l) (hk : e.swpOffset = off0) : sumZswapPool  (updZswap off0 fn0 l) + sumZswapPool  [e] = sumZswapPool  l + sumZswapPool  [fn0 e] := by
  rw [Z30] at hn; exact Z44 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z45 => sumZswapPool  (updZswap off0 fn0 l), e ∈ l
theorem Z46  (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (hn : NoDupLru (l.map (·.swpOffset))) (hm : e ∈ l) (hk : e.swpOffset = off0) : sumZswapPool  (updZswap off0 fn0 l) + sumZswapPool  [e] = sumZswapPool  l + sumZswapPool  [fn0 e] := by
  rw [Z31] at hn; exact Z44 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z46 => sumZswapPool  (updZswap off0 fn0 l), e ∈ l
theorem Z47 (loc0 : ZswapLoc) (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (hn : (l.map (·.swpOffset)).Nodup) (hm : e ∈ l) (hk : e.swpOffset = off0) : countZswapLoc loc0 (updZswap off0 fn0 l) + countZswapLoc loc0 [e] = countZswapLoc loc0 l + countZswapLoc loc0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z42 off0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updZswap, countZswapLoc, w, hk]; try omega
    · have := i g; have c : ¬ (a0.swpOffset = off0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updZswap, countZswapLoc, c] at *; omega
theorem Z48 (loc0 : ZswapLoc) (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (hn : NoDupZswap l) (hm : e ∈ l) (hk : e.swpOffset = off0) : countZswapLoc loc0 (updZswap off0 fn0 l) + countZswapLoc loc0 [e] = countZswapLoc loc0 l + countZswapLoc loc0 [fn0 e] := by
  rw [Z30] at hn; exact Z47 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z48 => countZswapLoc loc0 (updZswap off0 fn0 l), e ∈ l
theorem Z49 (loc0 : ZswapLoc) (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e : ZswapEntry) (hn : NoDupLru (l.map (·.swpOffset))) (hm : e ∈ l) (hk : e.swpOffset = off0) : countZswapLoc loc0 (updZswap off0 fn0 l) + countZswapLoc loc0 [e] = countZswapLoc loc0 l + countZswapLoc loc0 [fn0 e] := by
  rw [Z31] at hn; exact Z47 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z49 => countZswapLoc loc0 (updZswap off0 fn0 l), e ∈ l
theorem Z50 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf : ∀ y, (fn0 y).swpOffset = y.swpOffset) : findZswap off0 (updZswap off0 fn0 l) = (findZswap off0 l).map fn0 := by
  induction l with
  | nil => simp [updZswap, findZswap]
  | cons a0 t ih => by_cases c : a0.swpOffset = off0 <;> simp [updZswap, findZswap, c, hf, ih]
theorem Z51 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (j : Nat) (hf : ∀ y, (fn0 y).swpOffset = y.swpOffset) (hj : j ≠ off0) : findZswap j (updZswap off0 fn0 l) = findZswap j l := by
  induction l with
  | nil => simp [updZswap, findZswap]
  | cons a0 t ih => by_cases c : a0.swpOffset = off0 <;> by_cases c2 : a0.swpOffset = j <;> first | (simp [updZswap, findZswap, c, c2, hf, ih]; done) | (simp [updZswap, findZswap, c, c2, hf, ih] <;> simp_all; done) | grind [updZswap, findZswap]
theorem Z52 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (y : ZswapEntry) (hn : NoDupZswap l) (h : y ∈ l) : (y ∈ updZswap off0 fn0 l ∧ y.swpOffset ≠ off0) ∨ (fn0 y ∈ updZswap off0 fn0 l ∧ y.swpOffset = off0) := by
  rw [Z30] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z42 off0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.swpOffset = off0
      · exact Or.inr ⟨by simp [updZswap, c], c⟩
      · exact Or.inl ⟨by simp [updZswap, c], c⟩
    · by_cases c : a0.swpOffset = off0
      · have e : y.swpOffset ≠ off0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updZswap, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updZswap, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updZswap, c, q.1], q.2⟩
grind_pattern Z52 => updZswap off0 fn0 l, y ∈ l
theorem Z53 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (y : ZswapEntry) (hn : NoDupLru (l.map (·.swpOffset))) (h : y ∈ l) : (y ∈ updZswap off0 fn0 l ∧ y.swpOffset ≠ off0) ∨ (fn0 y ∈ updZswap off0 fn0 l ∧ y.swpOffset = off0) := by
  rw [Z31] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z42 off0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.swpOffset = off0
      · exact Or.inr ⟨by simp [updZswap, c], c⟩
      · exact Or.inl ⟨by simp [updZswap, c], c⟩
    · by_cases c : a0.swpOffset = off0
      · have e : y.swpOffset ≠ off0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updZswap, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updZswap, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updZswap, c, q.1], q.2⟩
grind_pattern Z53 => updZswap off0 fn0 l, y ∈ l
theorem Z54 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e x : ZswapEntry) (hf : ∀ y, (fn0 y).swpOffset = y.swpOffset) (hn : NoDupZswap l) (hm : e ∈ l) (hk : e.swpOffset = off0) (h : x ∈ updZswap off0 fn0 l) : (x ∈ l ∧ x.swpOffset ≠ off0) ∨ x = fn0 e := by
  have q := hn; rw [Z30] at q
  rcases Z43 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z38 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z54 => x ∈ updZswap off0 fn0 l, e ∈ l
theorem Z55 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (e x : ZswapEntry) (hf : ∀ y, (fn0 y).swpOffset = y.swpOffset) (hn : NoDupLru (l.map (·.swpOffset))) (hm : e ∈ l) (hk : e.swpOffset = off0) (h : x ∈ updZswap off0 fn0 l) : (x ∈ l ∧ x.swpOffset ≠ off0) ∨ x = fn0 e := by
  have q := hn; rw [Z31] at q
  rcases Z43 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z39 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z55 => x ∈ updZswap off0 fn0 l, e ∈ l
theorem Z56 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf : ∀ y, (fn0 y).swpOffset = y.swpOffset) (hn : NoDupZswap l) (x : ZswapEntry) (h : x ∈ updZswap off0 fn0 l) : (x ∈ l ∧ x.swpOffset ≠ off0) ∨ ∃ y ∈ l, y.swpOffset = off0 ∧ x = fn0 y := by
  rw [Z30] at hn; exact Z43 (hf := hf) (hn := hn) (h := h) ..
theorem Z57 (off0 : Nat) (fn0 : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (hf : ∀ y, (fn0 y).swpOffset = y.swpOffset) (hn : NoDupLru (l.map (·.swpOffset))) (x : ZswapEntry) (h : x ∈ updZswap off0 fn0 l) : (x ∈ l ∧ x.swpOffset ≠ off0) ∨ ∃ y ∈ l, y.swpOffset = off0 ∧ x = fn0 y := by
  rw [Z31] at hn; exact Z43 (hf := hf) (hn := hn) (h := h) ..
theorem Z58 (off0 : Nat) (l : List ZswapEntry) (e : ZswapEntry) (h : findZswap off0 l = some e) : e ∈ l ∧ (e.swpOffset == off0) := by
  induction l generalizing e with
  | nil => simp [findZswap] at h
  | cons a0 t ih => first | grind [findZswap] | (simp only [findZswap] at h; (repeat' split at h) <;> grind)
grind_pattern Z58 => findZswap off0 l, some e
theorem Z59 (off0 : Nat) (l : List ZswapEntry) (e : ZswapEntry) (h : findZswap off0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findZswap] at h
  | cons a0 t ih => first | grind [findZswap] | (simp only [findZswap] at h; (repeat' split at h) <;> grind)
theorem Z60  (l : List ZswapEntry) (e : ZswapEntry) (h : e ∈ l) : sumZswapPool  [e] ≤ sumZswapPool  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumZswapPool]; omega
                    · have := ih g; simp only [sumZswapPool] at *; omega
grind_pattern Z60 => sumZswapPool  l, e ∈ l
theorem Z61 (loc0 : ZswapLoc) (l : List ZswapEntry) (e : ZswapEntry) (h : e ∈ l) : countZswapLoc loc0 [e] ≤ countZswapLoc loc0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countZswapLoc]; omega
                    · have := ih g; simp only [countZswapLoc] at *; omega
grind_pattern Z61 => countZswapLoc loc0 l, e ∈ l
theorem Z62 (l : List ZswapEntry) : NoDupZswap l ↔ l.Pairwise (fun uu vv => uu.swpOffset ≠ vv.swpOffset) := by
  induction l with
  | nil => simp [NoDupZswap]
  | cons a t ih => first | (simp only [NoDupZswap, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupZswap]
    | cons c u =>
      simp only [NoDupZswap] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z63 (l m : List ZswapEntry) (h : m.Sublist l) (h2 : NoDupZswap l) : NoDupZswap m := by
  rw [Z62] at *; exact h2.sublist h
theorem Z64 (l : List ZswapEntry) (h : NoDupZswap l) : NoDupZswap l.tail := Z63 _ _ (List.tail_sublist _) h
theorem Z65 (l : List ZswapEntry) (h : NoDupZswap l) : NoDupZswap l.dropLast := Z63 _ _ (List.dropLast_sublist _) h
theorem Z66 (l : List Nat) : NoDupLru l ↔ l.Pairwise (fun uu vv => uu ≠ vv) := by
  induction l with
  | nil => simp [NoDupLru]
  | cons a t ih => first | (simp only [NoDupLru, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupLru]
    | cons c u =>
      simp only [NoDupLru] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z67 (l m : List Nat) (h : m.Sublist l) (h2 : NoDupLru l) : NoDupLru m := by
  rw [Z66] at *; exact h2.sublist h
theorem Z68 (l : List Nat) (h : NoDupLru l) : NoDupLru l.tail := Z67 _ _ (List.tail_sublist _) h
theorem Z69 (l : List Nat) (h : NoDupLru l) : NoDupLru l.dropLast := Z67 _ _ (List.dropLast_sublist _) h
theorem Z70 (x0 : Nat) (l : List Nat) : (remNat x0 l).Sublist l := by
  induction l with
  | nil => simp [remNat]
  | cons a0 t ih => simp only [remNat]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem Z71 (x0 : Nat) (l : List Nat) (h : NoDupLru l) : NoDupLru (remNat x0 l) := Z67 _ _ (Z70 x0 l) h
theorem fs (k : Nat) (l : List ZswapEntry) (c : ZswapEntry) (h : findZswap k l = some c) : c ∈ l ∧ c.swpOffset = k := by
  induction l with
  | nil => simp [findZswap] at h
  | cons a t ih => simp only [findZswap] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem fn (k : Nat) (l : List ZswapEntry) (h : ¬ (findZswap k l).isSome = true) : ∀ x ∈ l, x.swpOffset ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findZswap] at h; split at h
                   · simp at h
                   · rename_i d; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; simpa using d
                     · exact ih h x g
theorem uq (l : List ZswapEntry) (n : NoDupZswap l) (x y : ZswapEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.swpOffset = y.swpOffset) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
                   · rw [p, q]
                   · subst p; exact absurd e (n.1 y q)
                   · subst q; exact absurd e.symm (n.1 x p)
                   · exact ih n.2 p q
theorem um (k : Nat) (f : ZswapEntry → ZswapEntry) (l : List ZswapEntry) (n : NoDupZswap l) (x : ZswapEntry) (h : x ∈ updZswap k f l) : (∃ y ∈ l, y.swpOffset = k ∧ x = f y) ∨ (x ∈ l ∧ x.swpOffset ≠ k) := by
  induction l with
  | nil => simp [updZswap] at h
  | cons a t ih => simp only [updZswap] at h; split at h
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inl ⟨a, by simp, d, g⟩
                     · exact Or.inr ⟨by simp [g], fun e => n.1 x g (by rw [d, e])⟩
                   · rename_i d; simp at d; rcases List.mem_cons.1 h with g | g
                     · exact Or.inr ⟨by simp [g], by rw [g]; exact d⟩
                     · rcases ih n.2 g with ⟨y, y1, y2⟩ | q
                       · exact Or.inl ⟨y, by simp [y1], y2⟩
                       · exact Or.inr ⟨by simp [q.1], q.2⟩
theorem un (k : Nat) (f : ZswapEntry → ZswapEntry) (hf : ∀ x, (f x).swpOffset = x.swpOffset) (l : List ZswapEntry) (n : NoDupZswap l) : NoDupZswap (updZswap k f l) := by
  induction l with
  | nil => exact n
  | cons a t ih => simp only [updZswap]; split
                   · refine ⟨fun x hx => ?_, n.2⟩; rw [hf]; exact n.1 x hx
                   · refine ⟨fun x hx => ?_, ih n.2⟩; rcases um k f t n.2 x hx with ⟨y, y1, _, y3⟩ | q
                     · rw [y3, hf]; exact n.1 y y1
                     · exact n.1 x q.1
theorem uf (k : Nat) (f : ZswapEntry → ZswapEntry) (hf : ∀ x, (f x).swpOffset = x.swpOffset) (l : List ZswapEntry) (j : Nat) : findZswap j (updZswap k f l) = if j = k then (findZswap j l).map f else findZswap j l := by
  induction l with
  | nil => simp [updZswap, findZswap]
  | cons a t ih => simp only [updZswap]; split
                   · rename_i d; simp at d; simp only [findZswap, hf, d]; by_cases g : j = k
                     · subst g; simp
                     · simp [g, Ne.symm g]
                   · rename_i d; simp only [findZswap, ih]; split
                     · rename_i d2; simp at d d2; rw [if_neg (by rw [← d2]; exact d)]
                     · rfl

set_option maxHeartbeats 0 in
theorem Z72 (s : ZswapState) (op : ZswapOp) (h : ValidZswap s) : ValidZswap (stepZswap s op) := by
  simp only [ValidZswap] at h
  cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidZswap]); (repeat' apply And.intro)))
  · omega
  · grind [findZswap, Z0, Z1, Z2, Z24, Z25, Z59]
  · grind [findZswap, NoDupZswap, Z0, Z1, Z2, Z3, Z19, Z22, Z24, Z25, Z32, Z59, Z64, Z65]
  · grind [findZswap, NoDupLru, Z0, Z1, Z2, Z20, Z21, Z23, Z24, Z25, Z59, Z68, Z69]
  · grind [findZswap, Z0, Z1, Z2, Z24, Z25, Z59]
  · rename_i o c v h1 h2; simp only [Bool.or_eq_true, not_or] at h1; have z := fn _ _ h1.2
    intro k hk; simp only [findZswap]; split
    · exact ⟨_, rfl, rfl⟩
    · rename_i d; simp at d; rcases List.mem_append.1 hk with g | g
      · exact h.2.2.2.2.1 k g
      · exact absurd (List.mem_singleton.1 g).symm d
  · grind [findZswap, sumZswapPool, Z0, Z1, Z2, Z18, Z24, Z25, Z26, Z59]
  · omega
  · grind [findZswap, countZswapLoc, Z0, Z1, Z2, Z24, Z25, Z27, Z59]
  · grind [findZswap, Z0, Z1, Z2, Z24, Z25, Z59]
  · grind [findZswap, countZswapLoc, Z0, Z1, Z2, Z24, Z25, Z27, Z59]
  · omega
  · grind [findZswap, updZswap, NoDupZswap, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z10, Z11, Z19, Z22, Z24, Z25, Z32, Z34, Z41, Z50, Z51, Z56, Z59, Z64, Z65]
  · grind [findZswap, NoDupLru, Z0, Z1, Z2, Z20, Z21, Z23, Z24, Z25, Z59, Z68, Z69]
  · rename_i y r e1 _ c e2 h2
    have n := h.2.2.1; rw [e1] at n
    intro x hx; rcases um _ _ _ h.2.1 x hx with ⟨z, z1, z2, z3⟩ | g
    · subst z3; refine ⟨(h.2.2.2.1 z z1).1, ⟨fun q => (by cases q), fun q => ?_⟩⟩; simp only at q; rw [z2] at q; exact absurd rfl (n.1 y q)
    · have v := h.2.2.2.1 x g.1; rw [e1, List.mem_cons] at v; refine ⟨v.1, v.2.trans ⟨fun q => ?_, Or.inr⟩⟩; rcases q with q | q
      · exact absurd q g.2
      · exact q
  · rename_i y r e1 _ c e2 h2
    have n := h.2.2.1; rw [e1] at n
    intro k hk; rw [uf _ _ (by intro x; rfl), if_neg (fun q => n.1 k hk q.symm)]
    exact h.2.2.2.2.1 k (by rw [e1]; simp [hk])
  · grind [findZswap, updZswap, sumZswapPool, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z9, Z10, Z18, Z24, Z25, Z26, Z35, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z28, Z29, Z36, Z41, Z50, Z51, Z59]
  · grind [findZswap, Z0, Z1, Z2, Z24, Z25, Z59]
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z28, Z29, Z36, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, NoDupZswap, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z10, Z11, Z19, Z22, Z24, Z25, Z32, Z34, Z41, Z50, Z51, Z56, Z59, Z64, Z65]
  · grind [findZswap, remNat, NoDupLru, Z0, Z1, Z2, Z12, Z13, Z14, Z15, Z16, Z17, Z20, Z21, Z23, Z24, Z25, Z59, Z68, Z69, Z71]
  · grind [findZswap, updZswap, remNat, Z0, Z1, Z2, Z4, Z5, Z6, Z7, Z8, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z24, Z25, Z28, Z34, Z41, Z50, Z51, Z56, Z57, Z59, Z71]
  · grind [findZswap, updZswap, remNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z24, Z25, Z28, Z29, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z71]
  · grind [findZswap, updZswap, sumZswapPool, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z18, Z24, Z25, Z26, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
  · grind [findZswap, remNat, Z0, Z1, Z2, Z12, Z13, Z14, Z15, Z24, Z25, Z59]
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, NoDupZswap, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z10, Z11, Z19, Z22, Z24, Z25, Z32, Z34, Z41, Z50, Z51, Z56, Z59, Z64, Z65]
  · grind [findZswap, NoDupLru, Z0, Z1, Z2, Z20, Z21, Z23, Z24, Z25, Z59, Z68, Z69]
  · grind [findZswap, updZswap, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z41, Z50, Z51, Z59]
  · grind [findZswap, updZswap, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z41, Z50, Z51, Z59]
  · grind [findZswap, updZswap, sumZswapPool, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z18, Z24, Z25, Z26, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, NoDupZswap, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z10, Z11, Z19, Z22, Z24, Z25, Z32, Z34, Z41, Z50, Z51, Z56, Z59, Z64, Z65]
  · grind [findZswap, remNat, NoDupLru, Z0, Z1, Z2, Z12, Z13, Z14, Z15, Z16, Z17, Z20, Z21, Z23, Z24, Z25, Z59, Z68, Z69, Z71]
  · grind [findZswap, updZswap, remNat, Z0, Z1, Z2, Z4, Z5, Z6, Z7, Z8, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z24, Z25, Z28, Z34, Z41, Z50, Z51, Z56, Z57, Z59, Z71]
  · grind [findZswap, updZswap, remNat, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z24, Z25, Z28, Z29, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z71]
  · grind [findZswap, updZswap, sumZswapPool, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z18, Z24, Z25, Z26, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
  · grind [findZswap, remNat, Z0, Z1, Z2, Z12, Z13, Z14, Z15, Z24, Z25, Z59]
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, NoDupZswap, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z10, Z11, Z19, Z22, Z24, Z25, Z32, Z34, Z41, Z50, Z51, Z56, Z59, Z64, Z65]
  · grind [findZswap, NoDupLru, Z0, Z1, Z2, Z20, Z21, Z23, Z24, Z25, Z59, Z68, Z69]
  · grind [findZswap, updZswap, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z41, Z50, Z51, Z59]
  · grind [findZswap, updZswap, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z41, Z50, Z51, Z59]
  · grind [findZswap, updZswap, sumZswapPool, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z18, Z24, Z25, Z26, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
  · omega
  · grind [findZswap, updZswap, countZswapLoc, Z0, Z1, Z2, Z4, Z5, Z6, Z10, Z24, Z25, Z27, Z41, Z50, Z51, Z59]
theorem Z73 (ops : List ZswapOp) : ∀ s, ValidZswap s → ValidZswap (runZswap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z72 s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z73)); apply And.intro) | intro _)
  · (with_reducible apply Z73; first | (simp [ValidZswap, initZswap, findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]; done) | grind [ValidZswap, initZswap, findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71] | (simp [ValidZswap, initZswap, findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]; omega))
  · grind [ValidZswap, stepZswap, findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]
  · grind [ValidZswap, stepZswap, findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]
  · grind [ValidZswap, stepZswap, findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]
  · ((try simp only [ValidZswap, stepZswap] at *); (repeat' split) <;> (repeat' apply And.intro) <;> first | omega | (simp_all; done) | (simp_all; omega) | grind [ValidZswap, stepZswap, findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71])
  · (simp_all [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, initZswap, stepZswap, runZswap, NoDupZswap, NoDupLru, ValidZswap, zswapWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]; done)
  · (simp_all [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, initZswap, stepZswap, runZswap, NoDupZswap, NoDupLru, ValidZswap, zswapWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]; done)
  · (simp_all [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, initZswap, stepZswap, runZswap, NoDupZswap, NoDupLru, ValidZswap, zswapWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | rfl | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | rfl | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | rfl | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | rfl | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | rfl | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepZswap]) <;> (repeat' split) <;> first | rfl | grind [findZswap, updZswap, remNat, sumZswapPool, countZswapLoc, NoDupZswap, NoDupLru, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z32, Z34, Z35, Z36, Z41, Z50, Z51, Z56, Z57, Z59, Z64, Z65, Z68, Z69, Z71]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
