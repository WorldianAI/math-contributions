/-
  AutoPrize (autoprize.org), problem linux-mm-shrinker-register-deferred-scan-free-safety
  Accepted 2026-12-31, proof id 60161, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List Shrinker) (e : Shrinker) (h : findShrinker k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findShrinker] | grind (splits := 20) [findShrinker, Option.isSome]
theorem Z1 (k : Nat) (l : List Shrinker) (h : findShrinker k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findShrinker] | grind (splits := 20) [findShrinker, Option.isSome]
theorem Z2 (k : Nat) (l : List Shrinker) (h : (findShrinker k l).isSome = false) : findShrinker k l = none := by
  induction l <;> first | grind [findShrinker, Option.isSome] | grind (splits := 20) [findShrinker, Option.isSome, Option.isSome]
theorem Z3 (l : List Shrinker) (e : Shrinker) (hn : NoDupShrinkerIds l) (h : e ∈ l) : findShrinker e.id l = some e := by
  induction l <;> first | grind [findShrinker, NoDupShrinkerIds] | grind (splits := 20) [findShrinker, NoDupShrinkerIds, Option.isSome]
theorem Z4 (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (x : Shrinker) (h : x ∈ updShrinker k fn l) : x ∈ l ∨ ∃ e, findShrinker k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findShrinker, updShrinker] | grind (splits := 20) [findShrinker, updShrinker, Option.isSome]
theorem Z5 (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (hf : ∀ e, (fn e).id = e.id) : findShrinker k (updShrinker k fn l) = (findShrinker k l).map fn := by
  induction l <;> first | grind [findShrinker, updShrinker] | grind (splits := 20) [findShrinker, updShrinker, Option.isSome]
theorem Z6 (k j : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (hf : ∀ e, (fn e).id = e.id) (h : j ≠ k) : findShrinker j (updShrinker k fn l) = findShrinker j l := by
  induction l <;> first | grind [findShrinker, updShrinker] | grind (splits := 20) [findShrinker, updShrinker, Option.isSome]
theorem Z7 (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (x : Shrinker) (hf : ∀ e, (fn e).id = e.id) (hn : NoDupShrinkerIds l) (h : x ∈ updShrinker k fn l) : (x ∈ l ∧ x.id ≠ k) ∨ ∃ e, findShrinker k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findShrinker, updShrinker, NoDupShrinkerIds, Z4, Z0] | grind (splits := 20) [findShrinker, updShrinker, NoDupShrinkerIds, Z4, Z0, Option.isSome]
theorem Z8 (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (h : findShrinker k l = some e) : sumShDeferred (updShrinker k fn l) + (e.nrDeferred) = sumShDeferred l + ((fn e).nrDeferred) := by
  induction l <;> first | grind [findShrinker, updShrinker, sumShDeferred] | grind (splits := 20) [findShrinker, updShrinker, sumShDeferred, Option.isSome]
theorem Z9 (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (h : findShrinker k l = some e) : sumShScanned (updShrinker k fn l) + (e.totalScanned) = sumShScanned l + ((fn e).totalScanned) := by
  induction l <;> first | grind [findShrinker, updShrinker, sumShScanned] | grind (splits := 20) [findShrinker, updShrinker, sumShScanned, Option.isSome]
theorem Z10 (k : Nat) (l : List Shrinker) (e : Shrinker) (h : findShrinker k l = some e) : (e.nrDeferred) ≤ sumShDeferred l := by
  induction l <;> first | grind [findShrinker, sumShDeferred] | grind (splits := 20) [findShrinker, sumShDeferred, Option.isSome]
theorem Z11 (k : Nat) (l : List Shrinker) (e : Shrinker) (h : findShrinker k l = some e) : (e.totalScanned) ≤ sumShScanned l := by
  induction l <;> first | grind [findShrinker, sumShScanned] | grind (splits := 20) [findShrinker, sumShScanned, Option.isSome]
theorem Z12 (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) : (updShrinker k fn l).length = l.length := by
  induction l <;> first | grind [updShrinker] | grind (splits := 20) [updShrinker, Option.isSome]
theorem Z13 (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (hf : ∀ e, (fn e).id = e.id) (h : NoDupShrinkerIds l) : NoDupShrinkerIds (updShrinker k fn l) := by
  induction l <;> first | grind [updShrinker, NoDupShrinkerIds, Z0, Z4] | grind (splits := 20) [updShrinker, NoDupShrinkerIds, Z0, Z4, Option.isSome]
theorem Z14 (l m : List Shrinker) : sumShDeferred (l ++ m) = sumShDeferred l + sumShDeferred m := by
  induction l <;> first | grind [sumShDeferred] | grind (splits := 20) [sumShDeferred, Option.isSome]
theorem Z15 (l m : List Shrinker) : sumShScanned (l ++ m) = sumShScanned l + sumShScanned m := by
  induction l <;> first | grind [sumShScanned] | grind (splits := 20) [sumShScanned, Option.isSome]
theorem Z16 (l : List Shrinker) (a : Shrinker) (h : NoDupShrinkerIds l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupShrinkerIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupShrinkerIds] | grind (splits := 20) [NoDupShrinkerIds, Option.isSome]
theorem Z17 (l m : List Shrinker) : NoDupShrinkerIds (l ++ m) ↔ NoDupShrinkerIds l ∧ NoDupShrinkerIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.id ≠ y.id := by
  induction l <;> first | grind [NoDupShrinkerIds] | grind (splits := 20) [NoDupShrinkerIds, Option.isSome]
theorem Z18 (id : Nat) (l : List Shrinker) (x : Shrinker) (h : findShrinker id l = some x) : x ∈ l ∧ (x.id == id) := by
  induction l <;> first | grind [findShrinker] | grind (splits := 20) [findShrinker, Option.isSome]
theorem Z19 (id : Nat) (l : List Shrinker) (h : findShrinker id l = none) : ∀ x ∈ l, ¬(x.id == id) := by
  induction l <;> first | grind [findShrinker] | grind (splits := 20) [findShrinker, Option.isSome]
theorem Z20 (ph : ShrinkerPhase) (l m : List Shrinker) : countShPhase ph (l ++ m) = countShPhase ph l + countShPhase ph m := by
  induction l <;> first | grind [countShPhase] | grind (splits := 20) [countShPhase, Option.isSome]
theorem Z21  (l m : List Shrinker) : sumShDeferred  (l ++ m) = sumShDeferred  l + sumShDeferred  m := by
  induction l <;> first | grind [sumShDeferred] | grind (splits := 20) [sumShDeferred, Option.isSome]
theorem Z22  (l m : List Shrinker) : sumShScanned  (l ++ m) = sumShScanned  l + sumShScanned  m := by
  induction l <;> first | grind [sumShScanned] | grind (splits := 20) [sumShScanned, Option.isSome]
theorem Z23 (ph : ShrinkerPhase) (k : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (h : findShrinker k l = some e) : countShPhase ph (updShrinker k fn l) + ((if e.phase == ph then 1 else 0)) = countShPhase ph l + ((if (fn e).phase == ph then 1 else 0)) := by
  induction l <;> first | grind [findShrinker, updShrinker, countShPhase] | grind (splits := 20) [findShrinker, updShrinker, countShPhase, Option.isSome]
theorem Z24 (ph : ShrinkerPhase) (k : Nat) (l : List Shrinker) (e : Shrinker) (h : findShrinker k l = some e) : ((if e.phase == ph then 1 else 0)) ≤ countShPhase ph l := by
  induction l <;> first | grind [findShrinker, countShPhase] | grind (splits := 20) [findShrinker, countShPhase, Option.isSome]
theorem Z25 (l : List Shrinker) : (NoDupShrinkerIds l) ↔ (l.map (·.id)).Nodup := by
  induction l with
  | nil => simp [NoDupShrinkerIds]
  | cons a0 t ih => simp only [NoDupShrinkerIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z26 (a : Shrinker) (l : List Shrinker) (h : NoDupShrinkerIds l) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupShrinkerIds (l ++ [a]) := by
  rw [Z25] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z27 (id : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (hf_fn : ∀ x, (fn x).id = x.id) : ((updShrinker id fn l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [updShrinker]
  | cons a0 t ih =>
    simp only [updShrinker, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z28 (id : Nat) (fn : Shrinker → Shrinker) (l : List Shrinker) (hf_fn : ∀ x, (fn x).id = x.id) (h : NoDupShrinkerIds l) : NoDupShrinkerIds (updShrinker id fn l) := by
  rw [Z25] at h ⊢; exact h.sublist (Z27 id fn l hf_fn)
theorem Z29 (ph : ShrinkerPhase) (k0 : Nat) (l0 : List Shrinker) (e0 : Shrinker) (h : findShrinker k0 l0 = some e0) : (if e0.phase == ph then 1 else 0) ≤ countShPhase ph l0 := by
  induction l0 with
  | nil => simp [findShrinker] at h
  | cons a0 t0 ih =>
    simp only [findShrinker] at h; split at h
    · cases h; simp only [countShPhase]; omega
    · have := ih h; simp only [countShPhase]; omega
theorem Z30  (k0 : Nat) (l0 : List Shrinker) (e0 : Shrinker) (h : findShrinker k0 l0 = some e0) : e0.nrDeferred ≤ sumShDeferred l0 := by
  induction l0 with
  | nil => simp [findShrinker] at h
  | cons a0 t0 ih =>
    simp only [findShrinker] at h; split at h
    · cases h; simp only [sumShDeferred]; omega
    · have := ih h; simp only [sumShDeferred]; omega
theorem Z31  (k0 : Nat) (l0 : List Shrinker) (e0 : Shrinker) (h : findShrinker k0 l0 = some e0) : e0.totalScanned ≤ sumShScanned l0 := by
  induction l0 with
  | nil => simp [findShrinker] at h
  | cons a0 t0 ih =>
    simp only [findShrinker] at h; split at h
    · cases h; simp only [sumShScanned]; omega
    · have := ih h; simp only [sumShScanned]; omega
theorem Z32 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z33 (l : List Shrinker) (hn : NoDupShrinkerIds l) (x y : Shrinker) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [Z25] at hn; exact Z32 _ l hn x y hx hy e
theorem Z34 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (x : Shrinker) (h : x ∈ updShrinker id0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.id = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updShrinker] at h
  | cons a0 t ih => simp only [updShrinker] at h; grind
theorem Z35 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (h : ∀ y ∈ l, y.id ≠ id0) : updShrinker id0 fn0 l = l := by
  induction l with
  | nil => simp [updShrinker]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updShrinker, *]
theorem Z36 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (hf : ∀ y, (fn0 y).id = y.id) (hn : (l.map (·.id)).Nodup) (x : Shrinker) (h : x ∈ updShrinker id0 fn0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updShrinker] at h
  | cons a0 t ih => have hz := Z35 id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updShrinker] at h; grind
theorem Z37 (ph0 : ShrinkerPhase) (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = id0) : countShPhase ph0 (updShrinker id0 fn0 l) + countShPhase ph0 [e] = countShPhase ph0 l + countShPhase ph0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z35 id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updShrinker, countShPhase, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updShrinker, countShPhase, c] at *; omega
theorem Z38 (ph0 : ShrinkerPhase) (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (hn : NoDupShrinkerIds l) (hm : e ∈ l) (hk : e.id = id0) : countShPhase ph0 (updShrinker id0 fn0 l) + countShPhase ph0 [e] = countShPhase ph0 l + countShPhase ph0 [fn0 e] := by
  rw [Z25] at hn; exact Z37 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z38 => countShPhase ph0 (updShrinker id0 fn0 l), e ∈ l
theorem Z39  (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = id0) : sumShDeferred  (updShrinker id0 fn0 l) + sumShDeferred  [e] = sumShDeferred  l + sumShDeferred  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z35 id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updShrinker, sumShDeferred, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updShrinker, sumShDeferred, c] at *; omega
theorem Z40  (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (hn : NoDupShrinkerIds l) (hm : e ∈ l) (hk : e.id = id0) : sumShDeferred  (updShrinker id0 fn0 l) + sumShDeferred  [e] = sumShDeferred  l + sumShDeferred  [fn0 e] := by
  rw [Z25] at hn; exact Z39 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z40 => sumShDeferred  (updShrinker id0 fn0 l), e ∈ l
theorem Z41  (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (hn : (l.map (·.id)).Nodup) (hm : e ∈ l) (hk : e.id = id0) : sumShScanned  (updShrinker id0 fn0 l) + sumShScanned  [e] = sumShScanned  l + sumShScanned  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z35 id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updShrinker, sumShScanned, w, hk]; try omega
    · have := i g; have c : ¬ (a0.id = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updShrinker, sumShScanned, c] at *; omega
theorem Z42  (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (e : Shrinker) (hn : NoDupShrinkerIds l) (hm : e ∈ l) (hk : e.id = id0) : sumShScanned  (updShrinker id0 fn0 l) + sumShScanned  [e] = sumShScanned  l + sumShScanned  [fn0 e] := by
  rw [Z25] at hn; exact Z41 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z42 => sumShScanned  (updShrinker id0 fn0 l), e ∈ l
theorem Z43 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (hf : ∀ y, (fn0 y).id = y.id) : findShrinker id0 (updShrinker id0 fn0 l) = (findShrinker id0 l).map fn0 := by
  induction l with
  | nil => simp [updShrinker, findShrinker]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> simp [updShrinker, findShrinker, c, hf, ih]
theorem Z44 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (j : Nat) (hf : ∀ y, (fn0 y).id = y.id) (hj : j ≠ id0) : findShrinker j (updShrinker id0 fn0 l) = findShrinker j l := by
  induction l with
  | nil => simp [updShrinker, findShrinker]
  | cons a0 t ih => by_cases c : a0.id = id0 <;> by_cases c2 : a0.id = j <;> first | (simp [updShrinker, findShrinker, c, c2, hf, ih]; done) | (simp [updShrinker, findShrinker, c, c2, hf, ih] <;> simp_all; done) | grind [updShrinker, findShrinker]
theorem Z45 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (y : Shrinker) (hn : NoDupShrinkerIds l) (h : y ∈ l) : (y ∈ updShrinker id0 fn0 l ∧ y.id ≠ id0) ∨ (fn0 y ∈ updShrinker id0 fn0 l ∧ y.id = id0) := by
  rw [Z25] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z35 id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.id = id0
      · exact Or.inr ⟨by simp [updShrinker, c], c⟩
      · exact Or.inl ⟨by simp [updShrinker, c], c⟩
    · by_cases c : a0.id = id0
      · have e : y.id ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updShrinker, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updShrinker, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updShrinker, c, q.1], q.2⟩
grind_pattern Z45 => updShrinker id0 fn0 l, y ∈ l
theorem Z46 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (e x : Shrinker) (hf : ∀ y, (fn0 y).id = y.id) (hn : NoDupShrinkerIds l) (hm : e ∈ l) (hk : e.id = id0) (h : x ∈ updShrinker id0 fn0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ x = fn0 e := by
  have q := hn; rw [Z25] at q
  rcases Z36 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z33 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z46 => x ∈ updShrinker id0 fn0 l, e ∈ l
theorem Z47 (id0 : Nat) (fn0 : Shrinker → Shrinker) (l : List Shrinker) (hf : ∀ y, (fn0 y).id = y.id) (hn : NoDupShrinkerIds l) (x : Shrinker) (h : x ∈ updShrinker id0 fn0 l) : (x ∈ l ∧ x.id ≠ id0) ∨ ∃ y ∈ l, y.id = id0 ∧ x = fn0 y := by
  rw [Z25] at hn; exact Z36 (hf := hf) (hn := hn) (h := h) ..
theorem Z48 (id0 : Nat) (l : List Shrinker) (e : Shrinker) (h : findShrinker id0 l = some e) : e ∈ l ∧ (e.id == id0) := by
  induction l generalizing e with
  | nil => simp [findShrinker] at h
  | cons a0 t ih => first | grind [findShrinker] | (simp only [findShrinker] at h; (repeat' split at h) <;> grind)
grind_pattern Z48 => findShrinker id0 l, some e
theorem Z49 (id0 : Nat) (l : List Shrinker) (e : Shrinker) (h : findShrinker id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findShrinker] at h
  | cons a0 t ih => first | grind [findShrinker] | (simp only [findShrinker] at h; (repeat' split at h) <;> grind)
theorem Z50 (ph0 : ShrinkerPhase) (l : List Shrinker) (e : Shrinker) (h : e ∈ l) : countShPhase ph0 [e] ≤ countShPhase ph0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countShPhase]; omega
                    · have := ih g; simp only [countShPhase] at *; omega
grind_pattern Z50 => countShPhase ph0 l, e ∈ l
theorem Z51  (l : List Shrinker) (e : Shrinker) (h : e ∈ l) : sumShDeferred  [e] ≤ sumShDeferred  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumShDeferred]; omega
                    · have := ih g; simp only [sumShDeferred] at *; omega
grind_pattern Z51 => sumShDeferred  l, e ∈ l
theorem Z52  (l : List Shrinker) (e : Shrinker) (h : e ∈ l) : sumShScanned  [e] ≤ sumShScanned  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumShScanned]; omega
                    · have := ih g; simp only [sumShScanned] at *; omega
grind_pattern Z52 => sumShScanned  l, e ∈ l
theorem Z53 (l : List Shrinker) : NoDupShrinkerIds l ↔ l.Pairwise (fun uu vv => uu.id ≠ vv.id) := by
  induction l with
  | nil => simp [NoDupShrinkerIds]
  | cons a t ih => first | (simp only [NoDupShrinkerIds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupShrinkerIds]
    | cons c u =>
      simp only [NoDupShrinkerIds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z54 (l m : List Shrinker) (h : m.Sublist l) (h2 : NoDupShrinkerIds l) : NoDupShrinkerIds m := by
  rw [Z53] at *; exact h2.sublist h
theorem Z55 (l : List Shrinker) (h : NoDupShrinkerIds l) : NoDupShrinkerIds l.tail := Z54 _ _ (List.tail_sublist _) h
theorem Z56 (l : List Shrinker) (h : NoDupShrinkerIds l) : NoDupShrinkerIds l.dropLast := Z54 _ _ (List.dropLast_sublist _) h
theorem fu (k j : Nat) (f : Shrinker → Shrinker) (hf : ∀ x, (f x).id = x.id) (n : ¬ j = k) (l : List Shrinker) : findShrinker k (updShrinker j f l) = findShrinker k l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [updShrinker]; split
    · rename_i c; have c' : a.id = j := by simpa using c
      have d : (a.id == k) = false := by rw [c']; simpa using n
      simp only [findShrinker, hf, d, Bool.false_eq_true, if_false]
    · simp only [findShrinker, ih]
theorem f1 (s : ShrinkerState) (op : ShrinkerOp) (k : Nat) (sh : Shrinker) (h : findShrinker k s.shrinkers = some sh) (p : sh.phase = .freed) : findShrinker k (stepShrinker s op).shrinkers = some sh := by
  cases op with
  | allocShrinker j =>
    simp only [stepShrinker]; split
    · exact h
    · rename_i c; have n : ¬ j = k := by intro e; subst e; simp [h] at c
      simp only [findShrinker]; rw [if_neg (by simpa using n)]; exact h
  | registerShrinker j =>
    by_cases e : j = k
    · subst e; simp [stepShrinker, h, p]
    · simp only [stepShrinker]; repeat' split
      all_goals first | exact h | (rw [fu _ _ _ (by intro _; rfl) e]; exact h)
  | deferWork j d =>
    by_cases e : j = k
    · subst e; simp [stepShrinker, h, p]
    · simp only [stepShrinker]; repeat' split
      all_goals first | exact h | (rw [fu _ _ _ (by intro _; rfl) e]; exact h)
  | scanShrinker j b =>
    by_cases e : j = k
    · subst e; simp [stepShrinker, h, p]
    · simp only [stepShrinker]; repeat' split
      all_goals first | exact h | (rw [fu _ _ _ (by intro _; rfl) e]; exact h)
  | freeShrinker j =>
    by_cases e : j = k
    · subst e; simp [stepShrinker, h, p]
    · simp only [stepShrinker]; split
      · exact h
      · split
        · exact h
        · dsimp only; rw [fu _ _ _ (by intro _; rfl) e]; exact h
theorem fr (ops : List ShrinkerOp) : ∀ (s : ShrinkerState) (k : Nat) (sh : Shrinker), findShrinker k s.shrinkers = some sh → sh.phase = .freed → findShrinker k (runShrinker s ops).shrinkers = some sh := by
  induction ops with
  | nil => intro s k sh h _; exact h
  | cons a t ih => intro s k sh h p; exact ih _ k sh (f1 s a k sh h p) p

set_option maxHeartbeats 0 in
theorem Z57 (s : ShrinkerState) (op : ShrinkerOp) (h : ValidShrinker s) : ValidShrinker (stepShrinker s op) := by
  simp only [ValidShrinker] at h
  cases op <;> (try simp only [stepShrinker]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidShrinker]); (repeat' apply And.intro)))
  · grind [findShrinker, Z0, Z1, Z2, Z18, Z19, Z49]
  · grind [findShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z16, Z17, Z18, Z19, Z26, Z49, Z55, Z56]
  · grind [findShrinker, countShPhase, Z0, Z1, Z2, Z18, Z19, Z20, Z49]
  · grind [findShrinker, countShPhase, Z0, Z1, Z2, Z18, Z19, Z20, Z49]
  · grind [findShrinker, countShPhase, Z0, Z1, Z2, Z18, Z19, Z20, Z49]
  · grind [findShrinker, Z0, Z1, Z2, Z18, Z19, Z49]
  · omega
  · grind [findShrinker, sumShDeferred, Z0, Z1, Z2, Z10, Z14, Z18, Z19, Z21, Z30, Z49]
  · grind [findShrinker, sumShScanned, Z0, Z1, Z2, Z11, Z15, Z18, Z19, Z22, Z31, Z49]
  · grind [findShrinker, Z0, Z1, Z2, Z18, Z19, Z49]
  · grind [findShrinker, updShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z16, Z17, Z18, Z19, Z26, Z28, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · omega
  · grind [findShrinker, updShrinker, sumShDeferred, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z12, Z14, Z18, Z19, Z21, Z30, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z11, Z12, Z15, Z18, Z19, Z22, Z31, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z16, Z17, Z18, Z19, Z26, Z28, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · omega
  · grind [findShrinker, updShrinker, sumShDeferred, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z12, Z14, Z18, Z19, Z21, Z30, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z11, Z12, Z15, Z18, Z19, Z22, Z31, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z16, Z17, Z18, Z19, Z26, Z28, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · omega
  · grind [findShrinker, updShrinker, sumShDeferred, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z12, Z14, Z18, Z19, Z21, Z30, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z11, Z12, Z15, Z18, Z19, Z22, Z31, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z16, Z17, Z18, Z19, Z26, Z28, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · omega
  · grind [findShrinker, updShrinker, sumShDeferred, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z12, Z14, Z18, Z19, Z21, Z30, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z11, Z12, Z15, Z18, Z19, Z22, Z31, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z16, Z17, Z18, Z19, Z26, Z28, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · omega
  · grind [findShrinker, updShrinker, sumShDeferred, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z12, Z14, Z18, Z19, Z21, Z30, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z11, Z12, Z15, Z18, Z19, Z22, Z31, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z16, Z17, Z18, Z19, Z26, Z28, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · omega
  · grind [findShrinker, updShrinker, sumShDeferred, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z12, Z14, Z18, Z19, Z21, Z30, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z11, Z12, Z15, Z18, Z19, Z22, Z31, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z16, Z17, Z18, Z19, Z26, Z28, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, countShPhase, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z20, Z23, Z24, Z29, Z34, Z43, Z44, Z49]
  · rename_i sh _ a b c; exfalso; cases e : sh.phase <;> simp [e] at a b c
  · omega
  · grind [findShrinker, updShrinker, sumShDeferred, Z0, Z1, Z2, Z4, Z5, Z6, Z8, Z10, Z12, Z14, Z18, Z19, Z21, Z30, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, sumShScanned, Z0, Z1, Z2, Z4, Z5, Z6, Z9, Z11, Z12, Z15, Z18, Z19, Z22, Z31, Z34, Z43, Z44, Z49]
  · grind [findShrinker, updShrinker, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z18, Z19, Z34, Z43, Z44, Z49]
theorem Z58 (ops : List ShrinkerOp) : ∀ s, ValidShrinker s → ValidShrinker (runShrinker s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z57 s a h)
theorem Z59  : ValidShrinker (initShrinker ) := by
  first | (simp [ValidShrinker, initShrinker, findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]; done) | grind [ValidShrinker, initShrinker, findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56] | (simp [ValidShrinker, initShrinker, findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]; omega)
theorem Z60  (ops : List ShrinkerOp) : ValidShrinker (runShrinker (initShrinker ) ops) := Z58 ops _ (Z59 )
grind_pattern Z60 => runShrinker (initShrinker ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z58)); apply And.intro) | intro _)
  · (with_reducible apply Z58; first | (simp [ValidShrinker, initShrinker, findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]; done) | grind [ValidShrinker, initShrinker, findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56] | (simp [ValidShrinker, initShrinker, findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]; omega))
  · (simp_all [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, initShrinker, stepShrinker, runShrinker, NoDupShrinkerIds, ValidShrinker, shrinkerWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]; done)
  · (simp_all [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, initShrinker, stepShrinker, runShrinker, NoDupShrinkerIds, ValidShrinker, shrinkerWitnessTrace, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]; done)
  · grind [ValidShrinker, stepShrinker, findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]
  · exact fr _ _ _ _ (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShrinker]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShrinker]) <;> (repeat' split) <;> first | rfl | grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShrinker]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShrinker]) <;> (repeat' split) <;> first | rfl | grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepShrinker]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepShrinker]) <;> (repeat' split) <;> first | rfl | grind [findShrinker, updShrinker, countShPhase, sumShDeferred, sumShScanned, NoDupShrinkerIds, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z28, Z29, Z30, Z31, Z34, Z43, Z44, Z47, Z49, Z55, Z56]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
