/-
  AutoPrize (autoprize.org), problem linux-security-keys-quota-revoke-gc-fsm
  Accepted 2026-12-31, proof id 60774, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : e ∈ l ∧ e.keyId = k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem Z1 (k : Nat) (l : List KeyObj) (h : findKey k l = none) : ∀ e ∈ l, e.keyId ≠ k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem Z2 (k : Nat) (l : List KeyObj) (h : (findKey k l).isSome = false) : findKey k l = none := by
  induction l <;> first | grind [findKey, Option.isSome] | grind (splits := 20) [findKey, Option.isSome, Option.isSome]
theorem Z3 (l : List KeyObj) (e : KeyObj) (hn : NoDupKeyId l) (h : e ∈ l) : findKey e.keyId l = some e := by
  induction l <;> first | grind [findKey, NoDupKeyId] | grind (splits := 20) [findKey, NoDupKeyId, Option.isSome]
theorem Z4 (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (x : KeyObj) (h : x ∈ updateKey k fn l) : x ∈ l ∨ ∃ e, findKey k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem Z5 (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) : findKey k (updateKey k fn l) = (findKey k l).map fn := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem Z6 (k j : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (h : j ≠ k) : findKey j (updateKey k fn l) = findKey j l := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem Z7 (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (x : KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (hn : NoDupKeyId l) (h : x ∈ updateKey k fn l) : (x ∈ l ∧ x.keyId ≠ k) ∨ ∃ e, findKey k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKey, updateKey, NoDupKeyId, Z4, Z0] | grind (splits := 20) [findKey, updateKey, NoDupKeyId, Z4, Z0, Option.isSome]
theorem Z8 (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : sumKeyBytes (updateKey k fn l) + (keyBytes e) = sumKeyBytes l + (keyBytes (fn e)) := by
  induction l <;> first | grind [findKey, updateKey, sumKeyBytes] | grind (splits := 20) [findKey, updateKey, sumKeyBytes, Option.isSome]
theorem Z9 (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : (keyBytes e) ≤ sumKeyBytes l := by
  induction l <;> first | grind [findKey, sumKeyBytes] | grind (splits := 20) [findKey, sumKeyBytes, Option.isSome]
theorem Z10 (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : sumKeyBytes (removeKey k l) + (keyBytes e) = sumKeyBytes l := by
  induction l <;> first | grind [findKey, removeKey, sumKeyBytes] | grind (splits := 20) [findKey, removeKey, sumKeyBytes, Option.isSome]
theorem Z11 (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : (removeKey k l).length + 1 = l.length := by
  induction l <;> first | grind [findKey, removeKey] | grind (splits := 20) [findKey, removeKey, Option.isSome]
theorem Z12 (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) : (updateKey k fn l).length = l.length := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem Z13 (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (h : NoDupKeyId l) : NoDupKeyId (updateKey k fn l) := by
  induction l <;> first | grind [updateKey, NoDupKeyId, Z0, Z4] | grind (splits := 20) [updateKey, NoDupKeyId, Z0, Z4, Option.isSome]
theorem Z14 (k : Nat) (l : List KeyObj) (x : KeyObj) (h : x ∈ removeKey k l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem Z15 (k : Nat) (l : List KeyObj) (h : NoDupKeyId l) : NoDupKeyId (removeKey k l) := by
  induction l <;> first | grind [removeKey, NoDupKeyId, Z14] | grind (splits := 20) [removeKey, NoDupKeyId, Z14, Option.isSome]
theorem Z16 (k : Nat) (l : List KeyObj) (x : KeyObj) (hn : NoDupKeyId l) (h : x ∈ removeKey k l) : x.keyId ≠ k := by
  induction l <;> first | grind [removeKey, NoDupKeyId, Z14] | grind (splits := 20) [removeKey, NoDupKeyId, Z14, Option.isSome]
theorem Z17 (l m : List KeyObj) : sumKeyBytes (l ++ m) = sumKeyBytes l + sumKeyBytes m := by
  induction l <;> first | grind [sumKeyBytes] | grind (splits := 20) [sumKeyBytes, Option.isSome]
theorem Z18 (l : List KeyObj) (a : KeyObj) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem Z19 (l m : List KeyObj) : NoDupKeyId (l ++ m) ↔ NoDupKeyId l ∧ NoDupKeyId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.keyId ≠ y.keyId := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem Z20 (kid : Nat) (l : List KeyObj) (x : KeyObj) (h : findKey kid l = some x) : x ∈ l ∧ (x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem Z21 (kid : Nat) (l : List KeyObj) (h : findKey kid l = none) : ∀ x ∈ l, ¬(x.keyId == kid) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem Z22 (kid : Nat) (l : List KeyObj) (x : KeyObj) (h : x ∈ removeKey kid l) : x ∈ l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem Z23 (kid : Nat) (l : List KeyObj) (x : KeyObj) (h : x ∈ l) (hc : ¬(x.keyId == kid)) : x ∈ removeKey kid l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem Z24 (kid : Nat) (l : List KeyObj) (h : (findKey kid l).isSome = true) : (removeKey kid l).length + 1 = l.length := by
  induction l <;> first | grind [removeKey, findKey, Option.isSome] | grind (splits := 20) [removeKey, findKey, Option.isSome, Option.isSome]
theorem Z25  (l m : List KeyObj) : sumKeyBytes  (l ++ m) = sumKeyBytes  l + sumKeyBytes  m := by
  induction l <;> first | grind [sumKeyBytes] | grind (splits := 20) [sumKeyBytes, Option.isSome]
theorem Z26 (k : Nat) (l : List KeyObj) (h : ∀ e ∈ l, e.keyId ≠ k) : removeKey k l = l := by
  induction l <;> first | grind [removeKey] | grind (splits := 20) [removeKey, Option.isSome]
theorem Z27 (k : Nat) (l : List KeyObj) (e : KeyObj) (h : NoDupKeyId l) (h2 : findKey k l = some e) : (removeKey k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupKeyId, removeKey, findKey, Z26] | grind (splits := 20) [NoDupKeyId, removeKey, findKey, Z26, Option.isSome]
theorem Z28 (l : List KeyObj) : (NoDupKeyId l) ↔ (l.map (·.keyId)).Nodup := by
  induction l with
  | nil => simp [NoDupKeyId]
  | cons a0 t ih => simp only [NoDupKeyId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem Z29 (a : KeyObj) (l : List KeyObj) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  rw [Z28] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z30 (kid : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (hf_f : ∀ x, (f x).keyId = x.keyId) : ((updateKey kid f l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [updateKey]
  | cons a0 t ih =>
    simp only [updateKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z31 (kid : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (hf_f : ∀ x, (f x).keyId = x.keyId) (h : NoDupKeyId l) : NoDupKeyId (updateKey kid f l) := by
  rw [Z28] at h ⊢; exact h.sublist (Z30 kid f l hf_f)
theorem Z32 (kid : Nat) (l : List KeyObj) : ((removeKey kid l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    simp only [removeKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z33 (kid : Nat) (l : List KeyObj) (h : NoDupKeyId l) : NoDupKeyId (removeKey kid l) := by
  rw [Z28] at h ⊢; exact h.sublist (Z32 kid l)
theorem Z34  (k0 : Nat) (l0 : List KeyObj) (e0 : KeyObj) (h : findKey k0 l0 = some e0) : keyBytes e0 ≤ sumKeyBytes l0 := by
  induction l0 with
  | nil => simp [findKey] at h
  | cons a0 t0 ih =>
    simp only [findKey] at h; split at h
    · cases h; simp only [sumKeyBytes]; omega
    · have := ih h; simp only [sumKeyBytes]; omega
theorem Z35  (k0 : Nat) (l0 : List KeyObj) (e0 : KeyObj) (h : findKey k0 l0 = some e0) : sumKeyBytes (removeKey k0 l0) + keyBytes e0 = sumKeyBytes l0 := by
  induction l0 with
  | nil => simp [findKey] at h
  | cons a0 t0 ih =>
    simp only [findKey] at h; simp only [removeKey]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumKeyBytes]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumKeyBytes]; omega
theorem Z36 {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem Z37 (l : List KeyObj) (hn : NoDupKeyId l) (x y : KeyObj) (hx : x ∈ l) (hy : y ∈ l) (e : x.keyId = y.keyId) : x = y := by
  rw [Z28] at hn; exact Z36 _ l hn x y hx hy e
theorem Z38 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (x : KeyObj) (h : x ∈ updateKey kid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.keyId = kid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateKey] at h
  | cons a0 t ih => simp only [updateKey] at h; grind
theorem Z39 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (h : ∀ y ∈ l, y.keyId ≠ kid0) : updateKey kid0 f0 l = l := by
  induction l with
  | nil => simp [updateKey]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateKey, *]
theorem Z40 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ y, (f0 y).keyId = y.keyId) (hn : (l.map (·.keyId)).Nodup) (x : KeyObj) (h : x ∈ updateKey kid0 f0 l) : (x ∈ l ∧ x.keyId ≠ kid0) ∨ ∃ y ∈ l, y.keyId = kid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateKey] at h
  | cons a0 t ih => have hz := Z39 kid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateKey] at h; grind
theorem Z41  (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (e : KeyObj) (hn : (l.map (·.keyId)).Nodup) (hm : e ∈ l) (hk : e.keyId = kid0) : sumKeyBytes  (updateKey kid0 f0 l) + sumKeyBytes  [e] = sumKeyBytes  l + sumKeyBytes  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z39 kid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateKey, sumKeyBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.keyId = kid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateKey, sumKeyBytes, c] at *; omega
theorem Z42  (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (e : KeyObj) (hn : NoDupKeyId l) (hm : e ∈ l) (hk : e.keyId = kid0) : sumKeyBytes  (updateKey kid0 f0 l) + sumKeyBytes  [e] = sumKeyBytes  l + sumKeyBytes  [f0 e] := by
  rw [Z28] at hn; exact Z41 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z42 => sumKeyBytes  (updateKey kid0 f0 l), e ∈ l
theorem Z43 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ y, (f0 y).keyId = y.keyId) : findKey kid0 (updateKey kid0 f0 l) = (findKey kid0 l).map f0 := by
  induction l with
  | nil => simp [updateKey, findKey]
  | cons a0 t ih => by_cases c : a0.keyId = kid0 <;> simp [updateKey, findKey, c, hf, ih]
theorem Z44 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (j : Nat) (hf : ∀ y, (f0 y).keyId = y.keyId) (hj : j ≠ kid0) : findKey j (updateKey kid0 f0 l) = findKey j l := by
  induction l with
  | nil => simp [updateKey, findKey]
  | cons a0 t ih => by_cases c : a0.keyId = kid0 <;> by_cases c2 : a0.keyId = j <;> first | (simp [updateKey, findKey, c, c2, hf, ih]; done) | (simp [updateKey, findKey, c, c2, hf, ih] <;> simp_all; done) | grind [updateKey, findKey]
theorem Z45 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (y : KeyObj) (hn : NoDupKeyId l) (h : y ∈ l) : (y ∈ updateKey kid0 f0 l ∧ y.keyId ≠ kid0) ∨ (f0 y ∈ updateKey kid0 f0 l ∧ y.keyId = kid0) := by
  rw [Z28] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z39 kid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.keyId = kid0
      · exact Or.inr ⟨by simp [updateKey, c], c⟩
      · exact Or.inl ⟨by simp [updateKey, c], c⟩
    · by_cases c : a0.keyId = kid0
      · have e : y.keyId ≠ kid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateKey, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateKey, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateKey, c, q.1], q.2⟩
grind_pattern Z45 => updateKey kid0 f0 l, y ∈ l
theorem Z46 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (e x : KeyObj) (hf : ∀ y, (f0 y).keyId = y.keyId) (hn : NoDupKeyId l) (hm : e ∈ l) (hk : e.keyId = kid0) (h : x ∈ updateKey kid0 f0 l) : (x ∈ l ∧ x.keyId ≠ kid0) ∨ x = f0 e := by
  have q := hn; rw [Z28] at q
  rcases Z40 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z37 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z46 => x ∈ updateKey kid0 f0 l, e ∈ l
theorem Z47 (kid0 : Nat) (f0 : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ y, (f0 y).keyId = y.keyId) (hn : NoDupKeyId l) (x : KeyObj) (h : x ∈ updateKey kid0 f0 l) : (x ∈ l ∧ x.keyId ≠ kid0) ∨ ∃ y ∈ l, y.keyId = kid0 ∧ x = f0 y := by
  rw [Z28] at hn; exact Z40 (hf := hf) (hn := hn) (h := h) ..
theorem Z48 (kid0 : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey kid0 l = some e) : e ∈ l ∧ (e.keyId == kid0) := by
  induction l generalizing e with
  | nil => simp [findKey] at h
  | cons a0 t ih => first | grind [findKey] | (simp only [findKey] at h; (repeat' split at h) <;> grind)
grind_pattern Z48 => findKey kid0 l, some e
theorem Z49 (kid0 : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey kid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findKey] at h
  | cons a0 t ih => first | grind [findKey] | (simp only [findKey] at h; (repeat' split at h) <;> grind)
theorem Z50  (l : List KeyObj) (e : KeyObj) (h : e ∈ l) : sumKeyBytes  [e] ≤ sumKeyBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumKeyBytes]; omega
                    · have := ih g; simp only [sumKeyBytes] at *; omega
grind_pattern Z50 => sumKeyBytes  l, e ∈ l
theorem Z51 (kid0 : Nat) (l : List KeyObj) (h : ∀ y ∈ l, y.keyId ≠ kid0) : removeKey kid0 l = l := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeKey, *]
theorem Z52 (kid0 : Nat) (l : List KeyObj) (hn : (l.map (·.keyId)).Nodup) (x : KeyObj) : x ∈ removeKey kid0 l ↔ x ∈ l ∧ x.keyId ≠ kid0 := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := Z51 kid0 t; have hm : ∀ y ∈ t, y.keyId ≠ a0.keyId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.keyId = kid0
    · have w := hz (by rw [← c]; exact hm); simp [removeKey, c, w]; grind
    · simp [removeKey, c, i]; grind
theorem Z53  (kid0 : Nat) (l : List KeyObj) (e : KeyObj) (hn : (l.map (·.keyId)).Nodup) (hm : e ∈ l) (hk : e.keyId = kid0) : sumKeyBytes  (removeKey kid0 l) + sumKeyBytes  [e] = sumKeyBytes  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z51 kid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeKey, sumKeyBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.keyId = kid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeKey, sumKeyBytes, c] at *; omega
theorem Z54  (kid0 : Nat) (l : List KeyObj) (e : KeyObj) (hn : (l.map (·.keyId)).Nodup) (hm : e ∈ l) (hk : e.keyId = kid0) : List.length  (removeKey kid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z51 kid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeKey, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.keyId = kid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeKey, List.length_cons, c] at *; omega
theorem Z55 (kid0 : Nat) (l : List KeyObj) (hn : NoDupKeyId l) (x : KeyObj) (h : x ∈ removeKey kid0 l) : x ∈ l ∧ x.keyId ≠ kid0 := by
  rw [Z28] at hn; exact (Z52 _ l hn x).1 h
theorem Z56  (kid0 : Nat) (l : List KeyObj) (e : KeyObj) (hn : NoDupKeyId l) (hm : e ∈ l) (hk : e.keyId = kid0) : sumKeyBytes  (removeKey kid0 l) + sumKeyBytes  [e] = sumKeyBytes  l := by
  rw [Z28] at hn; exact Z53 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z56 => sumKeyBytes  (removeKey kid0 l), e ∈ l
theorem Z57  (kid0 : Nat) (l : List KeyObj) (e : KeyObj) (hn : NoDupKeyId l) (hm : e ∈ l) (hk : e.keyId = kid0) : List.length  (removeKey kid0 l) + List.length  [e] = List.length  l := by
  rw [Z28] at hn; exact Z54 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z57 => List.length  (removeKey kid0 l), e ∈ l
theorem Z58  (kid0 : Nat) (l : List KeyObj) : sumKeyBytes  (removeKey kid0 l) ≤ sumKeyBytes  l := by
  induction l with
  | nil => simp [removeKey, sumKeyBytes]
  | cons a0 t ih => simp only [removeKey, sumKeyBytes]; (repeat' split) <;> simp_all [sumKeyBytes] <;> omega
grind_pattern Z58 => sumKeyBytes  (removeKey kid0 l)
theorem Z59 (l : List KeyObj) : NoDupKeyId l ↔ l.Pairwise (fun uu vv => uu.keyId ≠ vv.keyId) := by
  induction l with
  | nil => simp [NoDupKeyId]
  | cons a t ih => first | (simp only [NoDupKeyId, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupKeyId]
    | cons c u =>
      simp only [NoDupKeyId] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem Z60 (l m : List KeyObj) (h : m.Sublist l) (h2 : NoDupKeyId l) : NoDupKeyId m := by
  rw [Z59] at *; exact h2.sublist h
theorem Z61 (l : List KeyObj) (h : NoDupKeyId l) : NoDupKeyId l.tail := Z60 _ _ (List.tail_sublist _) h
theorem Z62 (l : List KeyObj) (h : NoDupKeyId l) : NoDupKeyId l.dropLast := Z60 _ _ (List.dropLast_sublist _) h
theorem Z63 (kid0 : Nat) (l : List KeyObj) : (removeKey kid0 l).Sublist l := by
  induction l with
  | nil => simp [removeKey]
  | cons a0 t ih => simp only [removeKey]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem Z64 (kid0 : Nat) (l : List KeyObj) (h : NoDupKeyId l) : NoDupKeyId (removeKey kid0 l) := Z60 _ _ (Z63 kid0 l) h
theorem fx (k : Nat) (l : List KeyObj) (c : KeyObj) (h : findKey k l = some c) : c ∈ l ∧ c.keyId = k := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [findKey] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem ux (k : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (c : KeyObj) (h : findKey k l = some c) (x : KeyObj) (hx : x ∈ updateKey k f l) : x = f c ∨ x ∈ l := by
  induction l with
  | nil => simp [updateKey] at hx
  | cons a t ih => simp only [findKey] at h; simp only [updateKey] at hx; split at h
                   · rename_i d; rw [if_pos d] at hx; cases h; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inl g
                     · exact Or.inr (by simp [g])
                   · rename_i d; rw [if_neg d] at hx; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inr (by simp [g])
                     · rcases ih h g with q | q
                       · exact Or.inl q
                       · exact Or.inr (by simp [q])
theorem rx (k : Nat) (l : List KeyObj) (x : KeyObj) (hx : x ∈ removeKey k l) : x ∈ l := by
  induction l with
  | nil => simp [removeKey] at hx
  | cons a t ih => simp only [removeKey] at hx; split at hx
                   · simp [hx]
                   · rcases List.mem_cons.1 hx with g | g
                     · simp [g]
                     · simp [ih g]
def PP (k : Nat) (s : KeyringState) : Prop := k < s.nextKeyId ∧ ∀ x ∈ s.keys, x.keyId = k → x.state = .revoked ∨ x.state = .invalidated
theorem pu (k j : Nat) (s : KeyringState) (h : PP k s) (c : KeyObj) (e : findKey j s.keys = some c) (f : KeyObj → KeyObj) (h1 : (f c).keyId = c.keyId) (h2 : (c.state = .revoked ∨ c.state = .invalidated) → ((f c).state = .revoked ∨ (f c).state = .invalidated)) : ∀ x ∈ updateKey j f s.keys, x.keyId = k → x.state = .revoked ∨ x.state = .invalidated := by
  intro x hx hk; rcases ux _ _ _ _ e x hx with g | g
  · subst g; exact h2 (h.2 c (fx _ _ _ e).1 (by rw [← h1]; exact hk))
  · exact h.2 x g hk
theorem ps (k : Nat) (s : KeyringState) (op : KeyringOp) (h : PP k s) : PP k (stepKeyring s op) := by
  cases op <;> simp only [stepKeyring] <;> (repeat' split) <;> first
    | exact h
    | (refine ⟨by have := h.1; simp only; omega, fun x hx hk => ?_⟩; rcases List.mem_cons.1 hx with g | g
       · have := h.1; rw [g] at hk; simp only at hk; omega
       · exact h.2 x g hk)
    | exact ⟨h.1, pu k _ s h _ (by assumption) _ rfl (by first | exact id | (intro _; simp; done) | (intro q; simp_all))⟩
    | exact ⟨h.1, fun x hx hk => h.2 x (rx _ _ _ hx) hk⟩
theorem pr (k : Nat) (ops : List KeyringOp) : ∀ s, PP k s → PP k (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (ps k s a h)
theorem su (k : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (c : KeyObj) (h : findKey k l = some c) : sumKeyBytes (updateKey k f l) + keyBytes c = sumKeyBytes l + keyBytes (f c) := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [findKey] at h; simp only [updateKey]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [sumKeyBytes]; omega
                   · rename_i d; rw [if_neg d]; simp only [sumKeyBytes]; have := ih h; omega

set_option maxHeartbeats 0 in
theorem Z65 (s : KeyringState) (op : KeyringOp) (h : ValidKeyring s) : ValidKeyring (stepKeyring s op) := by
  simp only [ValidKeyring] at h
  cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKeyring]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind []
  · grind [NoDupKeyId, Z18, Z19, Z29, Z61, Z62]
  · grind []
  · grind []
  · grind []
  · have q := h.2.2.2.2.2.2.1; simp only [sumKeyBytes, keyBytes]; omega
  · grind []
  · grind []
  · omega
  · omega
  · grind [findKey, updateKey, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z18, Z19, Z20, Z21, Z29, Z31, Z38, Z43, Z44, Z47, Z49, Z61, Z62]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · rename_i j pb _ k e c; simp at c
    have u := su j (fun x => { keyId := x.keyId, descBytes := x.descBytes, payloadBytes := pb, refs := x.refs, state := KeyState.instantiated }) _ _ e; have q := h.2.2.2.2.2.2.1
    have p := (h.2.2.2.1 k (fx _ _ _ e).1).2.2 c.1; simp only [keyBytes] at u; omega
  · grind [findKey, Z0, Z1, Z2, Z20, Z21, Z49]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · omega
  · grind [findKey, updateKey, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z18, Z19, Z20, Z21, Z29, Z31, Z38, Z43, Z44, Z47, Z49, Z61, Z62]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · have e := ‹findKey _ s.keys = some _›; have u := su _ (fun x => { keyId := x.keyId, descBytes := x.descBytes, payloadBytes := x.payloadBytes, refs := x.refs + 1, state := x.state }) _ _ e; have q := h.2.2.2.2.2.2.1; simp only [keyBytes] at u; omega
  · omega
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · omega
  · grind [findKey, updateKey, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z18, Z19, Z20, Z21, Z29, Z31, Z38, Z43, Z44, Z47, Z49, Z61, Z62]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · have e := ‹findKey _ s.keys = some _›; have u := su _ (fun x => { keyId := x.keyId, descBytes := x.descBytes, payloadBytes := x.payloadBytes, refs := x.refs - 1, state := x.state }) _ _ e; have q := h.2.2.2.2.2.2.1; simp only [keyBytes] at u; omega
  · omega
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · omega
  · grind [findKey, updateKey, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z18, Z19, Z20, Z21, Z29, Z31, Z38, Z43, Z44, Z47, Z49, Z61, Z62]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · have e := ‹findKey _ s.keys = some _›; have u := su _ (fun x => { keyId := x.keyId, descBytes := x.descBytes, payloadBytes := x.payloadBytes, refs := x.refs, state := KeyState.revoked }) _ _ e; have q := h.2.2.2.2.2.2.1; simp only [keyBytes] at u; omega
  · omega
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · omega
  · grind [findKey, updateKey, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z12, Z13, Z18, Z19, Z20, Z21, Z29, Z31, Z38, Z43, Z44, Z47, Z49, Z61, Z62]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · have e := ‹findKey _ s.keys = some _›; have u := su _ (fun x => { keyId := x.keyId, descBytes := x.descBytes, payloadBytes := x.payloadBytes, refs := x.refs, state := KeyState.invalidated }) _ _ e; have q := h.2.2.2.2.2.2.1; simp only [keyBytes] at u; omega
  · omega
  · grind [findKey, updateKey, Z0, Z1, Z2, Z4, Z5, Z6, Z12, Z20, Z21, Z38, Z43, Z44, Z49]
  · omega
  · omega
  · grind [findKey, removeKey, NoDupKeyId, Z0, Z1, Z2, Z3, Z11, Z14, Z15, Z16, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z26, Z27, Z29, Z33, Z49, Z55, Z61, Z62, Z64]
  · grind [findKey, removeKey, Z0, Z1, Z2, Z11, Z14, Z20, Z21, Z22, Z23, Z24, Z26, Z49]
  · grind [findKey, removeKey, Z0, Z1, Z2, Z11, Z14, Z20, Z21, Z22, Z23, Z24, Z26, Z49]
  · omega
  · grind [keyBytes, findKey, removeKey, sumKeyBytes, Z0, Z1, Z2, Z9, Z10, Z11, Z14, Z17, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z34, Z35, Z49]
  · omega
  · grind [findKey, removeKey, Z0, Z1, Z2, Z11, Z14, Z20, Z21, Z22, Z23, Z24, Z26, Z49]
theorem Z66 (ops : List KeyringOp) : ∀ s, ValidKeyring s → ValidKeyring (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (Z65 s a h)
theorem Z67 (mKeys mBytes : Nat) : ValidKeyring (initKeyring mKeys mBytes) := by
  first | (simp [ValidKeyring, initKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]; done) | grind [ValidKeyring, initKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64] | (simp [ValidKeyring, initKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]; omega)
theorem Z68 (mKeys mBytes : Nat) (ops : List KeyringOp) : ValidKeyring (runKeyring (initKeyring mKeys mBytes) ops) := Z66 ops _ (Z67 mKeys mBytes)
grind_pattern Z68 => runKeyring (initKeyring mKeys mBytes) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z66)); apply And.intro) | intro _)
  · (with_reducible apply Z66; first | (simp [ValidKeyring, initKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]; done) | grind [ValidKeyring, initKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64] | (simp [ValidKeyring, initKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]))
  · grind [ValidKeyring, stepKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]
  · grind [ValidKeyring, stepKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]
  · rename_i s ops k c v e hs c2 e2
    have q := fx _ _ _ e
    have un : ∀ l : List KeyObj, NoDupKeyId l → c ∈ l → ∀ x ∈ l, x.keyId = k → x = c := by
      intro l; induction l with
      | nil => intro _ hy; simp at hy
      | cons a t ih => intro n p x hx hk; rcases List.mem_cons.1 p with g | g <;> rcases List.mem_cons.1 hx with g2 | g2
                       · rw [g, g2]
                       · subst g; exact absurd (by rw [q.2, hk]) (n.1 x g2)
                       · subst g2; exact absurd (by rw [q.2, hk]) (n.1 c g)
                       · exact ih n.2 g x g2 hk
    have p : PP k s := ⟨by rw [← q.2]; exact (v.2.2.2.1 c q.1).1, fun x hx hk => by rw [un _ v.2.2.1 q.1 x hx hk]; exact hs⟩
    have r := pr k ops s p; have q2 := fx _ _ _ e2
    exact r.2 c2 q2.1 q2.2
  · grind [ValidKeyring, stepKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]
  · grind [ValidKeyring, stepKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]
  · grind [ValidKeyring, stepKeyring, keyBytes, findKey, updateKey, removeKey, sumKeyBytes, NoDupKeyId, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z29, Z31, Z33, Z34, Z35, Z38, Z43, Z44, Z47, Z49, Z55, Z61, Z62, Z64]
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
