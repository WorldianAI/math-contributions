/-
  AutoPrize (autoprize.org), problem linux-locking-ww-mutex-ticket-acyclic
  Accepted 2026-12-31, proof id 61275, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem Z0 (k : Nat) (l : List WwCtx) (e : WwCtx) (h : getCtx k l = some e) : e ∈ l ∧ e.cid = k := by
  induction l <;> first | grind [getCtx] | grind (splits := 20) [getCtx, Option.isSome]
theorem Z1 (k : Nat) (l : List WwCtx) (h : getCtx k l = none) : ∀ e ∈ l, e.cid ≠ k := by
  induction l <;> first | grind [getCtx] | grind (splits := 20) [getCtx, Option.isSome]
theorem Z2 (k : Nat) (l : List WwCtx) (h : (getCtx k l).isSome = false) : getCtx k l = none := by
  induction l <;> first | grind [getCtx, Option.isSome] | grind (splits := 20) [getCtx, Option.isSome, Option.isSome]
theorem Z3 (k : Nat) (fn : WwCtx → WwCtx) (l : List WwCtx) (x : WwCtx) (h : x ∈ mapCtx k fn l) : x ∈ l ∨ ∃ e, getCtx k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getCtx, mapCtx] | grind (splits := 20) [getCtx, mapCtx, Option.isSome]
theorem Z4 (k : Nat) (fn : WwCtx → WwCtx) (l : List WwCtx) (hf : ∀ e, (fn e).cid = e.cid) : getCtx k (mapCtx k fn l) = (getCtx k l).map fn := by
  induction l <;> first | grind [getCtx, mapCtx] | grind (splits := 20) [getCtx, mapCtx, Option.isSome]
theorem Z5 (k j : Nat) (fn : WwCtx → WwCtx) (l : List WwCtx) (hf : ∀ e, (fn e).cid = e.cid) (h : j ≠ k) : getCtx j (mapCtx k fn l) = getCtx j l := by
  induction l <;> first | grind [getCtx, mapCtx] | grind (splits := 20) [getCtx, mapCtx, Option.isSome]
theorem Z6 (k : Nat) (fn : WwCtx → WwCtx) (l : List WwCtx) (e : WwCtx) (h : getCtx k l = some e) : sumAcquired (mapCtx k fn l) + (e.acquired) = sumAcquired l + ((fn e).acquired) := by
  induction l <;> first | grind [getCtx, mapCtx, sumAcquired] | grind (splits := 20) [getCtx, mapCtx, sumAcquired, Option.isSome]
theorem Z7 (k : Nat) (l : List WwCtx) (e : WwCtx) (h : getCtx k l = some e) : (e.acquired) ≤ sumAcquired l := by
  induction l <;> first | grind [getCtx, sumAcquired] | grind (splits := 20) [getCtx, sumAcquired, Option.isSome]
theorem Z8 (k : Nat) (l : List WwMutex) (e : WwMutex) (h : getMutex k l = some e) : e ∈ l ∧ e.mid = k := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem Z9 (k : Nat) (l : List WwMutex) (h : getMutex k l = none) : ∀ e ∈ l, e.mid ≠ k := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem Z10 (k : Nat) (l : List WwMutex) (h : (getMutex k l).isSome = false) : getMutex k l = none := by
  induction l <;> first | grind [getMutex, Option.isSome] | grind (splits := 20) [getMutex, Option.isSome, Option.isSome]
theorem Z11 (k : Nat) (fn : WwMutex → WwMutex) (l : List WwMutex) (x : WwMutex) (h : x ∈ mapMutex k fn l) : x ∈ l ∨ ∃ e, getMutex k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getMutex, mapMutex] | grind (splits := 20) [getMutex, mapMutex, Option.isSome]
theorem Z12 (k : Nat) (fn : WwMutex → WwMutex) (l : List WwMutex) (hf : ∀ e, (fn e).mid = e.mid) : getMutex k (mapMutex k fn l) = (getMutex k l).map fn := by
  induction l <;> first | grind [getMutex, mapMutex] | grind (splits := 20) [getMutex, mapMutex, Option.isSome]
theorem Z13 (k j : Nat) (fn : WwMutex → WwMutex) (l : List WwMutex) (hf : ∀ e, (fn e).mid = e.mid) (h : j ≠ k) : getMutex j (mapMutex k fn l) = getMutex j l := by
  induction l <;> first | grind [getMutex, mapMutex] | grind (splits := 20) [getMutex, mapMutex, Option.isSome]
theorem Z14 (k : Nat) (fn : WwMutex → WwMutex) (l : List WwMutex) (e : WwMutex) (h : getMutex k l = some e) : countOwned (mapMutex k fn l) + ((if e.owner.isSome then 1 else 0)) = countOwned l + ((if (fn e).owner.isSome then 1 else 0)) := by
  induction l <;> first | grind [getMutex, mapMutex, countOwned] | grind (splits := 20) [getMutex, mapMutex, countOwned, Option.isSome]
theorem Z15 (k : Nat) (l : List WwMutex) (e : WwMutex) (h : getMutex k l = some e) : ((if e.owner.isSome then 1 else 0)) ≤ countOwned l := by
  induction l <;> first | grind [getMutex, countOwned] | grind (splits := 20) [getMutex, countOwned, Option.isSome]
theorem Z16 (k : Nat) (fn : WwCtx → WwCtx) (l : List WwCtx) : (mapCtx k fn l).length = l.length := by
  induction l <;> first | grind [mapCtx] | grind (splits := 20) [mapCtx, Option.isSome]
theorem Z17 (k : Nat) (fn : WwMutex → WwMutex) (l : List WwMutex) : (mapMutex k fn l).length = l.length := by
  induction l <;> first | grind [mapMutex] | grind (splits := 20) [mapMutex, Option.isSome]
theorem Z18 (l m : List WwCtx) : sumAcquired (l ++ m) = sumAcquired l + sumAcquired m := by
  induction l <;> first | grind [sumAcquired] | grind (splits := 20) [sumAcquired, Option.isSome]
theorem Z19 (l m : List WwMutex) : countOwned (l ++ m) = countOwned l + countOwned m := by
  induction l <;> first | grind [countOwned] | grind (splits := 20) [countOwned, Option.isSome]
theorem Z20 (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z21 (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z22 (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z23 (cid : Nat) (l : List WwCtx) (x : WwCtx) (h : getCtx cid l = some x) : x ∈ l ∧ (x.cid == cid) := by
  induction l <;> first | grind [getCtx] | grind (splits := 20) [getCtx, Option.isSome]
theorem Z24 (cid : Nat) (l : List WwCtx) (h : getCtx cid l = none) : ∀ x ∈ l, ¬(x.cid == cid) := by
  induction l <;> first | grind [getCtx] | grind (splits := 20) [getCtx, Option.isSome]
theorem Z25 (mid : Nat) (l : List WwMutex) (x : WwMutex) (h : getMutex mid l = some x) : x ∈ l ∧ (x.mid == mid) := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem Z26 (mid : Nat) (l : List WwMutex) (h : getMutex mid l = none) : ∀ x ∈ l, ¬(x.mid == mid) := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem Z27 (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem Z28 (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem Z29 (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem Z30 (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem Z31  (l m : List WwCtx) : sumAcquired  (l ++ m) = sumAcquired  l + sumAcquired  m := by
  induction l <;> first | grind [sumAcquired] | grind (splits := 20) [sumAcquired, Option.isSome]
theorem Z32  (l m : List WwMutex) : countOwned  (l ++ m) = countOwned  l + countOwned  m := by
  induction l <;> first | grind [countOwned] | grind (splits := 20) [countOwned, Option.isSome]
theorem Z33 (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem Z34 (a : WwCtx) (l : List WwCtx) (h : NoDupNat (l.map (·.cid))) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : NoDupNat ((l ++ [a]).map (·.cid)) := by
  rw [Z33] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z35 (cid : Nat) (f : WwCtx → WwCtx) (l : List WwCtx) (hf_f : ∀ x, (f x).cid = x.cid) : ((mapCtx cid f l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [mapCtx]
  | cons a0 t ih =>
    simp only [mapCtx, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z36 (cid : Nat) (f : WwCtx → WwCtx) (l : List WwCtx) (hf_f : ∀ x, (f x).cid = x.cid) (h : NoDupNat (l.map (·.cid))) : NoDupNat ((mapCtx cid f l).map (·.cid)) := by
  rw [Z33] at h ⊢; exact h.sublist (Z35 cid f l hf_f)
theorem Z37 (a : WwCtx) (l : List WwCtx) (h : NoDupNat (l.map (·.stamp))) (h2 : ∀ x ∈ l, x.stamp ≠ a.stamp) : NoDupNat ((l ++ [a]).map (·.stamp)) := by
  rw [Z33] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z38 (cid : Nat) (f : WwCtx → WwCtx) (l : List WwCtx) (hf_f : ∀ x, (f x).stamp = x.stamp) : ((mapCtx cid f l).map (·.stamp)).Sublist (l.map (·.stamp)) := by
  induction l with
  | nil => simp [mapCtx]
  | cons a0 t ih =>
    simp only [mapCtx, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z39 (cid : Nat) (f : WwCtx → WwCtx) (l : List WwCtx) (hf_f : ∀ x, (f x).stamp = x.stamp) (h : NoDupNat (l.map (·.stamp))) : NoDupNat ((mapCtx cid f l).map (·.stamp)) := by
  rw [Z33] at h ⊢; exact h.sublist (Z38 cid f l hf_f)
theorem Z40 (a : WwMutex) (l : List WwMutex) (h : NoDupNat (l.map (·.mid))) (h2 : ∀ x ∈ l, x.mid ≠ a.mid) : NoDupNat ((l ++ [a]).map (·.mid)) := by
  rw [Z33] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem Z41 (mid : Nat) (f : WwMutex → WwMutex) (l : List WwMutex) (hf_f : ∀ x, (f x).mid = x.mid) : ((mapMutex mid f l).map (·.mid)).Sublist (l.map (·.mid)) := by
  induction l with
  | nil => simp [mapMutex]
  | cons a0 t ih =>
    simp only [mapMutex, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem Z42 (mid : Nat) (f : WwMutex → WwMutex) (l : List WwMutex) (hf_f : ∀ x, (f x).mid = x.mid) (h : NoDupNat (l.map (·.mid))) : NoDupNat ((mapMutex mid f l).map (·.mid)) := by
  rw [Z33] at h ⊢; exact h.sublist (Z41 mid f l hf_f)
theorem Z43  (k0 : Nat) (l0 : List WwCtx) (e0 : WwCtx) (h : getCtx k0 l0 = some e0) : e0.acquired ≤ sumAcquired l0 := by
  induction l0 with
  | nil => simp [getCtx] at h
  | cons a0 t0 ih =>
    simp only [getCtx] at h; split at h
    · cases h; simp only [sumAcquired]; omega
    · have := ih h; simp only [sumAcquired]; omega
theorem Z44  (k0 : Nat) (l0 : List WwMutex) (e0 : WwMutex) (h : getMutex k0 l0 = some e0) : (if e0.owner.isSome then 1 else 0) ≤ countOwned l0 := by
  induction l0 with
  | nil => simp [getMutex] at h
  | cons a0 t0 ih =>
    simp only [getMutex] at h; split at h
    · cases h; simp only [countOwned]; omega
    · have := ih h; simp only [countOwned]; omega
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
theorem Z46 (l : List WwCtx) (hn : NoDupNat (l.map (·.cid))) (x y : WwCtx) (hx : x ∈ l) (hy : y ∈ l) (e : x.cid = y.cid) : x = y := by
  rw [Z33] at hn; exact Z45 _ l hn x y hx hy e
theorem Z52 (l : List WwMutex) (hn : NoDupNat (l.map (·.mid))) (x y : WwMutex) (hx : x ∈ l) (hy : y ∈ l) (e : x.mid = y.mid) : x = y := by
  rw [Z33] at hn; exact Z45 _ l hn x y hx hy e
theorem Z54 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (x : WwCtx) (h : x ∈ mapCtx cid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cid = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCtx] at h
  | cons a0 t ih => simp only [mapCtx] at h; grind
theorem Z55 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (h : ∀ y ∈ l, y.cid ≠ cid0) : mapCtx cid0 f0 l = l := by
  induction l with
  | nil => simp [mapCtx]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapCtx, *]
theorem Z56 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (hf : ∀ y, (f0 y).cid = y.cid) (hn : (l.map (·.cid)).Nodup) (x : WwCtx) (h : x ∈ mapCtx cid0 f0 l) : (x ∈ l ∧ x.cid ≠ cid0) ∨ ∃ y ∈ l, y.cid = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCtx] at h
  | cons a0 t ih => have hz := Z55 cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapCtx] at h; grind
theorem Z57  (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (e : WwCtx) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : sumAcquired  (mapCtx cid0 f0 l) + sumAcquired  [e] = sumAcquired  l + sumAcquired  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z55 cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [mapCtx, sumAcquired, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [mapCtx, sumAcquired, c] at *; omega
theorem Z58  (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (e : WwCtx) (hn : NoDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : sumAcquired  (mapCtx cid0 f0 l) + sumAcquired  [e] = sumAcquired  l + sumAcquired  [f0 e] := by
  rw [Z33] at hn; exact Z57 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z58 => sumAcquired  (mapCtx cid0 f0 l), e ∈ l
theorem Z59 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (hf : ∀ y, (f0 y).cid = y.cid) : getCtx cid0 (mapCtx cid0 f0 l) = (getCtx cid0 l).map f0 := by
  induction l with
  | nil => simp [mapCtx, getCtx]
  | cons a0 t ih => by_cases c : a0.cid = cid0 <;> simp [mapCtx, getCtx, c, hf, ih]
theorem Z60 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (j : Nat) (hf : ∀ y, (f0 y).cid = y.cid) (hj : j ≠ cid0) : getCtx j (mapCtx cid0 f0 l) = getCtx j l := by
  induction l with
  | nil => simp [mapCtx, getCtx]
  | cons a0 t ih => by_cases c : a0.cid = cid0 <;> by_cases c2 : a0.cid = j <;> first | (simp [mapCtx, getCtx, c, c2, hf, ih]; done) | (simp [mapCtx, getCtx, c, c2, hf, ih] <;> simp_all; done) | grind [mapCtx, getCtx]
theorem Z61 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (y : WwCtx) (hn : NoDupNat (l.map (·.cid))) (h : y ∈ l) : (y ∈ mapCtx cid0 f0 l ∧ y.cid ≠ cid0) ∨ (f0 y ∈ mapCtx cid0 f0 l ∧ y.cid = cid0) := by
  rw [Z33] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z55 cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cid = cid0
      · exact Or.inr ⟨by simp [mapCtx, c], c⟩
      · exact Or.inl ⟨by simp [mapCtx, c], c⟩
    · by_cases c : a0.cid = cid0
      · have e : y.cid ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapCtx, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapCtx, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapCtx, c, q.1], q.2⟩
grind_pattern Z61 => mapCtx cid0 f0 l, y ∈ l
theorem Z62 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (e x : WwCtx) (hf : ∀ y, (f0 y).cid = y.cid) (hn : NoDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) (h : x ∈ mapCtx cid0 f0 l) : (x ∈ l ∧ x.cid ≠ cid0) ∨ x = f0 e := by
  have q := hn; rw [Z33] at q
  rcases Z56 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z46 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z62 => x ∈ mapCtx cid0 f0 l, e ∈ l
theorem Z63 (cid0 : Nat) (f0 : WwCtx → WwCtx) (l : List WwCtx) (hf : ∀ y, (f0 y).cid = y.cid) (hn : NoDupNat (l.map (·.cid))) (x : WwCtx) (h : x ∈ mapCtx cid0 f0 l) : (x ∈ l ∧ x.cid ≠ cid0) ∨ ∃ y ∈ l, y.cid = cid0 ∧ x = f0 y := by
  rw [Z33] at hn; exact Z56 (hf := hf) (hn := hn) (h := h) ..
theorem Z64 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (x : WwMutex) (h : x ∈ mapMutex mid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.mid = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapMutex] at h
  | cons a0 t ih => simp only [mapMutex] at h; grind
theorem Z65 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (h : ∀ y ∈ l, y.mid ≠ mid0) : mapMutex mid0 f0 l = l := by
  induction l with
  | nil => simp [mapMutex]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapMutex, *]
theorem Z66 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (hf : ∀ y, (f0 y).mid = y.mid) (hn : (l.map (·.mid)).Nodup) (x : WwMutex) (h : x ∈ mapMutex mid0 f0 l) : (x ∈ l ∧ x.mid ≠ mid0) ∨ ∃ y ∈ l, y.mid = mid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapMutex] at h
  | cons a0 t ih => have hz := Z65 mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapMutex] at h; grind
theorem Z67  (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (e : WwMutex) (hn : (l.map (·.mid)).Nodup) (hm : e ∈ l) (hk : e.mid = mid0) : countOwned  (mapMutex mid0 f0 l) + countOwned  [e] = countOwned  l + countOwned  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := Z65 mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [mapMutex, countOwned, w, hk]; try omega
    · have := i g; have c : ¬ (a0.mid = mid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [mapMutex, countOwned, c] at *; omega
theorem Z68  (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (e : WwMutex) (hn : NoDupNat (l.map (·.mid))) (hm : e ∈ l) (hk : e.mid = mid0) : countOwned  (mapMutex mid0 f0 l) + countOwned  [e] = countOwned  l + countOwned  [f0 e] := by
  rw [Z33] at hn; exact Z67 (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern Z68 => countOwned  (mapMutex mid0 f0 l), e ∈ l
theorem Z69 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (hf : ∀ y, (f0 y).mid = y.mid) : getMutex mid0 (mapMutex mid0 f0 l) = (getMutex mid0 l).map f0 := by
  induction l with
  | nil => simp [mapMutex, getMutex]
  | cons a0 t ih => by_cases c : a0.mid = mid0 <;> simp [mapMutex, getMutex, c, hf, ih]
theorem Z70 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (j : Nat) (hf : ∀ y, (f0 y).mid = y.mid) (hj : j ≠ mid0) : getMutex j (mapMutex mid0 f0 l) = getMutex j l := by
  induction l with
  | nil => simp [mapMutex, getMutex]
  | cons a0 t ih => by_cases c : a0.mid = mid0 <;> by_cases c2 : a0.mid = j <;> first | (simp [mapMutex, getMutex, c, c2, hf, ih]; done) | (simp [mapMutex, getMutex, c, c2, hf, ih] <;> simp_all; done) | grind [mapMutex, getMutex]
theorem Z71 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (y : WwMutex) (hn : NoDupNat (l.map (·.mid))) (h : y ∈ l) : (y ∈ mapMutex mid0 f0 l ∧ y.mid ≠ mid0) ∨ (f0 y ∈ mapMutex mid0 f0 l ∧ y.mid = mid0) := by
  rw [Z33] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := Z65 mid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mid = mid0
      · exact Or.inr ⟨by simp [mapMutex, c], c⟩
      · exact Or.inl ⟨by simp [mapMutex, c], c⟩
    · by_cases c : a0.mid = mid0
      · have e : y.mid ≠ mid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapMutex, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapMutex, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapMutex, c, q.1], q.2⟩
grind_pattern Z71 => mapMutex mid0 f0 l, y ∈ l
theorem Z72 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (e x : WwMutex) (hf : ∀ y, (f0 y).mid = y.mid) (hn : NoDupNat (l.map (·.mid))) (hm : e ∈ l) (hk : e.mid = mid0) (h : x ∈ mapMutex mid0 f0 l) : (x ∈ l ∧ x.mid ≠ mid0) ∨ x = f0 e := by
  have q := hn; rw [Z33] at q
  rcases Z66 (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, Z52 l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern Z72 => x ∈ mapMutex mid0 f0 l, e ∈ l
theorem Z73 (mid0 : Nat) (f0 : WwMutex → WwMutex) (l : List WwMutex) (hf : ∀ y, (f0 y).mid = y.mid) (hn : NoDupNat (l.map (·.mid))) (x : WwMutex) (h : x ∈ mapMutex mid0 f0 l) : (x ∈ l ∧ x.mid ≠ mid0) ∨ ∃ y ∈ l, y.mid = mid0 ∧ x = f0 y := by
  rw [Z33] at hn; exact Z66 (hf := hf) (hn := hn) (h := h) ..
theorem Z74 (cid0 : Nat) (l : List WwCtx) (e : WwCtx) (h : getCtx cid0 l = some e) : e ∈ l ∧ (e.cid == cid0) := by
  induction l generalizing e with
  | nil => simp [getCtx] at h
  | cons a0 t ih => first | grind [getCtx] | (simp only [getCtx] at h; (repeat' split at h) <;> grind)
grind_pattern Z74 => getCtx cid0 l, some e
theorem Z75 (cid0 : Nat) (l : List WwCtx) (e : WwCtx) (h : getCtx cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCtx] at h
  | cons a0 t ih => first | grind [getCtx] | (simp only [getCtx] at h; (repeat' split at h) <;> grind)
theorem Z76 (mid0 : Nat) (l : List WwMutex) (e : WwMutex) (h : getMutex mid0 l = some e) : e ∈ l ∧ (e.mid == mid0) := by
  induction l generalizing e with
  | nil => simp [getMutex] at h
  | cons a0 t ih => first | grind [getMutex] | (simp only [getMutex] at h; (repeat' split at h) <;> grind)
grind_pattern Z76 => getMutex mid0 l, some e
theorem Z77 (mid0 : Nat) (l : List WwMutex) (e : WwMutex) (h : getMutex mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getMutex] at h
  | cons a0 t ih => first | grind [getMutex] | (simp only [getMutex] at h; (repeat' split at h) <;> grind)
theorem Z78 (mid0 : Nat) (l : List WwCtx) (e : WwCtx) (h : pickOldestWaiter mid0 l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickOldestWaiter] at h
  | cons a0 t ih => first | grind [pickOldestWaiter] | (simp only [pickOldestWaiter] at h; (repeat' split at h) <;> grind)
grind_pattern Z78 => pickOldestWaiter mid0 l, some e
theorem Z79 (mid0 : Nat) (l : List WwCtx) (e : WwCtx) (h : pickOldestWaiter mid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickOldestWaiter] at h
  | cons a0 t ih => first | grind [pickOldestWaiter] | (simp only [pickOldestWaiter] at h; (repeat' split at h) <;> grind)
theorem Z80  (l : List WwCtx) (e : WwCtx) (h : e ∈ l) : sumAcquired  [e] ≤ sumAcquired  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumAcquired]; omega
                    · have := ih g; simp only [sumAcquired] at *; omega
grind_pattern Z80 => sumAcquired  l, e ∈ l
theorem Z81  (l : List WwMutex) (e : WwMutex) (h : e ∈ l) : countOwned  [e] ≤ countOwned  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countOwned]; omega
                    · have := ih g; simp only [countOwned] at *; omega
grind_pattern Z81 => countOwned  l, e ∈ l
theorem Z82 (mid0 : Nat) (l : List WwCtx) : (pickOldestWaiter mid0 l = none → ∀ x1 ∈ l, ¬ (x1.blockedOn == some mid0)) ∧ ∀ b1, pickOldestWaiter mid0 l = some b1 → (∃ x1 ∈ l, (x1.blockedOn == some mid0) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (x1.blockedOn == some mid0) → b1.stamp ≤ x1.stamp := by
  induction l with
  | nil => simp [pickOldestWaiter]
  | cons a t ih => simp only [pickOldestWaiter]; constructor <;> grind
theorem Z83 (mid0 : Nat) (l : List WwCtx) (b1 : WwCtx) (h : pickOldestWaiter mid0 l = some b1) : ∃ x1 ∈ l, (x1.blockedOn == some mid0) ∧ b1 = x1 := ((Z82 mid0 l).2 b1 h).1
theorem Z84 (mid0 : Nat) (l : List WwCtx) (b1 : WwCtx) (h : pickOldestWaiter mid0 l = some b1) (x1 : WwCtx) (h1 : x1 ∈ l) (h2 : x1.blockedOn == some mid0) : b1.stamp ≤ x1.stamp := ((Z82 mid0 l).2 b1 h).2 x1 h1 h2
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
def cn (g : WwCtx → Nat) : List WwCtx → Nat | [] => 0 | b :: r => g b + cn g r
theorem ku (i : Nat) (f : WwCtx → WwCtx) (l : List WwCtx) (p : WwCtx) (h : getCtx i l = some p) (n : NoDupNat (l.map (·.cid))) (hk : (f p).cid = p.cid) : (p ∈ l ∧ p.cid = i) ∧ (mapCtx i f l).map (·.cid) = l.map (·.cid) ∧ (∀ x ∈ mapCtx i f l, x = f p ∨ (x ∈ l ∧ x.cid ≠ i)) ∧ (∀ g : WwCtx → Nat, cn g (mapCtx i f l) + g p = cn g l + g (f p)) ∧ getCtx i (mapCtx i f l) = some (f p) ∧ f p ∈ mapCtx i f l ∧ ∀ y ∈ l, y.cid ≠ i → y ∈ mapCtx i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCtx] at h; simp only [mapCtx]; split at h
    · rename_i z; cases h; have z' : p.cid = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getCtx]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.cid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getCtx]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List WwCtx) (h : NoDupNat (l.map (·.cid))) (d : WwCtx) (m : d ∈ l) : getCtx d.cid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getCtx]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem gn (i : Nat) (l : List WwCtx) (h : getCtx i l = none) : ∀ r ∈ l, r.cid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getCtx] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List WwCtx) (h : getCtx i l = none) : i ∉ l.map (·.cid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
def v_cn (g : WwMutex → Nat) : List WwMutex → Nat | [] => 0 | b :: r => g b + v_cn g r
theorem v_ca (g : WwMutex → Nat) (l : List WwMutex) (x : WwMutex) : v_cn g (l ++ [x]) = v_cn g l + g x := by
  induction l with
  | nil => simp [v_cn]
  | cons a t ih => simp only [List.cons_append, v_cn, ih]; omega
theorem v_ku (i : Nat) (f : WwMutex → WwMutex) (l : List WwMutex) (p : WwMutex) (h : getMutex i l = some p) (n : NoDupNat (l.map (·.mid))) (hk : (f p).mid = p.mid) : (p ∈ l ∧ p.mid = i) ∧ (mapMutex i f l).map (·.mid) = l.map (·.mid) ∧ (∀ x ∈ mapMutex i f l, x = f p ∨ (x ∈ l ∧ x.mid ≠ i)) ∧ (∀ g : WwMutex → Nat, v_cn g (mapMutex i f l) + g p = v_cn g l + g (f p)) ∧ getMutex i (mapMutex i f l) = some (f p) ∧ f p ∈ mapMutex i f l ∧ ∀ y ∈ l, y.mid ≠ i → y ∈ mapMutex i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getMutex] at h; simp only [mapMutex]; split at h
    · rename_i z; cases h; have z' : p.mid = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [v_cn]; omega, by simp only [getMutex]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.mid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [v_cn]; omega, by simp only [getMutex]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem v_mf (l : List WwMutex) (h : NoDupNat (l.map (·.mid))) (d : WwMutex) (m : d ∈ l) : getMutex d.mid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getMutex]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem v_gn (i : Nat) (l : List WwMutex) (h : getMutex i l = none) : ∀ r ∈ l, r.mid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getMutex] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem v_gk (i : Nat) (l : List WwMutex) (h : getMutex i l = none) : i ∉ l.map (·.mid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact v_gn i l h x m q
theorem mi (i : Nat) (f : WwCtx → WwCtx) (l : List WwCtx) (h : ∀ x ∈ l, x.cid ≠ i) : l.map (fun x => if x.cid = i then f x else x) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, if_neg (h a List.mem_cons_self), ih fun x m => h x (List.mem_cons_of_mem _ m)]
theorem mc (i : Nat) (f : WwCtx → WwCtx) (l : List WwCtx) (n : NoDupNat (l.map (·.cid))) : mapCtx i f l = l.map (fun x => if x.cid = i then f x else x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapCtx]; split
                   · rename_i z; have z : a.cid = i := by simpa using z
                     rw [List.map_cons, if_pos z, mi]; intro x m q; exact n.1 (List.mem_map.2 ⟨x, m, q.trans z.symm⟩)
                   · rename_i z; rw [List.map_cons, if_neg (by simpa using z), ih n.2]
theorem v_mi (i : Nat) (f : WwMutex → WwMutex) (l : List WwMutex) (h : ∀ x ∈ l, x.mid ≠ i) : l.map (fun x => if x.mid = i then f x else x) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, if_neg (h a List.mem_cons_self), ih fun x m => h x (List.mem_cons_of_mem _ m)]
theorem v_mc (i : Nat) (f : WwMutex → WwMutex) (l : List WwMutex) (n : NoDupNat (l.map (·.mid))) : mapMutex i f l = l.map (fun x => if x.mid = i then f x else x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapMutex]; split
                   · rename_i z; have z : a.mid = i := by simpa using z
                     rw [List.map_cons, if_pos z, v_mi]; intro x m q; exact n.1 (List.mem_map.2 ⟨x, m, q.trans z.symm⟩)
                   · rename_i z; rw [List.map_cons, if_neg (by simpa using z), ih n.2]
def ow (k : Nat) (m : WwMutex) : Nat := if m.owner = some k then 1 else 0
theorem c1 (g h : WwCtx → Nat) (l : List WwCtx) : cn (fun c => g c + h c) l = cn g l + cn h l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [cn, ih]; omega
theorem c2 (g h : WwCtx → Nat) (l : List WwCtx) (e : ∀ x ∈ l, g x = h x) : cn g l = cn h l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [cn, e a List.mem_cons_self, ih fun x m => e x (List.mem_cons_of_mem _ m)]
theorem c3 (l : List WwCtx) : cn (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [cn, ih]
theorem c4 (o : Nat) (l : List WwCtx) (n : NoDupNat (l.map (·.cid))) (h : ∃ c ∈ l, c.cid = o) : cn (fun c => if o = c.cid then 1 else 0) l = 1 := by
  induction l with
  | nil => obtain ⟨c, m, -⟩ := h; cases m
  | cons a t ih =>
    simp only [cn]; by_cases z : o = a.cid
    · rw [if_pos z, c2 _ (fun _ => 0) t fun x m => if_neg fun q => n.1 (List.mem_map.2 ⟨x, m, q.symm.trans z⟩), c3]
    · rw [if_neg z, ih n.2 ?_]; obtain ⟨c, m, q⟩ := h; rcases List.mem_cons.1 m with m | m
      · rw [m] at q; exact absurd q.symm z
      · exact ⟨c, m, q⟩
theorem dc (C : List WwCtx) (n : NoDupNat (C.map (·.cid))) (M : List WwMutex) (h : ∀ m ∈ M, ∀ o, m.owner = some o → ∃ c ∈ C, c.cid = o) : cn (fun c => v_cn (ow c.cid) M) C = countOwned M := by
  induction M with
  | nil => exact c3 C
  | cons a t ih =>
    simp only [v_cn, countOwned]; rw [c1, ih fun m k => h m (List.mem_cons_of_mem _ k)]; congr 1
    cases e : a.owner with
    | none => rw [c2 _ (fun _ => 0) C fun x _ => by simp only [ow, e]; rfl, c3]; rfl
    | some o => rw [c2 _ (fun c => if o = c.cid then 1 else 0) C fun x _ => by simp only [ow, e, Option.some.injEq], c4 o C n (h a List.mem_cons_self o e)]; rfl
theorem sa (l : List WwCtx) : sumAcquired l = cn (fun c => c.acquired) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumAcquired, cn, ih]
def K0 (n : Nat) (C : List WwCtx) (M : List WwMutex) : Prop := NoDupNat (C.map (·.cid)) ∧ NoDupNat (C.map (·.stamp)) ∧ NoDupNat (M.map (·.mid)) ∧ (∀ c ∈ C, 0 < c.stamp ∧ c.stamp < n) ∧ (∀ c ∈ C, c.wounded = true → c.blockedOn = none) ∧ (∀ m ∈ M, ∀ o, m.owner = some o → ∃ c ∈ C, c.cid = o) ∧
  (∀ c ∈ C, ∀ m ∈ M, c.blockedOn = some m.mid → ∃ v ∈ C, m.owner = some v.cid ∧ (v.stamp < c.stamp ∨ (v.wounded = true ∧ v.blockedOn = none))) ∧ (∀ c ∈ C, ∀ i, c.blockedOn = some i → i ∈ M.map (·.mid)) ∧ ∀ c ∈ C, c.acquired = v_cn (ow c.cid) M
def K (n : Nat) (C : List WwCtx) (M : List WwMutex) : Prop := K0 n C M ∧ 0 < n
theorem kv (s : WwState) (h : K0 s.nextStamp s.ctxs s.mutexes) : ValidWw s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun u v cu cv ⟨c, m, e1, e2, e3, e4⟩ a b => ?_, ?_⟩
  · rw [e1] at a; cases a; have q := (ku u id _ cu e1 h1 rfl).1.1; have r := (v_ku _ id _ m e3 h3 rfl).1.1
    obtain ⟨x, x1, x2, x3⟩ := h7 cu q m r e2; rw [e4] at x2; cases x2; have := mf _ h1 x x1; rw [this] at b; cases b; exact x3
  · rw [sa, c2 _ _ _ h9]; exact dc _ h1 _ h6
theorem gen (n : Nat) (C : List WwCtx) (M : List WwMutex) (h : K0 n C M) (F : WwCtx → WwCtx) (G : WwMutex → WwMutex) (f1 : ∀ x, (F x).cid = x.cid) (f2 : ∀ x, (F x).stamp = x.stamp) (g1 : ∀ x, (G x).mid = x.mid)
    (a : ∀ x ∈ C, (F x).wounded = true → (F x).blockedOn = none) (b : ∀ m ∈ M, ∀ o, (G m).owner = some o → ∃ c ∈ C, c.cid = o) (c : ∀ c ∈ C, ∀ m ∈ M, (F c).blockedOn = some m.mid → ∃ v ∈ C, (G m).owner = some v.cid ∧ (v.stamp < c.stamp ∨ ((F v).wounded = true ∧ (F v).blockedOn = none)))
    (d : ∀ c ∈ C, ∀ i, (F c).blockedOn = some i → i ∈ M.map (·.mid)) (e : ∀ c ∈ C, (F c).acquired = v_cn (ow c.cid) (M.map G)) : K0 n (C.map F) (M.map G) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have k1 : (C.map F).map (·.cid) = C.map (·.cid) := by rw [List.map_map]; exact List.map_congr_left fun x _ => f1 x
  have k2 : (C.map F).map (·.stamp) = C.map (·.stamp) := by rw [List.map_map]; exact List.map_congr_left fun x _ => f2 x
  have k3 : (M.map G).map (·.mid) = M.map (·.mid) := by rw [List.map_map]; exact List.map_congr_left fun x _ => g1 x
  refine ⟨by rw [k1]; exact h1, by rw [k2]; exact h2, by rw [k3]; exact h3, fun x m => ?_, fun x m => ?_, fun x m o q => ?_, fun x m y my q => ?_, fun x m => ?_, fun x m => ?_⟩
  · obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q, f2]; exact h4 y m
  · obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; exact a y m
  · obtain ⟨y, m, r⟩ := List.mem_map.1 m; rw [← r] at q; obtain ⟨z, mz, t⟩ := b y m o q; exact ⟨F z, List.mem_map.2 ⟨z, mz, rfl⟩, (f1 z).trans t⟩
  · obtain ⟨x', m, r⟩ := List.mem_map.1 m; obtain ⟨y', my, r'⟩ := List.mem_map.1 my; rw [← r, ← r', g1] at q
    obtain ⟨v, mv, t1, t2⟩ := c x' m y' my q; refine ⟨F v, List.mem_map.2 ⟨v, mv, rfl⟩, ?_, ?_⟩
    · rw [← r', f1]; exact t1
    · rw [← r, f2, f2]; exact t2
  · obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q, k3]; exact d y m
  · obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q, f1]; exact e y m
theorem pw (i : Nat) (l : List WwCtx) : (pickOldestWaiter i l = none → ∀ c ∈ l, c.blockedOn ≠ some i) ∧ ∀ w, pickOldestWaiter i l = some w → w ∈ l ∧ w.blockedOn = some i ∧ ∀ c ∈ l, c.blockedOn = some i → w.stamp ≤ c.stamp := by
  induction l with
  | nil => exact ⟨fun _ c m => (by cases m), fun w h => (by cases h)⟩
  | cons a t ih =>
    obtain ⟨i1, i2⟩ := ih; simp only [pickOldestWaiter]; cases e : pickOldestWaiter i t with
    | none =>
      have i1 := i1 e; (try dsimp only); by_cases z : a.blockedOn = some i
      · rw [if_pos (by simp [z])]; refine ⟨fun h => (by cases h), fun w h => ?_⟩
        cases h; refine ⟨List.mem_cons_self, z, fun c m q => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Nat.le_refl _
        · exact absurd q (i1 c m)
      · rw [if_neg (by simpa using z)]; refine ⟨fun _ c m => ?_, fun w h => (by cases h)⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; exact z
        · exact i1 c m
    | some b =>
      obtain ⟨j1, j2, j3⟩ := i2 b e; (try dsimp only); by_cases z : a.blockedOn = some i ∧ a.stamp < b.stamp
      · rw [if_pos (by simp [z.1, z.2])]; refine ⟨fun h => (by cases h), fun w h => ?_⟩
        cases h; refine ⟨List.mem_cons_self, z.1, fun c m q => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_of_lt z.2) (j3 c m q)
      · rw [if_neg (by simpa using z)]; refine ⟨fun h => (by cases h), fun w h => ?_⟩
        cases h; refine ⟨List.mem_cons_of_mem _ j1, j2, fun c m q => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m] at q ⊢; exact Nat.le_of_not_lt fun k => z ⟨q, k⟩
        · exact j3 c m q
theorem sj (l : List WwCtx) (h : NoDupNat (l.map (·.stamp))) (a b : WwCtx) (x : a ∈ l) (y : b ∈ l) (e : a.stamp = b.stamp) : a = b := by
  induction l with
  | nil => cases x
  | cons c t ih =>
    rcases List.mem_cons.1 x with x | x <;> rcases List.mem_cons.1 y with y | y
    · rw [x, y]
    · exact absurd (List.mem_map.2 ⟨b, y, by rw [← e, x]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨a, x, by rw [e, y]⟩) h.1
    · exact ih h.2 x y
theorem oc (M : List WwMutex) (n : NoDupNat (M.map (·.mid))) (i : Nat) (m : WwMutex) (e : getMutex i M = some m) (o : Option Nat) (k : Nat) : v_cn (ow k) (M.map (fun x => if x.mid = i then { x with owner := o } else x)) + ow k m = v_cn (ow k) M + if o = some k then 1 else 0 := by
  rw [← v_mc i (fun x => { x with owner := o }) M n]; exact (v_ku i (fun x => { x with owner := o }) _ m e n rfl).2.2.2.1 (ow k)
theorem sk (s : WwState) (o : WwOp) (h : K0 s.nextStamp s.ctxs s.mutexes) (h0 : 0 < s.nextStamp) : K0 (stepWw s o).nextStamp (stepWw s o).ctxs (stepWw s o).mutexes := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have U : ∀ i p, getCtx i s.ctxs = some p → ∀ x ∈ s.ctxs, x.cid = i → x = p := fun i p e x m q => by have := mf _ h1 x m; rw [q, e] at this; cases this; rfl
  have V : ∀ i p, getMutex i s.mutexes = some p → ∀ x ∈ s.mutexes, x.mid = i → x = p := fun i p e x m q => by have := v_mf _ h3 x m; rw [q, e] at this; cases this; rfl
  cases o with
  | acquireInit i =>
    simp only [stepWw]; split
    · exact h
    · rename_i z; have z := gk _ _ (oi _ (Bool.eq_false_iff.2 z))
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 z, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (fun m => by obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (h4 x m).2; (try dsimp only at q); omega), h3, fun x m => ?_, fun x m => ?_, fun m k o q => ?_, fun x m y my q => ?_, fun x m => ?_, fun x m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · have := h4 x m; (try dsimp only); omega
        · rw [List.mem_singleton.1 m]; exact ⟨h0, Nat.lt_succ_self _⟩
      · rcases List.mem_append.1 m with m | m
        · exact h5 x m
        · rw [List.mem_singleton.1 m]; exact fun _ => rfl
      · obtain ⟨c, mc, q⟩ := h6 m k o q; exact ⟨c, List.mem_append_left _ mc, q⟩
      · rcases List.mem_append.1 m with m | m
        · obtain ⟨v, mv, r⟩ := h7 x m y my q; exact ⟨v, List.mem_append_left _ mv, r⟩
        · rw [List.mem_singleton.1 m] at q; cases q
      · rcases List.mem_append.1 m with m | m
        · exact h8 x m
        · rw [List.mem_singleton.1 m]; exact fun i q => (by cases q)
      · rcases List.mem_append.1 m with m | m
        · exact h9 x m
        · rw [List.mem_singleton.1 m]; have : ∀ l : List WwMutex, (∀ m ∈ l, m.owner ≠ some i) → v_cn (ow i) l = 0 := fun l g => by
            induction l with
            | nil => rfl
            | cons a t ih => simp only [v_cn, ow]; rw [if_neg (g a List.mem_cons_self), ih fun m k => g m (List.mem_cons_of_mem _ k)]
          exact (this _ fun m k q => by obtain ⟨c, mc, r⟩ := h6 m k i q; exact z (List.mem_map.2 ⟨c, mc, r⟩)).symm
  | addMutex i =>
    simp only [stepWw]; split
    · exact h
    · rename_i z; have z := v_gk _ _ (oi _ (Bool.eq_false_iff.2 z))
      refine ⟨h1, h2, by (try dsimp only); rw [List.map_append]; exact na _ _ h3 z, h4, h5, fun m k o q => ?_, fun x m y my q => ?_, fun x m j q => by (try dsimp only); rw [List.map_append]; exact List.mem_append_left _ (h8 x m j q), fun x m => by (try dsimp only); rw [v_ca]; exact h9 x m⟩
      · rcases List.mem_append.1 k with k | k
        · exact h6 m k o q
        · rw [List.mem_singleton.1 k] at q; cases q
      · rcases List.mem_append.1 my with my | my
        · exact h7 x m y my q
        · rw [List.mem_singleton.1 my] at q; exact absurd (h8 x m i q) z
  | lockWw i j =>
    simp only [stepWw]; split
    · rename_i c m ec em; have mc1 := (ku i id _ c ec h1 rfl).1; have mm1 := (v_ku j id _ m em h3 rfl).1; split
      · exact h
      · rename_i z1; have z1 : c.blockedOn = none := oi _ (Bool.eq_false_iff.2 z1); split
        · exact h
        · rename_i z2; split
          · rename_i eo; (try dsimp only); rw [mc _ _ _ h1, v_mc _ _ _ h3]
            refine gen _ _ _ h _ _ (fun x => by (try dsimp only); split <;> rfl) (fun x => by (try dsimp only); split <;> rfl) (fun x => by (try dsimp only); split <;> rfl) (fun x mx => ?_) (fun x mx o q => ?_) (fun x mx y my q => ?_) (fun x mx => ?_) fun x mx => ?_
            · have := h5 x mx; (try dsimp only); split <;> exact this
            · (try dsimp only at q); split at q
              · cases q; exact ⟨c, mc1⟩
              · exact h6 x mx o q
            · have q : x.blockedOn = some y.mid := by revert q; (try dsimp only); split <;> exact id
              obtain ⟨v, v1, v2, v3⟩ := h7 x mx y my q; refine ⟨v, v1, ?_, ?_⟩
              · (try dsimp only); rw [if_neg]; · exact v2
                intro k; rw [V j m em y my k, eo] at v2; cases v2
              · (try dsimp only); split <;> exact v3
            · have := h8 x mx; (try dsimp only); split <;> exact this
            · have A := oc _ h3 j m em (some i) x.cid; have B := h9 x mx; simp only [ow, eo] at A; (try dsimp only); by_cases k : x.cid = i
              · rw [if_pos k]; simp [k] at A; (try dsimp only); rw [k] at B ⊢; omega
              · rw [if_neg k]; simp [Ne.symm k] at A; omega
          · rename_i oc1 eo; split
            · exact h
            · rename_i z3; have z3 : oc1 ≠ i := by simpa using z3
              split
              · exact h
              · rename_i w ew; have mw := (ku oc1 id _ w ew h1 rfl).1
                have wc : w.stamp ≠ c.stamp := fun q => by have := sj _ h2 w c mw.1 mc1.1 q; rw [this] at mw; exact z3 (mw.2.symm.trans mc1.2)
                split
                · rename_i z4; (try dsimp only)
                  have E := mc oc1 (fun x => { x with wounded := true, blockedOn := none }) _ h1
                  have N : NoDupNat ((mapCtx oc1 (fun x => { x with wounded := true, blockedOn := none }) s.ctxs).map (·.cid)) := by rw [(ku oc1 (fun x => { x with wounded := true, blockedOn := none }) _ w ew h1 rfl).2.1]; exact h1
                  rw [mc i _ _ N, E, List.map_map]; have I : s.mutexes = s.mutexes.map (fun x => x) := (List.map_id' _).symm
                  rw [I]; refine gen _ _ _ h _ _ (fun x => ?_) (fun x => ?_) (fun x => rfl) (fun x mx => ?_) h6 (fun x mx y my q => ?_) (fun x mx k q => ?_) fun x mx => ?_
                  · simp only [Function.comp]; repeat' split
                    all_goals rfl
                  · simp only [Function.comp]; repeat' split
                    all_goals rfl
                  · simp only [Function.comp]; by_cases k : x.cid = oc1
                    · simp [k, z3]
                    · by_cases k2 : x.cid = i
                      · rw [U i c ec x mx k2]; simp [mc1.2, Ne.symm z3]; simpa using z2
                      · simp [k, k2]; exact h5 x mx
                  · by_cases k : x.cid = oc1
                    · simp [Function.comp, k, z3] at q
                    · by_cases k2 : x.cid = i
                      · simp [Function.comp, k, k2, Ne.symm z3] at q; refine ⟨w, mw.1, ?_, Or.inr ?_⟩
                        · rw [V j m em y my q.symm, eo, mw.2]
                        · simp [Function.comp, mw.2, z3]
                      · simp [Function.comp, k, k2] at q; obtain ⟨v, v1, v2, v3⟩ := h7 x mx y my q; refine ⟨v, v1, v2, ?_⟩
                        by_cases l : v.cid = oc1
                        · exact Or.inr (by simp [Function.comp, l, z3])
                        · by_cases l2 : v.cid = i
                          · rw [U i c ec v v1 l2] at v3 ⊢; rcases v3 with v3 | v3
                            · exact Or.inl v3
                            · exact absurd v3.1 z2
                          · simp [Function.comp, l, l2]; exact v3
                  · by_cases k3 : x.cid = oc1
                    · simp [Function.comp, k3, z3] at q
                    · by_cases k2 : x.cid = i
                      · simp [Function.comp, k3, k2, Ne.symm z3] at q; exact List.mem_map.2 ⟨m, mm1.1, mm1.2.trans q⟩
                      · simp [Function.comp, k3, k2] at q; exact h8 x mx k q
                  · rw [List.map_id']; have := h9 x mx; simp only [Function.comp]; repeat' split
                    all_goals exact this
                · rename_i z4; (try dsimp only); rw [mc i _ _ h1]; have I : s.mutexes = s.mutexes.map (fun x => x) := (List.map_id' _).symm
                  rw [I]; refine gen _ _ _ h _ _ (fun x => by (try dsimp only); split <;> rfl) (fun x => by (try dsimp only); split <;> rfl) (fun x => rfl) (fun x mx => ?_) h6 (fun x mx y my q => ?_) (fun x mx k q => ?_) fun x mx => ?_
                  · by_cases k2 : x.cid = i
                    · rw [U i c ec x mx k2]; simp [mc1.2]; simpa using z2
                    · simp [k2]; exact h5 x mx
                  · by_cases k2 : x.cid = i
                    · simp [k2] at q; refine ⟨w, mw.1, ?_, Or.inl ?_⟩
                      · rw [V j m em y my q.symm, eo, mw.2]
                      · rw [U i c ec x mx k2]; omega
                    · simp [k2] at q; obtain ⟨v, v1, v2, v3⟩ := h7 x mx y my q; refine ⟨v, v1, v2, ?_⟩
                      by_cases l2 : v.cid = i
                      · rw [U i c ec v v1 l2] at v3 ⊢; rcases v3 with v3 | v3
                        · exact Or.inl v3
                        · exact absurd v3.1 z2
                      · simp [l2]; exact v3
                  · by_cases k2 : x.cid = i
                    · simp [k2] at q; exact List.mem_map.2 ⟨m, mm1.1, mm1.2.trans q⟩
                    · simp [k2] at q; exact h8 x mx k q
                  · rw [List.map_id']; have := h9 x mx; (try dsimp only); split <;> exact this
    · exact h
  | unlockWw i j =>
    simp only [stepWw]; split
    · rename_i c m ec em; have mc1 := (ku i id _ c ec h1 rfl).1; have mm1 := (v_ku j id _ m em h3 rfl).1; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or] at z; have z1 : c.blockedOn = none := oi _ (Bool.eq_false_iff.2 z.1); have z2 : m.owner = some i := by simpa using z.2
        have E := mc i (fun x => { x with acquired := x.acquired - 1 }) _ h1
        have N : NoDupNat ((mapCtx i (fun x => { x with acquired := x.acquired - 1 }) s.ctxs).map (·.cid)) := by rw [(ku i (fun x => { x with acquired := x.acquired - 1 }) _ c ec h1 rfl).2.1]; exact h1
        obtain ⟨p1, p2⟩ := pw j (mapCtx i (fun x => { x with acquired := x.acquired - 1 }) s.ctxs); split
        · rename_i ep; have p1 := p1 ep; rw [E] at p1; (try dsimp only); rw [E, v_mc _ _ _ h3]
          have P : ∀ x ∈ s.ctxs, x.blockedOn ≠ some j := fun x mx q => p1 _ (List.mem_map.2 ⟨x, mx, rfl⟩) (by (try dsimp only); split <;> exact q)
          refine gen _ _ _ h _ _ (fun x => by (try dsimp only); split <;> rfl) (fun x => by (try dsimp only); split <;> rfl) (fun x => by (try dsimp only); split <;> rfl) (fun x mx => ?_) (fun x mx o q => ?_) (fun x mx y my q => ?_) (fun x mx => ?_) fun x mx => ?_
          · have := h5 x mx; (try dsimp only); split <;> exact this
          · (try dsimp only at q); split at q
            · cases q
            · exact h6 x mx o q
          · have q : x.blockedOn = some y.mid := by revert q; (try dsimp only); split <;> exact id
            obtain ⟨v, v1, v2, v3⟩ := h7 x mx y my q; refine ⟨v, v1, ?_, ?_⟩
            · (try dsimp only); rw [if_neg fun k => P x mx (by rw [← k]; exact q)]; exact v2
            · (try dsimp only); split <;> exact v3
          · have := h8 x mx; (try dsimp only); split <;> exact this
          · have A := oc _ h3 j m em none x.cid; have B := h9 x mx; simp only [ow, z2] at A; (try dsimp only); by_cases k : x.cid = i
            · rw [if_pos k]; simp [k] at A; (try dsimp only); rw [k] at B ⊢; omega
            · rw [if_neg k]; simp [Ne.symm k] at A; omega
        · rename_i w ep; obtain ⟨p1, p2, p3⟩ := p2 w ep; rw [E] at p1 p3; obtain ⟨w', mw, q⟩ := List.mem_map.1 p1
          have wi : w'.cid ≠ i := fun k => by rw [U i c ec w' mw k] at q; (try dsimp only at q); rw [if_pos mc1.2] at q; rw [← q] at p2; have p2 : c.blockedOn = some j := p2; rw [z1] at p2; cases p2
          (try dsimp only at q); rw [if_neg wi] at q; subst q
          have P : ∀ x ∈ s.ctxs, x.blockedOn = some j → w'.stamp ≤ x.stamp := fun x mx q => by
            have := p3 _ (List.mem_map.2 ⟨x, mx, rfl⟩) (by (try dsimp only); split <;> exact q); revert this; (try dsimp only); split <;> exact id
          (try dsimp only); rw [mc w'.cid _ _ N, E, v_mc _ _ _ h3, List.map_map]
          refine gen _ _ _ h _ _ (fun x => ?_) (fun x => ?_) (fun x => by (try dsimp only); split <;> rfl) (fun x mx => ?_) (fun x mx o q => ?_) (fun x mx y my q => ?_) (fun x mx k q => ?_) fun x mx => ?_
          · simp only [Function.comp]; repeat' split
            all_goals rfl
          · simp only [Function.comp]; repeat' split
            all_goals rfl
          · have := h5 x mx; simp only [Function.comp]; by_cases k : x.cid = i
            · simp [k, Ne.symm wi]; exact this
            · by_cases k2 : x.cid = w'.cid
              · simp [k2, wi]
              · simp [k, k2]; exact this
          · (try dsimp only at q); split at q
            · cases q; exact ⟨w', mw, rfl⟩
            · exact h6 x mx o q
          · have q2 : x.cid ≠ w'.cid ∧ x.blockedOn = some y.mid := by
              by_cases k2 : x.cid = w'.cid
              · simp [Function.comp, k2, wi] at q
              · refine ⟨k2, ?_⟩; by_cases k : x.cid = i
                · simp [Function.comp, k, Ne.symm wi] at q; exact q
                · simp [Function.comp, k, k2] at q; exact q
            obtain ⟨k2, q⟩ := q2; by_cases l : y.mid = j
            · refine ⟨w', mw, by (try dsimp only); rw [if_pos l], Or.inl ?_⟩; rw [l] at q
              rcases Nat.lt_or_eq_of_le (P x mx q) with r | r
              · exact r
              · exact absurd (congrArg WwCtx.cid (sj _ h2 _ _ mw mx r)).symm k2
            · obtain ⟨v, v1, v2, v3⟩ := h7 x mx y my q; refine ⟨v, v1, by (try dsimp only); rw [if_neg l]; exact v2, ?_⟩
              rcases v3 with v3 | v3
              · exact Or.inl v3
              · refine Or.inr ?_; by_cases k3 : v.cid = w'.cid
                · have := U _ _ (mf _ h1 w' mw) v v1 k3; rw [this, p2] at v3; cases v3.2
                · by_cases k : v.cid = i
                  · simp [Function.comp, k, Ne.symm wi]; exact v3
                  · simp [Function.comp, k, k3]; exact v3
          · by_cases k2 : x.cid = w'.cid
            · simp [Function.comp, k2, wi] at q
            · by_cases k3 : x.cid = i
              · simp [Function.comp, k3, Ne.symm wi] at q; exact h8 x mx k q
              · simp [Function.comp, k3, k2] at q; exact h8 x mx k q
          · have A := oc _ h3 j m em (some w'.cid) x.cid; have B := h9 x mx; simp only [ow, z2] at A; by_cases k : x.cid = i
            · simp [k, wi] at A; simp [Function.comp, k, Ne.symm wi]; rw [k] at B; omega
            · by_cases k2 : x.cid = w'.cid
              · simp [k2, Ne.symm wi] at A; simp [Function.comp, k2, wi]; rw [k2] at B; omega
              · simp [Ne.symm k, Ne.symm k2] at A; simp [Function.comp, k, k2]; omega
    · exact h
theorem sn (s : WwState) (o : WwOp) : s.nextStamp ≤ (stepWw s o).nextStamp := by
  cases o <;> simp only [stepWw] <;> repeat' split
  all_goals first | exact Nat.le_refl _ | exact Nat.le_succ _
theorem rn (l : List WwOp) : ∀ s : WwState, s.nextStamp ≤ (runWw s l).nextStamp := by
  induction l with
  | nil => intro s; exact Nat.le_refl _
  | cons o t ih => intro s; exact Nat.le_trans (sn s o) (ih _)
theorem V (l : List WwOp) : ∀ s, K s.nextStamp s.ctxs s.mutexes → ValidWw (runWw s l) := by
  induction l with
  | nil => intro s h; exact kv s h.1
  | cons o t ih => intro s h; exact ih _ ⟨sk s o h.1 h.2, Nat.lt_of_lt_of_le h.2 (sn s o)⟩
theorem tc (s : WwState) (h : ValidWw s) (u v : Nat) (t : TransClosure (wwWaitsOn s) u v) : ∃ c, getCtx u s.ctxs = some c ∧ c.blockedOn ≠ none ∧ ∀ d, getCtx v s.ctxs = some d → d.blockedOn ≠ none → d.stamp < c.stamp := by
  induction t with
  | step r => have r' := r; obtain ⟨c, m, e1, e2, -, -⟩ := r'; refine ⟨c, e1, by rw [e2]; exact fun q => (by cases q), fun d e n => ?_⟩
              exact (h.2.2.2.2.2.2.1 _ _ c d r e1 e).elim id fun q => absurd q.2 n
  | trans _ _ i1 i2 => obtain ⟨c, a1, a2, a3⟩ := i1; obtain ⟨d, b1, b2, b3⟩ := i2; exact ⟨c, a1, a2, fun x e n => Nat.lt_trans (b3 x e n) (a3 d b1 b2)⟩



theorem Z85 (ops : List WwOp) (s : WwState) (h : ValidWw s) (hf : False) : ValidWw (runWw s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply Z85)); apply And.intro) | intro _)
  · exact V _ _ ⟨⟨trivial, trivial, trivial, fun c m => (by cases m), fun c m => (by cases m), fun c m => (by cases m), fun c m => (by cases m), fun c m => (by cases m), fun c m => (by cases m)⟩, Nat.one_pos⟩
  · rename_i h t; obtain ⟨c, a1, a2, a3⟩ := tc _ h _ _ t; exact absurd (a3 c a1 a2) (Nat.lt_irrefl _)
  · grind [ValidWw, stepWw, NoDupNat, getCtx, getMutex, mapCtx, mapMutex, sumAcquired, countOwned, pickOldestWaiter, wwWaitsOn, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z37, Z39, Z40, Z42, Z43, Z44, Z54, Z59, Z60, Z63, Z64, Z69, Z70, Z73, Z75, Z77, Z79, Z83, Z84, sn, rn]
  · grind [ValidWw, stepWw, NoDupNat, getCtx, getMutex, mapCtx, mapMutex, sumAcquired, countOwned, pickOldestWaiter, wwWaitsOn, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z37, Z39, Z40, Z42, Z43, Z44, Z54, Z59, Z60, Z63, Z64, Z69, Z70, Z73, Z75, Z77, Z79, Z83, Z84, sn, rn]
  · grind [ValidWw, stepWw, NoDupNat, getCtx, getMutex, mapCtx, mapMutex, sumAcquired, countOwned, pickOldestWaiter, wwWaitsOn, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z37, Z39, Z40, Z42, Z43, Z44, Z54, Z59, Z60, Z63, Z64, Z69, Z70, Z73, Z75, Z77, Z79, Z83, Z84, sn, rn]
  · grind [ValidWw, stepWw, NoDupNat, getCtx, getMutex, mapCtx, mapMutex, sumAcquired, countOwned, pickOldestWaiter, wwWaitsOn, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z37, Z39, Z40, Z42, Z43, Z44, Z54, Z59, Z60, Z63, Z64, Z69, Z70, Z73, Z75, Z77, Z79, Z83, Z84, sn, rn]
  · (rename_i s h; (skip) <;> simp_all [ValidWw, stepWw, Option.isSome, NoDupNat, getCtx, getMutex, mapCtx, mapMutex, sumAcquired, countOwned, pickOldestWaiter, wwWaitsOn, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z37, Z39, Z40, Z42, Z43, Z44, Z54, Z59, Z60, Z63, Z64, Z69, Z70, Z73, Z75, Z77, Z79, Z83, Z84, sn, rn] <;> grind [NoDupNat, getCtx, getMutex, mapCtx, mapMutex, sumAcquired, countOwned, pickOldestWaiter, wwWaitsOn, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z37, Z39, Z40, Z42, Z43, Z44, Z54, Z59, Z60, Z63, Z64, Z69, Z70, Z73, Z75, Z77, Z79, Z83, Z84, sn, rn])
  · exact rn _ _
  · grind [ValidWw, stepWw, NoDupNat, getCtx, getMutex, mapCtx, mapMutex, sumAcquired, countOwned, pickOldestWaiter, wwWaitsOn, Z0, Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19, Z20, Z21, Z22, Z23, Z24, Z25, Z26, Z27, Z28, Z29, Z30, Z31, Z32, Z34, Z36, Z37, Z39, Z40, Z42, Z43, Z44, Z54, Z59, Z60, Z63, Z64, Z69, Z70, Z73, Z75, Z77, Z79, Z83, Z84, sn, rn]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
