/-
  AutoPrize (autoprize.org), problem linux-sched-eevdf-lag-eligibility-vdeadline
  Accepted 2026-12-31, proof id 60077, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEntity_mem (k : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findEntity] | grind (splits := 20) [findEntity, Option.isSome]
theorem findEntity_none (k : Nat) (l : List SchedEntity) (h : findEntity k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findEntity] | grind (splits := 20) [findEntity, Option.isSome]
theorem findEntity_isNone (k : Nat) (l : List SchedEntity) (h : (findEntity k l).isSome = false) : findEntity k l = none := by
  induction l <;> first | grind [findEntity, Option.isSome] | grind (splits := 20) [findEntity, Option.isSome, Option.isSome]
theorem totalWeight_findEntity_le (k : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity k l = some e) : (e.weight) ≤ totalWeight l := by
  induction l <;> first | grind [findEntity, totalWeight] | grind (splits := 20) [findEntity, totalWeight, Option.isSome]
theorem weightedVruntime_findEntity_le (k : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity k l = some e) : (e.weight * e.vruntime) ≤ weightedVruntime l := by
  induction l <;> first | grind [findEntity, weightedVruntime] | grind (splits := 20) [findEntity, weightedVruntime, Option.isSome]
theorem totalWeight_append (l m : List SchedEntity) : totalWeight (l ++ m) = totalWeight l + totalWeight m := by
  induction l <;> first | grind [totalWeight] | grind (splits := 20) [totalWeight, Option.isSome]
theorem weightedVruntime_append (l m : List SchedEntity) : weightedVruntime (l ++ m) = weightedVruntime l + weightedVruntime m := by
  induction l <;> first | grind [weightedVruntime] | grind (splits := 20) [weightedVruntime, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateEntity_len_le (tid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) : (updateEntity tid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateEntity] | grind (splits := 20) [updateEntity, Option.isSome]
theorem updateEntity_len_eq (tid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) : (updateEntity tid fn l).length = l.length := by
  induction l <;> first | grind [updateEntity] | grind (splits := 20) [updateEntity, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findEntity_gs (tid : Nat) (l : List SchedEntity) (x : SchedEntity) (h : findEntity tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findEntity] | grind (splits := 20) [findEntity, Option.isSome]
theorem findEntity_gn (tid : Nat) (l : List SchedEntity) (h : findEntity tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [findEntity] | grind (splits := 20) [findEntity, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem totalWeight_app_add  (l m : List SchedEntity) : totalWeight  (l ++ m) = totalWeight  l + totalWeight  m := by
  induction l <;> first | grind [totalWeight] | grind (splits := 20) [totalWeight, Option.isSome]
theorem weightedVruntime_app_add  (l m : List SchedEntity) : weightedVruntime  (l ++ m) = weightedVruntime  l + weightedVruntime  m := by
  induction l <;> first | grind [weightedVruntime] | grind (splits := 20) [weightedVruntime, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : SchedEntity) (l : List SchedEntity) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateEntity_tid_s_hh (tid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) (hf_fn : ∀ x, (fn x).tid = x.tid) : ((updateEntity tid fn l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [updateEntity]
  | cons a0 t ih =>
    simp only [updateEntity, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_updateEntity_id (tid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) (hf_fn : ∀ x, (fn x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((updateEntity tid fn l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateEntity_tid_s_hh tid fn l hf_fn)
theorem totalWeight_findEntity_fle  (k0 : Nat) (l0 : List SchedEntity) (e0 : SchedEntity) (h : findEntity k0 l0 = some e0) : e0.weight ≤ totalWeight l0 := by
  induction l0 with
  | nil => simp [findEntity] at h
  | cons a0 t0 ih =>
    simp only [findEntity] at h; split at h
    · cases h; simp only [totalWeight]; omega
    · have := ih h; simp only [totalWeight]; omega
theorem weightedVruntime_findEntity_fle  (k0 : Nat) (l0 : List SchedEntity) (e0 : SchedEntity) (h : findEntity k0 l0 = some e0) : e0.weight * e0.vruntime ≤ weightedVruntime l0 := by
  induction l0 with
  | nil => simp [findEntity] at h
  | cons a0 t0 ih =>
    simp only [findEntity] at h; split at h
    · cases h; simp only [weightedVruntime]; omega
    · have := ih h; simp only [weightedVruntime]; omega
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
theorem NoDupNat_SchedEntity_tid_uq_hh (l : List SchedEntity) (hn : NoDupNat (l.map (·.tid))) (x y : SchedEntity) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SchedEntity_tid_ax_hh (l : List SchedEntity) (a : SchedEntity) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeEntity_xs_hh (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.tid == tid0) := by
  induction l generalizing r with
  | nil => simp [removeEntity] at h
  | cons a0 t ih =>
    simp only [removeEntity] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeEntity_xl (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeEntity_xm (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) : x ∈ l ∧ (x.tid == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeEntity_xu (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) (y : SchedEntity) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeEntity_xv (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) (y : SchedEntity) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem totalWeight_xa_hh  (l m : List SchedEntity) : totalWeight  (l ++ m) = totalWeight  l + totalWeight  m := by
  induction l with
  | nil => simp [totalWeight]
  | cons a0 t ih => simp only [List.cons_append, totalWeight, ih]; omega
theorem totalWeight_removeEntity_xt_hh  (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) : totalWeight  r + totalWeight  [x] = totalWeight  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1, totalWeight_xa_hh, totalWeight_xa_hh, show x :: b = [x] ++ b from rfl, totalWeight_xa_hh]; omega
grind_pattern totalWeight_removeEntity_xt_hh => totalWeight  r, removeEntity tid0 l, some (x, r)
theorem weightedVruntime_xa_hh  (l m : List SchedEntity) : weightedVruntime  (l ++ m) = weightedVruntime  l + weightedVruntime  m := by
  induction l with
  | nil => simp [weightedVruntime]
  | cons a0 t ih => simp only [List.cons_append, weightedVruntime, ih]; omega
theorem weightedVruntime_removeEntity_xt_hh  (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) : weightedVruntime  r + weightedVruntime  [x] = weightedVruntime  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1, weightedVruntime_xa_hh, weightedVruntime_xa_hh, show x :: b = [x] ++ b from rfl, weightedVruntime_xa_hh]; omega
grind_pattern weightedVruntime_removeEntity_xt_hh => weightedVruntime  r, removeEntity tid0 l, some (x, r)
theorem removeEntity_tid_xn_hh (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) (hn : (l.map (·.tid)).Nodup) : (r.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeEntity_tid_xp (tid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.tid))) : NoDupNat (r.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeEntity_tid_xn_hh (h := h) (hn := hn)
theorem updateEntity_yw (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ updateEntity tid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateEntity] at h
  | cons a0 t ih => simp only [updateEntity] at h; grind
theorem updateEntity_yz_hh (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (h : ∀ y ∈ l, y.tid ≠ tid0) : updateEntity tid0 fn0 l = l := by
  induction l with
  | nil => simp [updateEntity]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateEntity, *]
theorem updateEntity_tid_yk_hh (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : SchedEntity) (h : x ∈ updateEntity tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateEntity] at h
  | cons a0 t ih => have hz := updateEntity_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateEntity] at h; grind
theorem totalWeight_updateEntity_ym_hh  (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : (l.map (·.tid)).Nodup) (hm : e ∈ l) (hk : e.tid = tid0) : totalWeight  (updateEntity tid0 fn0 l) + totalWeight  [e] = totalWeight  l + totalWeight  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateEntity_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateEntity, totalWeight, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tid = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateEntity, totalWeight, c] at *; omega
theorem totalWeight_updateEntity_NoDupNat_yp_hh  (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) : totalWeight  (updateEntity tid0 fn0 l) + totalWeight  [e] = totalWeight  l + totalWeight  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact totalWeight_updateEntity_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern totalWeight_updateEntity_NoDupNat_yp_hh => totalWeight  (updateEntity tid0 fn0 l), e ∈ l
theorem weightedVruntime_updateEntity_ym_hh  (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : (l.map (·.tid)).Nodup) (hm : e ∈ l) (hk : e.tid = tid0) : weightedVruntime  (updateEntity tid0 fn0 l) + weightedVruntime  [e] = weightedVruntime  l + weightedVruntime  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateEntity_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateEntity, weightedVruntime, w, hk]; try omega
    · have := i g; have c : ¬ (a0.tid = tid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateEntity, weightedVruntime, c] at *; omega
theorem weightedVruntime_updateEntity_NoDupNat_yp_hh  (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) : weightedVruntime  (updateEntity tid0 fn0 l) + weightedVruntime  [e] = weightedVruntime  l + weightedVruntime  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact weightedVruntime_updateEntity_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern weightedVruntime_updateEntity_NoDupNat_yp_hh => weightedVruntime  (updateEntity tid0 fn0 l), e ∈ l
theorem updateEntity_findEntity_fs (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (hf : ∀ y, (fn0 y).tid = y.tid) : findEntity tid0 (updateEntity tid0 fn0 l) = (findEntity tid0 l).map fn0 := by
  induction l with
  | nil => simp [updateEntity, findEntity]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [updateEntity, findEntity, c, hf, ih]
theorem updateEntity_findEntity_fo (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (j : Nat) (hf : ∀ y, (fn0 y).tid = y.tid) (hj : j ≠ tid0) : findEntity j (updateEntity tid0 fn0 l) = findEntity j l := by
  induction l with
  | nil => simp [updateEntity, findEntity]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> first | (simp [updateEntity, findEntity, c, c2, hf, ih]; done) | (simp [updateEntity, findEntity, c, c2, hf, ih] <;> simp_all; done) | grind [updateEntity, findEntity]
theorem updateEntity_NoDupNat_yi_hh (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (y : SchedEntity) (hn : NoDupNat (l.map (·.tid))) (h : y ∈ l) : (y ∈ updateEntity tid0 fn0 l ∧ y.tid ≠ tid0) ∨ (fn0 y ∈ updateEntity tid0 fn0 l ∧ y.tid = tid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateEntity_yz_hh tid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tid = tid0
      · exact Or.inr ⟨by simp [updateEntity, c], c⟩
      · exact Or.inl ⟨by simp [updateEntity, c], c⟩
    · by_cases c : a0.tid = tid0
      · have e : y.tid ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateEntity, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateEntity, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateEntity, c, q.1], q.2⟩
grind_pattern updateEntity_NoDupNat_yi_hh => updateEntity tid0 fn0 l, y ∈ l
theorem updateEntity_NoDupNat_ye_hh (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e x : SchedEntity) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ updateEntity tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateEntity_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_SchedEntity_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateEntity_NoDupNat_ye_hh => x ∈ updateEntity tid0 fn0 l, e ∈ l
theorem updateEntity_NoDupNat_yk (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (hf : ∀ y, (fn0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : SchedEntity) (h : x ∈ updateEntity tid0 fn0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateEntity_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem pickBestEligible_pk_hh (q0 : List SchedEntity) (l : List SchedEntity) (e : SchedEntity) (h : pickBestEligible q0 l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickBestEligible] at h
  | cons a0 t ih => first | grind [pickBestEligible] | (simp only [pickBestEligible] at h; (repeat' split at h) <;> grind)
grind_pattern pickBestEligible_pk_hh => pickBestEligible q0 l, some e
theorem pickBestEligible_pk (q0 : List SchedEntity) (l : List SchedEntity) (e : SchedEntity) (h : pickBestEligible q0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickBestEligible] at h
  | cons a0 t ih => first | grind [pickBestEligible] | (simp only [pickBestEligible] at h; (repeat' split at h) <;> grind)
theorem findEntity_pk_hh (tid0 : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [findEntity] at h
  | cons a0 t ih => first | grind [findEntity] | (simp only [findEntity] at h; (repeat' split at h) <;> grind)
grind_pattern findEntity_pk_hh => findEntity tid0 l, some e
theorem findEntity_pk (tid0 : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findEntity] at h
  | cons a0 t ih => first | grind [findEntity] | (simp only [findEntity] at h; (repeat' split at h) <;> grind)
theorem pickEevdf_pk (q0 : List SchedEntity) (e : SchedEntity) (h : pickEevdf q0 = some e) : e ∈ q0 := by
  grind [pickEevdf, pickBestEligible_pk, findEntity_pk, List.mem_filter]
theorem totalWeight_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : totalWeight  [e] ≤ totalWeight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalWeight]; omega
                    · have := ih g; simp only [totalWeight] at *; omega
grind_pattern totalWeight_ml_hh => totalWeight  l, e ∈ l
theorem weightedVruntime_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : weightedVruntime  [e] ≤ weightedVruntime  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [weightedVruntime]; omega
                    · have := ih g; simp only [weightedVruntime] at *; omega
grind_pattern weightedVruntime_ml_hh => weightedVruntime  l, e ∈ l
theorem updateEntity_mp_hh (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) : updateEntity tid0 fn0 l = l.map (fun y => (if y.tid == tid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateEntity, List.map_cons, ih]
theorem updateEntity_mp_e_hh (tid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ updateEntity tid0 fn0 l) : ∃ y ∈ l, x = (if y.tid == tid0 then fn0 y else y) := by
  rw [updateEntity_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateEntity_mp_e_hh => x ∈ updateEntity tid0 fn0 l
theorem pickBestEligible_bz_hh (q0 : List SchedEntity) (l : List SchedEntity) : (pickBestEligible q0 l = none → ∀ x1 ∈ l, ¬ (isEligibleBool q0 x1)) ∧ ∀ b1, pickBestEligible q0 l = some b1 → (∃ x1 ∈ l, (isEligibleBool q0 x1) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (isEligibleBool q0 x1) → b1.vdeadline ≤ x1.vdeadline := by
  induction l with
  | nil => simp [pickBestEligible]
  | cons a t ih => simp only [pickBestEligible]; constructor <;> grind
theorem pickBestEligible_be (q0 : List SchedEntity) (l : List SchedEntity) (b1 : SchedEntity) (h : pickBestEligible q0 l = some b1) : ∃ x1 ∈ l, (isEligibleBool q0 x1) ∧ b1 = x1 := ((pickBestEligible_bz_hh q0 l).2 b1 h).1
theorem pickBestEligible_bl (q0 : List SchedEntity) (l : List SchedEntity) (b1 : SchedEntity) (h : pickBestEligible q0 l = some b1) (x1 : SchedEntity) (h1 : x1 ∈ l) (h2 : isEligibleBool q0 x1) : b1.vdeadline ≤ x1.vdeadline := ((pickBestEligible_bz_hh q0 l).2 b1 h).2 x1 h1 h2
--auto
theorem pb (q l : List SchedEntity) : (pickBestEligible q l = none → ∀ e ∈ l, ¬ IsEligible q e) ∧ ∀ b, pickBestEligible q l = some b → b ∈ l ∧ IsEligible q b ∧ ∀ e ∈ l, IsEligible q e → b.vdeadline ≤ e.vdeadline := by
  induction l with
  | nil => simp [pickBestEligible]
  | cons a t ih =>
    have d : isEligibleBool q a = true ↔ IsEligible q a := by simp [isEligibleBool, IsEligible]
    simp only [pickBestEligible]; split
    · rename_i c; have i := ih.1 c; split
      · rename_i u; have u2 := d.1 u; constructor
        · simp
        · intro b hb; cases hb; refine ⟨by simp, u2, fun e he hE => ?_⟩; rcases List.mem_cons.1 he with g | g
          · subst g; exact Nat.le_refl _
          · exact absurd hE (i e g)
      · rename_i u; constructor
        · intro _ e he; rcases List.mem_cons.1 he with g | g
          · subst g; exact fun z => u (d.2 z)
          · exact i e g
        · simp
    · rename_i w c; have i := ih.2 w c; refine ⟨by split <;> simp, fun b hb => ?_⟩
      split at hb
      · rename_i u; simp only [Bool.and_eq_true, decide_eq_true_eq] at u; cases hb; refine ⟨by simp, d.1 u.1, fun e he hE => ?_⟩
        rcases List.mem_cons.1 he with g | g
        · subst g; exact Nat.le_refl _
        · exact Nat.le_trans u.2 (i.2.2 e g hE)
      · rename_i u; cases hb; refine ⟨by simp [i.1], i.2.1, fun e he hE => ?_⟩
        rcases List.mem_cons.1 he with g | g
        · subst g; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at u; have := u (d.2 hE); omega
        · exact i.2.2 e g hE
theorem ex (l : List SchedEntity) (v : Nat) (h : ∀ e ∈ l, v < e.vruntime) (hw : ∀ e ∈ l, 0 < e.weight) (hl : l ≠ []) : totalWeight l * v < weightedVruntime l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    have p := Nat.mul_lt_mul_of_pos_left (h a (by simp)) (hw a (by simp))
    simp only [totalWeight, weightedVruntime]; rw [Nat.add_mul]
    cases t with
    | nil => simp [totalWeight, weightedVruntime]; exact p
    | cons b u => have := ih (fun e he => h e (by simp [he])) (fun e he => hw e (by simp [he])) (by simp); omega
theorem mn (l : List SchedEntity) (hl : l ≠ []) : ∃ m ∈ l, ∀ e ∈ l, m.vruntime ≤ e.vruntime := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, by simp⟩
    | cons b u => obtain ⟨m, h1, h2⟩ := ih (by simp); by_cases c : a.vruntime ≤ m.vruntime
                  · refine ⟨a, by simp, fun e he => ?_⟩; rcases List.mem_cons.1 he with g | g
                    · subst g; exact Nat.le_refl _
                    · exact Nat.le_trans c (h2 e g)
                  · refine ⟨m, by simp [List.mem_cons.1 h1], fun e he => ?_⟩; rcases List.mem_cons.1 he with g | g
                    · subst g; omega
                    · exact h2 e g
theorem lw (l : List SchedEntity) (v : Nat) (h : ∀ e ∈ l, v ≤ e.vruntime) : totalWeight l * v ≤ weightedVruntime l := by
  induction l with
  | nil => simp [totalWeight]
  | cons a t ih => have p := Nat.mul_le_mul_left a.weight (h a (by simp)); have := ih (fun e he => h e (by simp [he])); simp only [totalWeight, weightedVruntime]; rw [Nat.add_mul]; omega
--nohint pb
--nohint ex
--nohint mn
--nohint lw


set_option maxHeartbeats 0 in
theorem step_ok (s : EevdfState) (op : EevdfOp) (h : ValidEevdf s) : ValidEevdf (stepEevdf s op) := by
  simp only [ValidEevdf] at h
  cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEevdf]); (repeat' apply And.intro)))
  · grind [NoDupNat, findEntity, findEntity_mem, findEntity_none, findEntity_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, findEntity_pk]
  · grind [findEntity, findEntity_mem, findEntity_none, findEntity_isNone, findEntity_gs, findEntity_gn, findEntity_pk]
  · grind [totalWeight, findEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, totalWeight_append, findEntity_gs, findEntity_gn, totalWeight_app_add, totalWeight_findEntity_fle, findEntity_pk]
  · grind [weightedVruntime, findEntity, findEntity_mem, findEntity_none, findEntity_isNone, weightedVruntime_findEntity_le, weightedVruntime_append, findEntity_gs, findEntity_gn, weightedVruntime_app_add, weightedVruntime_findEntity_fle, findEntity_pk]
  · grind [findEntity, findEntity_mem, findEntity_none, findEntity_isNone, findEntity_gs, findEntity_gn, findEntity_pk]
  · grind [NoDupNat, removeEntity, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp]
  · grind [removeEntity, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [totalWeight, removeEntity, totalWeight_append, totalWeight_app_add, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [weightedVruntime, removeEntity, weightedVruntime_append, weightedVruntime_app_add, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [removeEntity, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [NoDupNat, findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk]
  · grind [findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
  · grind [totalWeight, findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, totalWeight_append, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, totalWeight_app_add, totalWeight_findEntity_fle, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
  · grind [weightedVruntime, findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, weightedVruntime_findEntity_le, weightedVruntime_append, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, weightedVruntime_app_add, weightedVruntime_findEntity_fle, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
  · grind [findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
theorem run_ok (ops : List EevdfOp) : ∀ s, ValidEevdf s → ValidEevdf (runEevdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEevdf (initEevdf ) := by
  first | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]; done) | grind [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl] | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]; omega)
theorem reach_ok  (ops : List EevdfOp) : ValidEevdf (runEevdf (initEevdf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEevdf (initEevdf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]; done) | grind [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl] | (simp [ValidEevdf, initEevdf, NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]; omega))
  · obtain ⟨m, h1, h2⟩ := mn _ (by assumption); exact ⟨m, h1, lw _ _ h2⟩
  · (simp_all [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, initEevdf, stepEevdf, runEevdf, ValidEevdf, eevdfWitnessTrace, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]; done)
  · grind [ValidEevdf, stepEevdf, NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]
  · exact ((pb _ _).2 _ (by assumption)).2.2 _ (by assumption) (by assumption)
  · (simp_all [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, initEevdf, stepEevdf, runEevdf, ValidEevdf, eevdfWitnessTrace, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]; done)
  · (simp_all [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, initEevdf, stepEevdf, runEevdf, ValidEevdf, eevdfWitnessTrace, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, totalWeight, weightedVruntime, IsEligible, isEligibleBool, pickBestEligible, pickEevdf, findEntity, removeEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVruntime_findEntity_le, totalWeight_append, weightedVruntime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVruntime_app_add, NoDupNat_tid_ap_id, NoDupNat_tid_updateEntity_id, totalWeight_findEntity_fle, weightedVruntime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_tid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, pickBestEligible_pk, findEntity_pk, pickEevdf_pk, pickBestEligible_be, pickBestEligible_bl]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
