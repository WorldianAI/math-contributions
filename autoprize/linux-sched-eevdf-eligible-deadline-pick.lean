/-
  AutoPrize (autoprize.org), problem linux-sched-eevdf-eligible-deadline-pick
  Accepted 2026-12-31, proof id 60122, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEntity_mem (k : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity k l = some e) : e ∈ l ∧ e.eid = k := by
  induction l <;> first | grind [findEntity] | grind (splits := 20) [findEntity, Option.isSome]
theorem findEntity_none (k : Nat) (l : List SchedEntity) (h : findEntity k l = none) : ∀ e ∈ l, e.eid ≠ k := by
  induction l <;> first | grind [findEntity] | grind (splits := 20) [findEntity, Option.isSome]
theorem findEntity_isNone (k : Nat) (l : List SchedEntity) (h : (findEntity k l).isSome = false) : findEntity k l = none := by
  induction l <;> first | grind [findEntity, Option.isSome] | grind (splits := 20) [findEntity, Option.isSome, Option.isSome]
theorem totalWeight_findEntity_le (k : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity k l = some e) : (e.weight) ≤ totalWeight l := by
  induction l <;> first | grind [findEntity, totalWeight] | grind (splits := 20) [findEntity, totalWeight, Option.isSome]
theorem weightedVtime_findEntity_le (k : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity k l = some e) : (e.weight * e.vruntime) ≤ weightedVtime l := by
  induction l <;> first | grind [findEntity, weightedVtime] | grind (splits := 20) [findEntity, weightedVtime, Option.isSome]
theorem totalWeight_append (l m : List SchedEntity) : totalWeight (l ++ m) = totalWeight l + totalWeight m := by
  induction l <;> first | grind [totalWeight] | grind (splits := 20) [totalWeight, Option.isSome]
theorem weightedVtime_append (l m : List SchedEntity) : weightedVtime (l ++ m) = weightedVtime l + weightedVtime m := by
  induction l <;> first | grind [weightedVtime] | grind (splits := 20) [weightedVtime, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateEntity_len_le (eid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) : (updateEntity eid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateEntity] | grind (splits := 20) [updateEntity, Option.isSome]
theorem updateEntity_len_eq (eid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) : (updateEntity eid fn l).length = l.length := by
  induction l <;> first | grind [updateEntity] | grind (splits := 20) [updateEntity, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findEntity_gs (eid : Nat) (l : List SchedEntity) (x : SchedEntity) (h : findEntity eid l = some x) : x ∈ l ∧ (x.eid == eid) := by
  induction l <;> first | grind [findEntity] | grind (splits := 20) [findEntity, Option.isSome]
theorem findEntity_gn (eid : Nat) (l : List SchedEntity) (h : findEntity eid l = none) : ∀ x ∈ l, ¬(x.eid == eid) := by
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
theorem weightedVtime_app_add  (l m : List SchedEntity) : weightedVtime  (l ++ m) = weightedVtime  l + weightedVtime  m := by
  induction l <;> first | grind [weightedVtime] | grind (splits := 20) [weightedVtime, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_eid_ap_id (a : SchedEntity) (l : List SchedEntity) (h : NoDupNat (l.map (·.eid))) (h2 : ∀ x ∈ l, x.eid ≠ a.eid) : NoDupNat ((l ++ [a]).map (·.eid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateEntity_eid_s_hh (eid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) (hf_fn : ∀ x, (fn x).eid = x.eid) : ((updateEntity eid fn l).map (·.eid)).Sublist (l.map (·.eid)) := by
  induction l with
  | nil => simp [updateEntity]
  | cons a0 t ih =>
    simp only [updateEntity, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_eid_updateEntity_id (eid : Nat) (fn : SchedEntity → SchedEntity) (l : List SchedEntity) (hf_fn : ∀ x, (fn x).eid = x.eid) (h : NoDupNat (l.map (·.eid))) : NoDupNat ((updateEntity eid fn l).map (·.eid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateEntity_eid_s_hh eid fn l hf_fn)
theorem totalWeight_findEntity_fle  (k0 : Nat) (l0 : List SchedEntity) (e0 : SchedEntity) (h : findEntity k0 l0 = some e0) : e0.weight ≤ totalWeight l0 := by
  induction l0 with
  | nil => simp [findEntity] at h
  | cons a0 t0 ih =>
    simp only [findEntity] at h; split at h
    · cases h; simp only [totalWeight]; omega
    · have := ih h; simp only [totalWeight]; omega
theorem weightedVtime_findEntity_fle  (k0 : Nat) (l0 : List SchedEntity) (e0 : SchedEntity) (h : findEntity k0 l0 = some e0) : e0.weight * e0.vruntime ≤ weightedVtime l0 := by
  induction l0 with
  | nil => simp [findEntity] at h
  | cons a0 t0 ih =>
    simp only [findEntity] at h; split at h
    · cases h; simp only [weightedVtime]; omega
    · have := ih h; simp only [weightedVtime]; omega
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
theorem NoDupNat_SchedEntity_eid_uq_hh (l : List SchedEntity) (hn : NoDupNat (l.map (·.eid))) (x y : SchedEntity) (hx : x ∈ l) (hy : y ∈ l) (e : x.eid = y.eid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SchedEntity_eid_ax_hh (l : List SchedEntity) (a : SchedEntity) (hn : NoDupNat (l.map (·.eid))) (h : ∀ y ∈ l, y.eid ≠ a.eid) : NoDupNat ((l ++ [a]).map (·.eid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeEntity_xs_hh (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.eid == eid0) := by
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
theorem removeEntity_xl (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeEntity_xm (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) : x ∈ l ∧ (x.eid == eid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeEntity_xu (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) (y : SchedEntity) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeEntity_xv (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) (y : SchedEntity) (hy : y ∈ l) (hc : ¬ (y.eid == eid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem totalWeight_xa_hh  (l m : List SchedEntity) : totalWeight  (l ++ m) = totalWeight  l + totalWeight  m := by
  induction l with
  | nil => simp [totalWeight]
  | cons a0 t ih => simp only [List.cons_append, totalWeight, ih]; omega
theorem totalWeight_removeEntity_xt_hh  (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) : totalWeight  r + totalWeight  [x] = totalWeight  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1, totalWeight_xa_hh, totalWeight_xa_hh, show x :: b = [x] ++ b from rfl, totalWeight_xa_hh]; omega
grind_pattern totalWeight_removeEntity_xt_hh => totalWeight  r, removeEntity eid0 l, some (x, r)
theorem weightedVtime_xa_hh  (l m : List SchedEntity) : weightedVtime  (l ++ m) = weightedVtime  l + weightedVtime  m := by
  induction l with
  | nil => simp [weightedVtime]
  | cons a0 t ih => simp only [List.cons_append, weightedVtime, ih]; omega
theorem weightedVtime_removeEntity_xt_hh  (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) : weightedVtime  r + weightedVtime  [x] = weightedVtime  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2, h1, weightedVtime_xa_hh, weightedVtime_xa_hh, show x :: b = [x] ++ b from rfl, weightedVtime_xa_hh]; omega
grind_pattern weightedVtime_removeEntity_xt_hh => weightedVtime  r, removeEntity eid0 l, some (x, r)
theorem removeEntity_eid_xn_hh (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) (hn : (l.map (·.eid)).Nodup) : (r.map (·.eid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeEntity_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeEntity_eid_xp (eid0 : Nat) (l : List SchedEntity) (x : SchedEntity) (r : List SchedEntity) (h : (removeEntity eid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.eid))) : NoDupNat (r.map (·.eid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeEntity_eid_xn_hh (h := h) (hn := hn)
theorem updateEntity_yw (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ updateEntity eid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.eid = eid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateEntity] at h
  | cons a0 t ih => simp only [updateEntity] at h; grind
theorem updateEntity_yz_hh (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (h : ∀ y ∈ l, y.eid ≠ eid0) : updateEntity eid0 fn0 l = l := by
  induction l with
  | nil => simp [updateEntity]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateEntity, *]
theorem updateEntity_eid_yk_hh (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (hf : ∀ y, (fn0 y).eid = y.eid) (hn : (l.map (·.eid)).Nodup) (x : SchedEntity) (h : x ∈ updateEntity eid0 fn0 l) : (x ∈ l ∧ x.eid ≠ eid0) ∨ ∃ y ∈ l, y.eid = eid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateEntity] at h
  | cons a0 t ih => have hz := updateEntity_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateEntity] at h; grind
theorem totalWeight_updateEntity_ym_hh  (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : (l.map (·.eid)).Nodup) (hm : e ∈ l) (hk : e.eid = eid0) : totalWeight  (updateEntity eid0 fn0 l) + totalWeight  [e] = totalWeight  l + totalWeight  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateEntity_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateEntity, totalWeight, w, hk]; try omega
    · have := i g; have c : ¬ (a0.eid = eid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateEntity, totalWeight, c] at *; omega
theorem totalWeight_updateEntity_NoDupNat_yp_hh  (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : NoDupNat (l.map (·.eid))) (hm : e ∈ l) (hk : e.eid = eid0) : totalWeight  (updateEntity eid0 fn0 l) + totalWeight  [e] = totalWeight  l + totalWeight  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact totalWeight_updateEntity_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern totalWeight_updateEntity_NoDupNat_yp_hh => totalWeight  (updateEntity eid0 fn0 l), e ∈ l
theorem weightedVtime_updateEntity_ym_hh  (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : (l.map (·.eid)).Nodup) (hm : e ∈ l) (hk : e.eid = eid0) : weightedVtime  (updateEntity eid0 fn0 l) + weightedVtime  [e] = weightedVtime  l + weightedVtime  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateEntity_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateEntity, weightedVtime, w, hk]; try omega
    · have := i g; have c : ¬ (a0.eid = eid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateEntity, weightedVtime, c] at *; omega
theorem weightedVtime_updateEntity_NoDupNat_yp_hh  (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e : SchedEntity) (hn : NoDupNat (l.map (·.eid))) (hm : e ∈ l) (hk : e.eid = eid0) : weightedVtime  (updateEntity eid0 fn0 l) + weightedVtime  [e] = weightedVtime  l + weightedVtime  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact weightedVtime_updateEntity_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern weightedVtime_updateEntity_NoDupNat_yp_hh => weightedVtime  (updateEntity eid0 fn0 l), e ∈ l
theorem updateEntity_findEntity_fs (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (hf : ∀ y, (fn0 y).eid = y.eid) : findEntity eid0 (updateEntity eid0 fn0 l) = (findEntity eid0 l).map fn0 := by
  induction l with
  | nil => simp [updateEntity, findEntity]
  | cons a0 t ih => by_cases c : a0.eid = eid0 <;> simp [updateEntity, findEntity, c, hf, ih]
theorem updateEntity_findEntity_fo (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (j : Nat) (hf : ∀ y, (fn0 y).eid = y.eid) (hj : j ≠ eid0) : findEntity j (updateEntity eid0 fn0 l) = findEntity j l := by
  induction l with
  | nil => simp [updateEntity, findEntity]
  | cons a0 t ih => by_cases c : a0.eid = eid0 <;> by_cases c2 : a0.eid = j <;> first | (simp [updateEntity, findEntity, c, c2, hf, ih]; done) | (simp [updateEntity, findEntity, c, c2, hf, ih] <;> simp_all; done) | grind [updateEntity, findEntity]
theorem updateEntity_NoDupNat_yi_hh (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (y : SchedEntity) (hn : NoDupNat (l.map (·.eid))) (h : y ∈ l) : (y ∈ updateEntity eid0 fn0 l ∧ y.eid ≠ eid0) ∨ (fn0 y ∈ updateEntity eid0 fn0 l ∧ y.eid = eid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateEntity_yz_hh eid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.eid = eid0
      · exact Or.inr ⟨by simp [updateEntity, c], c⟩
      · exact Or.inl ⟨by simp [updateEntity, c], c⟩
    · by_cases c : a0.eid = eid0
      · have e : y.eid ≠ eid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateEntity, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateEntity, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateEntity, c, q.1], q.2⟩
grind_pattern updateEntity_NoDupNat_yi_hh => updateEntity eid0 fn0 l, y ∈ l
theorem updateEntity_NoDupNat_ye_hh (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (e x : SchedEntity) (hf : ∀ y, (fn0 y).eid = y.eid) (hn : NoDupNat (l.map (·.eid))) (hm : e ∈ l) (hk : e.eid = eid0) (h : x ∈ updateEntity eid0 fn0 l) : (x ∈ l ∧ x.eid ≠ eid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateEntity_eid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_SchedEntity_eid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateEntity_NoDupNat_ye_hh => x ∈ updateEntity eid0 fn0 l, e ∈ l
theorem updateEntity_NoDupNat_yk (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (hf : ∀ y, (fn0 y).eid = y.eid) (hn : NoDupNat (l.map (·.eid))) (x : SchedEntity) (h : x ∈ updateEntity eid0 fn0 l) : (x ∈ l ∧ x.eid ≠ eid0) ∨ ∃ y ∈ l, y.eid = eid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateEntity_eid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findEntity_pk_hh (eid0 : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity eid0 l = some e) : e ∈ l ∧ (e.eid == eid0) := by
  induction l generalizing e with
  | nil => simp [findEntity] at h
  | cons a0 t ih => first | grind [findEntity] | (simp only [findEntity] at h; (repeat' split at h) <;> grind)
grind_pattern findEntity_pk_hh => findEntity eid0 l, some e
theorem findEntity_pk (eid0 : Nat) (l : List SchedEntity) (e : SchedEntity) (h : findEntity eid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findEntity] at h
  | cons a0 t ih => first | grind [findEntity] | (simp only [findEntity] at h; (repeat' split at h) <;> grind)
theorem pickMinDeadline_pk_hh  (l : List SchedEntity) (e : SchedEntity) (h : pickMinDeadline  l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [pickMinDeadline] at h
  | cons a0 t ih => first | grind [pickMinDeadline] | (simp only [pickMinDeadline] at h; (repeat' split at h) <;> grind)
grind_pattern pickMinDeadline_pk_hh => pickMinDeadline  l, some e
theorem pickMinDeadline_pk  (l : List SchedEntity) (e : SchedEntity) (h : pickMinDeadline  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickMinDeadline] at h
  | cons a0 t ih => first | grind [pickMinDeadline] | (simp only [pickMinDeadline] at h; (repeat' split at h) <;> grind)
theorem pickEevdf_pk (rq0 : List SchedEntity) (e : SchedEntity) (h : pickEevdf rq0 = some e) : e ∈ rq0 := by
  grind [pickEevdf, findEntity_pk, pickMinDeadline_pk, List.mem_filter]
theorem totalWeight_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : totalWeight  [e] ≤ totalWeight  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalWeight]; omega
                    · have := ih g; simp only [totalWeight] at *; omega
grind_pattern totalWeight_ml_hh => totalWeight  l, e ∈ l
theorem weightedVtime_ml_hh  (l : List SchedEntity) (e : SchedEntity) (h : e ∈ l) : weightedVtime  [e] ≤ weightedVtime  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [weightedVtime]; omega
                    · have := ih g; simp only [weightedVtime] at *; omega
grind_pattern weightedVtime_ml_hh => weightedVtime  l, e ∈ l
theorem updateEntity_mp_hh (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) : updateEntity eid0 fn0 l = l.map (fun y => (if y.eid == eid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateEntity, List.map_cons, ih]
theorem updateEntity_mp_e_hh (eid0 : Nat) (fn0 : SchedEntity → SchedEntity) (l : List SchedEntity) (x : SchedEntity) (h : x ∈ updateEntity eid0 fn0 l) : ∃ y ∈ l, x = (if y.eid == eid0 then fn0 y else y) := by
  rw [updateEntity_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateEntity_mp_e_hh => x ∈ updateEntity eid0 fn0 l
theorem pickMinDeadline_bz_hh  (l : List SchedEntity) : (pickMinDeadline  l = none → ∀ x1 ∈ l, ¬ (True)) ∧ ∀ b1, pickMinDeadline  l = some b1 → (∃ x1 ∈ l, (True) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (True) → b1.deadline ≤ x1.deadline := by
  induction l with
  | nil => simp [pickMinDeadline]
  | cons a t ih => simp only [pickMinDeadline]; constructor <;> grind
theorem pickMinDeadline_be  (l : List SchedEntity) (b1 : SchedEntity) (h : pickMinDeadline  l = some b1) : ∃ x1 ∈ l, (True) ∧ b1 = x1 := ((pickMinDeadline_bz_hh  l).2 b1 h).1
theorem pickMinDeadline_bl  (l : List SchedEntity) (b1 : SchedEntity) (h : pickMinDeadline  l = some b1) (x1 : SchedEntity) (h1 : x1 ∈ l) (h2 : True) : b1.deadline ≤ x1.deadline := ((pickMinDeadline_bz_hh  l).2 b1 h).2 x1 h1 h2
--auto
theorem pg (V W : Nat) (l : List SchedEntity) (h0 : ∀ e ∈ l, 0 < e.weight) (h : ∀ e ∈ l, V < e.vruntime * W) : V * totalWeight l + l.length ≤ W * weightedVtime l := by
  induction l with
  | nil => simp [totalWeight, weightedVtime]
  | cons a t ih =>
    have i := ih (fun e he => h0 e (by simp [he])) (fun e he => h e (by simp [he]))
    have p := h0 a (by simp)
    have q : a.weight * (V + 1) ≤ a.weight * (a.vruntime * W) := Nat.mul_le_mul_left _ (h a (by simp))
    have r : W * (a.weight * a.vruntime) = a.weight * (a.vruntime * W) := by rw [Nat.mul_comm W, Nat.mul_assoc]
    have u : V * a.weight = a.weight * V := Nat.mul_comm _ _
    simp only [totalWeight, weightedVtime, List.length_cons, Nat.mul_add] at *; omega
theorem pv (l : List SchedEntity) (h : ∀ e ∈ l, 0 < e.weight) (hn : l ≠ []) : ∃ e, e ∈ l ∧ isEligible l e = true := by
  apply Classical.byContradiction; intro c
  have g := pg (weightedVtime l) (totalWeight l) l h (fun e he => Nat.lt_of_not_le (fun k => c ⟨e, he, by simp [isEligible, k]⟩))
  rw [Nat.mul_comm] at g
  have := List.length_pos_iff.2 hn; omega
theorem pm (l : List SchedEntity) (x : SchedEntity) (h : pickMinDeadline l = some x) : x ∈ l := by
  obtain ⟨y, h1, _, h2⟩ := pickMinDeadline_be l x h; rw [h2]; exact h1
theorem pn (l : List SchedEntity) (a : SchedEntity) (h : a ∈ l) : ∃ x, pickMinDeadline l = some x := by
  cases e : pickMinDeadline l with
  | none => exact absurd trivial ((pickMinDeadline_bz_hh l).1 e a h)
  | some x => exact ⟨x, rfl⟩
theorem c1 (l : List SchedEntity) (h : ∀ e ∈ l, 0 < e.weight) (hn : l ≠ []) : ∃ e, pickEevdf l = some e ∧ e ∈ l ∧ isEligible l e = true := by
  obtain ⟨a, h1, h2⟩ := pv l h hn; obtain ⟨x, e⟩ := pn (l.filter (isEligible l)) a (List.mem_filter.2 ⟨h1, h2⟩)
  have m := List.mem_filter.1 (pm _ _ e); exact ⟨x, e, m.1, m.2⟩
--nohint pg
--nohint pv
--nohint pm
--nohint pn
--nohint c1


set_option maxHeartbeats 0 in
theorem step_ok (s : EevdfState) (op : EevdfOp) (h : ValidEevdf s) : ValidEevdf (stepEevdf s op) := by
  simp only [ValidEevdf] at h
  cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEevdf]); (repeat' apply And.intro)))
  · grind [NoDupNat, findEntity, findEntity_mem, findEntity_none, findEntity_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_eid_ap_id, findEntity_pk]
  · grind [findEntity, findEntity_mem, findEntity_none, findEntity_isNone, findEntity_gs, findEntity_gn, findEntity_pk]
  · grind [findEntity, totalWeight, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, totalWeight_append, findEntity_gs, findEntity_gn, totalWeight_app_add, totalWeight_findEntity_fle, findEntity_pk]
  · grind [findEntity, weightedVtime, findEntity_mem, findEntity_none, findEntity_isNone, weightedVtime_findEntity_le, weightedVtime_append, findEntity_gs, findEntity_gn, weightedVtime_app_add, weightedVtime_findEntity_fle, findEntity_pk]
  · grind [findEntity, findEntity_mem, findEntity_none, findEntity_isNone, findEntity_gs, findEntity_gn, findEntity_pk]
  · grind [NoDupNat, removeEntity, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_eid_ap_id, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp]
  · grind [removeEntity, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [removeEntity, totalWeight, totalWeight_append, totalWeight_app_add, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [removeEntity, weightedVtime, weightedVtime_append, weightedVtime_app_add, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [removeEntity, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv]
  · grind [NoDupNat, findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk]
  · grind [findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
  · grind [findEntity, updateEntity, totalWeight, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, totalWeight_append, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, totalWeight_app_add, totalWeight_findEntity_fle, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
  · grind [findEntity, updateEntity, weightedVtime, findEntity_mem, findEntity_none, findEntity_isNone, weightedVtime_findEntity_le, weightedVtime_append, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, weightedVtime_app_add, weightedVtime_findEntity_fle, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
  · grind [findEntity, updateEntity, findEntity_mem, findEntity_none, findEntity_isNone, updateEntity_len_le, updateEntity_len_eq, findEntity_gs, findEntity_gn, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, findEntity_pk]
theorem run_ok (ops : List EevdfOp) : ∀ s, ValidEevdf s → ValidEevdf (runEevdf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEevdf (initEevdf ) := by
  first | (simp [ValidEevdf, initEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]; done) | grind [ValidEevdf, initEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl] | (simp [ValidEevdf, initEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]; omega)
theorem reach_ok  (ops : List EevdfOp) : ValidEevdf (runEevdf (initEevdf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEevdf (initEevdf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEevdf, initEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]; done) | grind [ValidEevdf, initEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl] | (simp [ValidEevdf, initEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]; omega))
  · exact c1 _ (fun e he => ((‹ValidEevdf _›).2.1 e he).1) (by assumption)
  · exact pickMinDeadline_bl _ _ (by assumption) _ (List.mem_filter.2 ⟨by assumption, by assumption⟩) trivial
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · grind [ValidEevdf, stepEevdf, NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEevdf]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findEntity, removeEntity, updateEntity, totalWeight, weightedVtime, isEligible, pickMinDeadline, pickEevdf, findEntity_mem, findEntity_none, findEntity_isNone, totalWeight_findEntity_le, weightedVtime_findEntity_le, totalWeight_append, weightedVtime_append, NoDupNat_append, updateEntity_len_le, updateEntity_len_eq, NoDupNat_app, NoDupNat_cat, findEntity_gs, findEntity_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalWeight_app_add, weightedVtime_app_add, NoDupNat_eid_ap_id, NoDupNat_eid_updateEntity_id, totalWeight_findEntity_fle, weightedVtime_findEntity_fle, removeEntity_xl, removeEntity_xm, removeEntity_xu, removeEntity_xv, NoDupNat_removeEntity_eid_xp, updateEntity_yw, updateEntity_findEntity_fs, updateEntity_findEntity_fo, updateEntity_NoDupNat_yk, findEntity_pk, pickMinDeadline_pk, pickEevdf_pk, pickMinDeadline_be, pickMinDeadline_bl]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
