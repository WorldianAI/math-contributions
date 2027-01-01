/-
  AutoPrize (autoprize.org), problem linux-mm-swapfile-cluster-discard-swapoff-drain-safety
  Accepted 2026-12-31, proof id 60166, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSwapDev_mem (k : Nat) (l : List SwapDev) (e : SwapDev) (h : findSwapDev k l = some e) : e ∈ l ∧ e.devId = k := by
  induction l <;> first | grind [findSwapDev] | grind (splits := 20) [findSwapDev, Option.isSome]
theorem findSwapDev_none (k : Nat) (l : List SwapDev) (h : findSwapDev k l = none) : ∀ e ∈ l, e.devId ≠ k := by
  induction l <;> first | grind [findSwapDev] | grind (splits := 20) [findSwapDev, Option.isSome]
theorem findSwapDev_isNone (k : Nat) (l : List SwapDev) (h : (findSwapDev k l).isSome = false) : findSwapDev k l = none := by
  induction l <;> first | grind [findSwapDev, Option.isSome] | grind (splits := 20) [findSwapDev, Option.isSome, Option.isSome]
theorem findSwapDev_uniq (l : List SwapDev) (e : SwapDev) (hn : NoDupSwapDevs l) (h : e ∈ l) : findSwapDev e.devId l = some e := by
  induction l <;> first | grind [findSwapDev, NoDupSwapDevs] | grind (splits := 20) [findSwapDev, NoDupSwapDevs, Option.isSome]
theorem updSwapDev_mem (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (x : SwapDev) (h : x ∈ updSwapDev k fn l) : x ∈ l ∨ ∃ e, findSwapDev k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSwapDev, updSwapDev] | grind (splits := 20) [findSwapDev, updSwapDev, Option.isSome]
theorem updSwapDev_same (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (hf : ∀ e, (fn e).devId = e.devId) : findSwapDev k (updSwapDev k fn l) = (findSwapDev k l).map fn := by
  induction l <;> first | grind [findSwapDev, updSwapDev] | grind (splits := 20) [findSwapDev, updSwapDev, Option.isSome]
theorem updSwapDev_other (k j : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (hf : ∀ e, (fn e).devId = e.devId) (h : j ≠ k) : findSwapDev j (updSwapDev k fn l) = findSwapDev j l := by
  induction l <;> first | grind [findSwapDev, updSwapDev] | grind (splits := 20) [findSwapDev, updSwapDev, Option.isSome]
theorem updSwapDev_memk (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (x : SwapDev) (hf : ∀ e, (fn e).devId = e.devId) (hn : NoDupSwapDevs l) (h : x ∈ updSwapDev k fn l) : (x ∈ l ∧ x.devId ≠ k) ∨ ∃ e, findSwapDev k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSwapDev, updSwapDev, NoDupSwapDevs, updSwapDev_mem, findSwapDev_mem] | grind (splits := 20) [findSwapDev, updSwapDev, NoDupSwapDevs, updSwapDev_mem, findSwapDev_mem, Option.isSome]
theorem sumSwapUsed_updSwapDev (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (h : findSwapDev k l = some e) : sumSwapUsed (updSwapDev k fn l) + (e.usedSlots) = sumSwapUsed l + ((fn e).usedSlots) := by
  induction l <;> first | grind [findSwapDev, updSwapDev, sumSwapUsed] | grind (splits := 20) [findSwapDev, updSwapDev, sumSwapUsed, Option.isSome]
theorem sumActiveUsable_updSwapDev (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (h : findSwapDev k l = some e) : sumActiveUsable (updSwapDev k fn l) + ((if e.swappedOff then 0 else e.totalSlots - e.badSlots)) = sumActiveUsable l + ((if (fn e).swappedOff then 0 else (fn e).totalSlots - (fn e).badSlots)) := by
  induction l <;> first | grind [findSwapDev, updSwapDev, sumActiveUsable] | grind (splits := 20) [findSwapDev, updSwapDev, sumActiveUsable, Option.isSome]
theorem sumSwapUsed_findSwapDev_le (k : Nat) (l : List SwapDev) (e : SwapDev) (h : findSwapDev k l = some e) : (e.usedSlots) ≤ sumSwapUsed l := by
  induction l <;> first | grind [findSwapDev, sumSwapUsed] | grind (splits := 20) [findSwapDev, sumSwapUsed, Option.isSome]
theorem sumActiveUsable_findSwapDev_le (k : Nat) (l : List SwapDev) (e : SwapDev) (h : findSwapDev k l = some e) : ((if e.swappedOff then 0 else e.totalSlots - e.badSlots)) ≤ sumActiveUsable l := by
  induction l <;> first | grind [findSwapDev, sumActiveUsable] | grind (splits := 20) [findSwapDev, sumActiveUsable, Option.isSome]
theorem updSwapDev_length (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) : (updSwapDev k fn l).length = l.length := by
  induction l <;> first | grind [updSwapDev] | grind (splits := 20) [updSwapDev, Option.isSome]
theorem NoDupSwapDevs_updSwapDev (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (hf : ∀ e, (fn e).devId = e.devId) (h : NoDupSwapDevs l) : NoDupSwapDevs (updSwapDev k fn l) := by
  induction l <;> first | grind [updSwapDev, NoDupSwapDevs, findSwapDev_mem, updSwapDev_mem] | grind (splits := 20) [updSwapDev, NoDupSwapDevs, findSwapDev_mem, updSwapDev_mem, Option.isSome]
theorem sumSwapUsed_append (l m : List SwapDev) : sumSwapUsed (l ++ m) = sumSwapUsed l + sumSwapUsed m := by
  induction l <;> first | grind [sumSwapUsed] | grind (splits := 20) [sumSwapUsed, Option.isSome]
theorem sumActiveUsable_append (l m : List SwapDev) : sumActiveUsable (l ++ m) = sumActiveUsable l + sumActiveUsable m := by
  induction l <;> first | grind [sumActiveUsable] | grind (splits := 20) [sumActiveUsable, Option.isSome]
theorem NoDupSwapDevs_append (l : List SwapDev) (a : SwapDev) (h : NoDupSwapDevs l) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : NoDupSwapDevs (l ++ [a]) := by
  induction l <;> first | grind [NoDupSwapDevs] | grind (splits := 20) [NoDupSwapDevs, Option.isSome]
theorem NoDupSwapDevs_cat_devId (l m : List SwapDev) : NoDupSwapDevs (l ++ m) ↔ NoDupSwapDevs l ∧ NoDupSwapDevs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.devId ≠ y.devId := by
  induction l <;> first | grind [NoDupSwapDevs] | grind (splits := 20) [NoDupSwapDevs, Option.isSome]
theorem findSwapDev_gs (did : Nat) (l : List SwapDev) (x : SwapDev) (h : findSwapDev did l = some x) : x ∈ l ∧ (x.devId == did) := by
  induction l <;> first | grind [findSwapDev] | grind (splits := 20) [findSwapDev, Option.isSome]
theorem findSwapDev_gn (did : Nat) (l : List SwapDev) (h : findSwapDev did l = none) : ∀ x ∈ l, ¬(x.devId == did) := by
  induction l <;> first | grind [findSwapDev] | grind (splits := 20) [findSwapDev, Option.isSome]
theorem countSwapOff_app_add (off : Bool) (l m : List SwapDev) : countSwapOff off (l ++ m) = countSwapOff off l + countSwapOff off m := by
  induction l <;> first | grind [countSwapOff] | grind (splits := 20) [countSwapOff, Option.isSome]
theorem sumSwapUsed_app_add  (l m : List SwapDev) : sumSwapUsed  (l ++ m) = sumSwapUsed  l + sumSwapUsed  m := by
  induction l <;> first | grind [sumSwapUsed] | grind (splits := 20) [sumSwapUsed, Option.isSome]
theorem sumActiveUsable_app_add  (l m : List SwapDev) : sumActiveUsable  (l ++ m) = sumActiveUsable  l + sumActiveUsable  m := by
  induction l <;> first | grind [sumActiveUsable] | grind (splits := 20) [sumActiveUsable, Option.isSome]
theorem countSwapOff_updSwapDev (off : Bool) (k : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (h : findSwapDev k l = some e) : countSwapOff off (updSwapDev k fn l) + ((if e.swappedOff == off then 1 else 0)) = countSwapOff off l + ((if (fn e).swappedOff == off then 1 else 0)) := by
  induction l <;> first | grind [findSwapDev, updSwapDev, countSwapOff] | grind (splits := 20) [findSwapDev, updSwapDev, countSwapOff, Option.isSome]
theorem countSwapOff_findSwapDev_ge (off : Bool) (k : Nat) (l : List SwapDev) (e : SwapDev) (h : findSwapDev k l = some e) : ((if e.swappedOff == off then 1 else 0)) ≤ countSwapOff off l := by
  induction l <;> first | grind [findSwapDev, countSwapOff] | grind (splits := 20) [findSwapDev, countSwapOff, Option.isSome]
theorem NoDupSwapDevs_n_hh (l : List SwapDev) : (NoDupSwapDevs l) ↔ (l.map (·.devId)).Nodup := by
  induction l with
  | nil => simp [NoDupSwapDevs]
  | cons a0 t ih => simp only [NoDupSwapDevs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupSwapDevs_ap_id (a : SwapDev) (l : List SwapDev) (h : NoDupSwapDevs l) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : NoDupSwapDevs (l ++ [a]) := by
  rw [NoDupSwapDevs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updSwapDev_devId_s_hh (did : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (hf_fn : ∀ x, (fn x).devId = x.devId) : ((updSwapDev did fn l).map (·.devId)).Sublist (l.map (·.devId)) := by
  induction l with
  | nil => simp [updSwapDev]
  | cons a0 t ih =>
    simp only [updSwapDev, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupSwapDevs_updSwapDev_id (did : Nat) (fn : SwapDev → SwapDev) (l : List SwapDev) (hf_fn : ∀ x, (fn x).devId = x.devId) (h : NoDupSwapDevs l) : NoDupSwapDevs (updSwapDev did fn l) := by
  rw [NoDupSwapDevs_n_hh] at h ⊢; exact h.sublist (updSwapDev_devId_s_hh did fn l hf_fn)
theorem countSwapOff_findSwapDev_fle (off : Bool) (k0 : Nat) (l0 : List SwapDev) (e0 : SwapDev) (h : findSwapDev k0 l0 = some e0) : (if e0.swappedOff == off then 1 else 0) ≤ countSwapOff off l0 := by
  induction l0 with
  | nil => simp [findSwapDev] at h
  | cons a0 t0 ih =>
    simp only [findSwapDev] at h; split at h
    · cases h; simp only [countSwapOff]; omega
    · have := ih h; simp only [countSwapOff]; omega
theorem sumSwapUsed_findSwapDev_fle  (k0 : Nat) (l0 : List SwapDev) (e0 : SwapDev) (h : findSwapDev k0 l0 = some e0) : e0.usedSlots ≤ sumSwapUsed l0 := by
  induction l0 with
  | nil => simp [findSwapDev] at h
  | cons a0 t0 ih =>
    simp only [findSwapDev] at h; split at h
    · cases h; simp only [sumSwapUsed]; omega
    · have := ih h; simp only [sumSwapUsed]; omega
theorem sumActiveUsable_findSwapDev_fle  (k0 : Nat) (l0 : List SwapDev) (e0 : SwapDev) (h : findSwapDev k0 l0 = some e0) : (if e0.swappedOff then 0 else e0.totalSlots - e0.badSlots) ≤ sumActiveUsable l0 := by
  induction l0 with
  | nil => simp [findSwapDev] at h
  | cons a0 t0 ih =>
    simp only [findSwapDev] at h; split at h
    · cases h; simp only [sumActiveUsable]; omega
    · have := ih h; simp only [sumActiveUsable]; omega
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
theorem NoDupSwapDevs_SwapDev_devId_uq_hh (l : List SwapDev) (hn : NoDupSwapDevs l) (x y : SwapDev) (hx : x ∈ l) (hy : y ∈ l) (e : x.devId = y.devId) : x = y := by
  rw [NoDupSwapDevs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updSwapDev_yw (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (x : SwapDev) (h : x ∈ updSwapDev did0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.devId = did0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSwapDev] at h
  | cons a0 t ih => simp only [updSwapDev] at h; grind
theorem updSwapDev_yz_hh (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (h : ∀ y ∈ l, y.devId ≠ did0) : updSwapDev did0 fn0 l = l := by
  induction l with
  | nil => simp [updSwapDev]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updSwapDev, *]
theorem updSwapDev_devId_yk_hh (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (hf : ∀ y, (fn0 y).devId = y.devId) (hn : (l.map (·.devId)).Nodup) (x : SwapDev) (h : x ∈ updSwapDev did0 fn0 l) : (x ∈ l ∧ x.devId ≠ did0) ∨ ∃ y ∈ l, y.devId = did0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSwapDev] at h
  | cons a0 t ih => have hz := updSwapDev_yz_hh did0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updSwapDev] at h; grind
theorem countSwapOff_updSwapDev_ym_hh (off0 : Bool) (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (hn : (l.map (·.devId)).Nodup) (hm : e ∈ l) (hk : e.devId = did0) : countSwapOff off0 (updSwapDev did0 fn0 l) + countSwapOff off0 [e] = countSwapOff off0 l + countSwapOff off0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSwapDev_yz_hh did0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSwapDev, countSwapOff, w, hk]; try omega
    · have := i g; have c : ¬ (a0.devId = did0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSwapDev, countSwapOff, c] at *; omega
theorem countSwapOff_updSwapDev_NoDupSwapDevs_yp_hh (off0 : Bool) (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (hn : NoDupSwapDevs l) (hm : e ∈ l) (hk : e.devId = did0) : countSwapOff off0 (updSwapDev did0 fn0 l) + countSwapOff off0 [e] = countSwapOff off0 l + countSwapOff off0 [fn0 e] := by
  rw [NoDupSwapDevs_n_hh] at hn; exact countSwapOff_updSwapDev_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countSwapOff_updSwapDev_NoDupSwapDevs_yp_hh => countSwapOff off0 (updSwapDev did0 fn0 l), e ∈ l
theorem sumSwapUsed_updSwapDev_ym_hh  (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (hn : (l.map (·.devId)).Nodup) (hm : e ∈ l) (hk : e.devId = did0) : sumSwapUsed  (updSwapDev did0 fn0 l) + sumSwapUsed  [e] = sumSwapUsed  l + sumSwapUsed  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSwapDev_yz_hh did0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSwapDev, sumSwapUsed, w, hk]; try omega
    · have := i g; have c : ¬ (a0.devId = did0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSwapDev, sumSwapUsed, c] at *; omega
theorem sumSwapUsed_updSwapDev_NoDupSwapDevs_yp_hh  (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (hn : NoDupSwapDevs l) (hm : e ∈ l) (hk : e.devId = did0) : sumSwapUsed  (updSwapDev did0 fn0 l) + sumSwapUsed  [e] = sumSwapUsed  l + sumSwapUsed  [fn0 e] := by
  rw [NoDupSwapDevs_n_hh] at hn; exact sumSwapUsed_updSwapDev_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumSwapUsed_updSwapDev_NoDupSwapDevs_yp_hh => sumSwapUsed  (updSwapDev did0 fn0 l), e ∈ l
theorem sumActiveUsable_updSwapDev_ym_hh  (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (hn : (l.map (·.devId)).Nodup) (hm : e ∈ l) (hk : e.devId = did0) : sumActiveUsable  (updSwapDev did0 fn0 l) + sumActiveUsable  [e] = sumActiveUsable  l + sumActiveUsable  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSwapDev_yz_hh did0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSwapDev, sumActiveUsable, w, hk]; try omega
    · have := i g; have c : ¬ (a0.devId = did0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSwapDev, sumActiveUsable, c] at *; omega
theorem sumActiveUsable_updSwapDev_NoDupSwapDevs_yp_hh  (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (e : SwapDev) (hn : NoDupSwapDevs l) (hm : e ∈ l) (hk : e.devId = did0) : sumActiveUsable  (updSwapDev did0 fn0 l) + sumActiveUsable  [e] = sumActiveUsable  l + sumActiveUsable  [fn0 e] := by
  rw [NoDupSwapDevs_n_hh] at hn; exact sumActiveUsable_updSwapDev_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumActiveUsable_updSwapDev_NoDupSwapDevs_yp_hh => sumActiveUsable  (updSwapDev did0 fn0 l), e ∈ l
theorem updSwapDev_findSwapDev_fs (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (hf : ∀ y, (fn0 y).devId = y.devId) : findSwapDev did0 (updSwapDev did0 fn0 l) = (findSwapDev did0 l).map fn0 := by
  induction l with
  | nil => simp [updSwapDev, findSwapDev]
  | cons a0 t ih => by_cases c : a0.devId = did0 <;> simp [updSwapDev, findSwapDev, c, hf, ih]
theorem updSwapDev_findSwapDev_fo (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (j : Nat) (hf : ∀ y, (fn0 y).devId = y.devId) (hj : j ≠ did0) : findSwapDev j (updSwapDev did0 fn0 l) = findSwapDev j l := by
  induction l with
  | nil => simp [updSwapDev, findSwapDev]
  | cons a0 t ih => by_cases c : a0.devId = did0 <;> by_cases c2 : a0.devId = j <;> first | (simp [updSwapDev, findSwapDev, c, c2, hf, ih]; done) | (simp [updSwapDev, findSwapDev, c, c2, hf, ih] <;> simp_all; done) | grind [updSwapDev, findSwapDev]
theorem updSwapDev_NoDupSwapDevs_yi_hh (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (y : SwapDev) (hn : NoDupSwapDevs l) (h : y ∈ l) : (y ∈ updSwapDev did0 fn0 l ∧ y.devId ≠ did0) ∨ (fn0 y ∈ updSwapDev did0 fn0 l ∧ y.devId = did0) := by
  rw [NoDupSwapDevs_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updSwapDev_yz_hh did0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.devId = did0
      · exact Or.inr ⟨by simp [updSwapDev, c], c⟩
      · exact Or.inl ⟨by simp [updSwapDev, c], c⟩
    · by_cases c : a0.devId = did0
      · have e : y.devId ≠ did0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updSwapDev, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updSwapDev, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updSwapDev, c, q.1], q.2⟩
grind_pattern updSwapDev_NoDupSwapDevs_yi_hh => updSwapDev did0 fn0 l, y ∈ l
theorem updSwapDev_NoDupSwapDevs_ye_hh (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (e x : SwapDev) (hf : ∀ y, (fn0 y).devId = y.devId) (hn : NoDupSwapDevs l) (hm : e ∈ l) (hk : e.devId = did0) (h : x ∈ updSwapDev did0 fn0 l) : (x ∈ l ∧ x.devId ≠ did0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupSwapDevs_n_hh] at q
  rcases updSwapDev_devId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupSwapDevs_SwapDev_devId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updSwapDev_NoDupSwapDevs_ye_hh => x ∈ updSwapDev did0 fn0 l, e ∈ l
theorem updSwapDev_NoDupSwapDevs_yk (did0 : Nat) (fn0 : SwapDev → SwapDev) (l : List SwapDev) (hf : ∀ y, (fn0 y).devId = y.devId) (hn : NoDupSwapDevs l) (x : SwapDev) (h : x ∈ updSwapDev did0 fn0 l) : (x ∈ l ∧ x.devId ≠ did0) ∨ ∃ y ∈ l, y.devId = did0 ∧ x = fn0 y := by
  rw [NoDupSwapDevs_n_hh] at hn; exact updSwapDev_devId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSwapDev_pk_hh (did0 : Nat) (l : List SwapDev) (e : SwapDev) (h : findSwapDev did0 l = some e) : e ∈ l ∧ (e.devId == did0) := by
  induction l generalizing e with
  | nil => simp [findSwapDev] at h
  | cons a0 t ih => first | grind [findSwapDev] | (simp only [findSwapDev] at h; (repeat' split at h) <;> grind)
grind_pattern findSwapDev_pk_hh => findSwapDev did0 l, some e
theorem findSwapDev_pk (did0 : Nat) (l : List SwapDev) (e : SwapDev) (h : findSwapDev did0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSwapDev] at h
  | cons a0 t ih => first | grind [findSwapDev] | (simp only [findSwapDev] at h; (repeat' split at h) <;> grind)
theorem countSwapOff_ml_hh (off0 : Bool) (l : List SwapDev) (e : SwapDev) (h : e ∈ l) : countSwapOff off0 [e] ≤ countSwapOff off0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSwapOff]; omega
                    · have := ih g; simp only [countSwapOff] at *; omega
grind_pattern countSwapOff_ml_hh => countSwapOff off0 l, e ∈ l
theorem sumSwapUsed_ml_hh  (l : List SwapDev) (e : SwapDev) (h : e ∈ l) : sumSwapUsed  [e] ≤ sumSwapUsed  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumSwapUsed]; omega
                    · have := ih g; simp only [sumSwapUsed] at *; omega
grind_pattern sumSwapUsed_ml_hh => sumSwapUsed  l, e ∈ l
theorem sumActiveUsable_ml_hh  (l : List SwapDev) (e : SwapDev) (h : e ∈ l) : sumActiveUsable  [e] ≤ sumActiveUsable  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumActiveUsable]; omega
                    · have := ih g; simp only [sumActiveUsable] at *; omega
grind_pattern sumActiveUsable_ml_hh => sumActiveUsable  l, e ∈ l
theorem NoDupSwapDevs_pw_hh (l : List SwapDev) : NoDupSwapDevs l ↔ l.Pairwise (fun uu vv => uu.devId ≠ vv.devId) := by
  induction l with
  | nil => simp [NoDupSwapDevs]
  | cons a t ih => first | (simp only [NoDupSwapDevs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupSwapDevs]
    | cons c u =>
      simp only [NoDupSwapDevs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupSwapDevs_sl_hh (l m : List SwapDev) (h : m.Sublist l) (h2 : NoDupSwapDevs l) : NoDupSwapDevs m := by
  rw [NoDupSwapDevs_pw_hh] at *; exact h2.sublist h
theorem NoDupSwapDevs_tail_sq (l : List SwapDev) (h : NoDupSwapDevs l) : NoDupSwapDevs l.tail := NoDupSwapDevs_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupSwapDevs_dropLast_sq (l : List SwapDev) (h : NoDupSwapDevs l) : NoDupSwapDevs l.dropLast := NoDupSwapDevs_sl_hh _ _ (List.dropLast_sublist _) h
theorem cl (l : List SwapDev) (h : ∀ d ∈ l, d.usedSlots + d.badSlots ≤ d.totalSlots ∧ (d.swappedOff = true → d.usedSlots = 0)) : sumSwapUsed l ≤ sumActiveUsable l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have := ih (fun x hx => h x (by simp [hx])); have q := h a (by simp)
    simp only [sumSwapUsed, sumActiveUsable]
    cases e : a.swappedOff <;> simp [e] at q ⊢ <;> omega
theorem ce (k : Nat) (l : List SwapDev) (p : SwapDev) (h : ∀ d ∈ l, d.usedSlots + d.badSlots ≤ d.totalSlots ∧ (d.swappedOff = true → d.usedSlots = 0)) (hf : findSwapDev k l = some p) (ha : p.swappedOff = false) : sumSwapUsed l + (p.totalSlots - p.badSlots) ≤ sumActiveUsable l + p.usedSlots ∧ p.usedSlots ≤ sumSwapUsed l := by
  induction l with
  | nil => simp [findSwapDev] at hf
  | cons a t ih =>
    have q := h a (by simp); have r : ∀ d ∈ t, _ := fun x hx => h x (by simp [hx])
    simp only [findSwapDev] at hf; simp only [sumSwapUsed, sumActiveUsable]; split at hf
    · cases hf; have := cl t r; simp [ha]; omega
    · have := ih r hf
      cases e : a.swappedOff <;> simp [e] at q ⊢ <;> omega
theorem cs (k : Nat) (s : SwapfileState) (p : SwapDev) (hv : ValidSwapfile s) (hf : findSwapDev k s.devs = some p) (ha : p.swappedOff = false) : s.totalUsedSlots + (p.totalSlots - p.badSlots) ≤ s.totalUsableSlots + p.usedSlots ∧ p.usedSlots ≤ s.totalUsedSlots := by
  have := ce k _ p (fun x hx => ⟨(hv.2.1 x hx).2.2.1, fun q => ((hv.2.1 x hx).2.2.2 q).2⟩) hf ha
  have a := hv.2.2.2.2.1; have b := hv.2.2.2.2.2.1; omega
--nohint cl
--nohint ce
--stepalt (have q := cs _ s _ hv0 (by assumption) (by simp_all); simp only at *; omega)

set_option maxHeartbeats 0 in
theorem step_ok (s : SwapfileState) (op : SwapOp) (h : ValidSwapfile s) : ValidSwapfile (stepSwapfile s op) := by
  have hv0 := h
  simp only [ValidSwapfile] at h
  cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSwapfile]); (repeat' apply And.intro)))
  · grind []
  · grind [NoDupSwapDevs, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, NoDupSwapDevs_ap_id, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq]
  · grind []
  · grind [countSwapOff, countSwapOff_app_add]
  · grind [countSwapOff, countSwapOff_app_add]
  · grind [sumSwapUsed, sumSwapUsed_append, sumSwapUsed_app_add]
  · grind [sumActiveUsable, sumActiveUsable_append, sumActiveUsable_app_add]
  · omega
  · omega
  · grind [findSwapDev, updSwapDev, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, updSwapDev_length, NoDupSwapDevs_updSwapDev, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq]
  · grind [findSwapDev, updSwapDev, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumSwapUsed, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumSwapUsed_updSwapDev, sumSwapUsed_findSwapDev_le, updSwapDev_length, sumSwapUsed_append, findSwapDev_gs, findSwapDev_gn, sumSwapUsed_app_add, sumSwapUsed_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumActiveUsable, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumActiveUsable_updSwapDev, sumActiveUsable_findSwapDev_le, updSwapDev_length, sumActiveUsable_append, findSwapDev_gs, findSwapDev_gn, sumActiveUsable_app_add, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · rename_i d e a b c; have q := cs _ s _ h e (by simpa using a); omega
  · omega
  · grind [findSwapDev, updSwapDev, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, updSwapDev_length, NoDupSwapDevs_updSwapDev, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq]
  · grind [findSwapDev, updSwapDev, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, updSwapDev_length, NoDupSwapDevs_updSwapDev, findSwapDev_gs, findSwapDev_gn, countSwapOff_updSwapDev, NoDupSwapDevs_updSwapDev_id, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumSwapUsed, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumSwapUsed_updSwapDev, sumSwapUsed_findSwapDev_le, updSwapDev_length, sumSwapUsed_append, findSwapDev_gs, findSwapDev_gn, sumSwapUsed_app_add, sumSwapUsed_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumActiveUsable, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumActiveUsable_updSwapDev, sumActiveUsable_findSwapDev_le, updSwapDev_length, sumActiveUsable_append, findSwapDev_gs, findSwapDev_gn, sumActiveUsable_app_add, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · omega
  · grind [findSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_gs, findSwapDev_gn, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, updSwapDev_length, NoDupSwapDevs_updSwapDev, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq]
  · grind [findSwapDev, updSwapDev, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumSwapUsed, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumSwapUsed_updSwapDev, sumSwapUsed_findSwapDev_le, updSwapDev_length, sumSwapUsed_append, findSwapDev_gs, findSwapDev_gn, sumSwapUsed_app_add, sumSwapUsed_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumActiveUsable, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumActiveUsable_updSwapDev, sumActiveUsable_findSwapDev_le, updSwapDev_length, sumActiveUsable_append, findSwapDev_gs, findSwapDev_gn, sumActiveUsable_app_add, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · omega
  · omega
  · grind [findSwapDev, updSwapDev, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, updSwapDev_length, NoDupSwapDevs_updSwapDev, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq]
  · grind [findSwapDev, updSwapDev, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, countSwapOff, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_length, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, countSwapOff_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumSwapUsed, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumSwapUsed_updSwapDev, sumSwapUsed_findSwapDev_le, updSwapDev_length, sumSwapUsed_append, findSwapDev_gs, findSwapDev_gn, sumSwapUsed_app_add, sumSwapUsed_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · grind [findSwapDev, updSwapDev, sumActiveUsable, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, updSwapDev_mem, updSwapDev_same, updSwapDev_other, sumActiveUsable_updSwapDev, sumActiveUsable_findSwapDev_le, updSwapDev_length, sumActiveUsable_append, findSwapDev_gs, findSwapDev_gn, sumActiveUsable_app_add, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, findSwapDev_pk]
  · rename_i d e a c; simp at a; have q := cs _ s _ h e a.1; omega
  · omega
theorem run_ok (ops : List SwapOp) : ∀ s, ValidSwapfile s → ValidSwapfile (runSwapfile s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSwapfile (initSwapfile ) := by
  first | (simp [ValidSwapfile, initSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]; done) | grind [ValidSwapfile, initSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs] | (simp [ValidSwapfile, initSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]; omega)
theorem reach_ok  (ops : List SwapOp) : ValidSwapfile (runSwapfile (initSwapfile ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSwapfile (initSwapfile ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSwapfile, initSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]; done) | grind [ValidSwapfile, initSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs] | (simp [ValidSwapfile, initSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]; omega))
  · grind [ValidSwapfile, stepSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]
  · grind [ValidSwapfile, stepSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]
  · grind [ValidSwapfile, stepSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]
  · grind [ValidSwapfile, stepSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]
  · (simp_all [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, initSwapfile, stepSwapfile, runSwapfile, NoDupSwapDevs, ValidSwapfile, swapfileWitnessTrace, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]; done)
  · (simp_all [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, initSwapfile, stepSwapfile, runSwapfile, NoDupSwapDevs, ValidSwapfile, swapfileWitnessTrace, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]; done)
  · grind [ValidSwapfile, stepSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]
  · grind [ValidSwapfile, stepSwapfile, findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | rfl | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | rfl | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | rfl | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | rfl | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSwapfile]) <;> (repeat' split) <;> first | rfl | grind [findSwapDev, updSwapDev, countSwapOff, sumSwapUsed, sumActiveUsable, NoDupSwapDevs, findSwapDev_mem, findSwapDev_none, findSwapDev_isNone, findSwapDev_uniq, updSwapDev_mem, updSwapDev_same, updSwapDev_other, updSwapDev_memk, sumSwapUsed_updSwapDev, sumActiveUsable_updSwapDev, sumSwapUsed_findSwapDev_le, sumActiveUsable_findSwapDev_le, updSwapDev_length, NoDupSwapDevs_updSwapDev, sumSwapUsed_append, sumActiveUsable_append, NoDupSwapDevs_append, NoDupSwapDevs_cat_devId, findSwapDev_gs, findSwapDev_gn, countSwapOff_app_add, sumSwapUsed_app_add, sumActiveUsable_app_add, countSwapOff_updSwapDev, countSwapOff_findSwapDev_ge, NoDupSwapDevs_ap_id, NoDupSwapDevs_updSwapDev_id, countSwapOff_findSwapDev_fle, sumSwapUsed_findSwapDev_fle, sumActiveUsable_findSwapDev_fle, updSwapDev_yw, updSwapDev_findSwapDev_fs, updSwapDev_findSwapDev_fo, updSwapDev_NoDupSwapDevs_yk, findSwapDev_pk, NoDupSwapDevs_tail_sq, NoDupSwapDevs_dropLast_sq, cs]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
