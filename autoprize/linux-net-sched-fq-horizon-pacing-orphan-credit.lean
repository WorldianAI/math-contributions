/-
  AutoPrize (autoprize.org), problem linux-net-sched-fq-horizon-pacing-orphan-credit
  Accepted 2026-12-31, proof id 61222, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFlow_mem (k : Nat) (l : List FqFlow) (e : FqFlow) (h : findFlow k l = some e) : e ∈ l ∧ e.flowId = k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_none (k : Nat) (l : List FqFlow) (h : findFlow k l = none) : ∀ e ∈ l, e.flowId ≠ k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_isNone (k : Nat) (l : List FqFlow) (h : (findFlow k l).isSome = false) : findFlow k l = none := by
  induction l <;> first | grind [findFlow, Option.isSome] | grind (splits := 20) [findFlow, Option.isSome, Option.isSome]
theorem updateFlow_mem (k : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (x : FqFlow) (h : x ∈ updateFlow k fn l) : x ∈ l ∨ ∃ e, findFlow k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFlow, updateFlow] | grind (splits := 20) [findFlow, updateFlow, Option.isSome]
theorem updateFlow_same (k : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (hf : ∀ e, (fn e).flowId = e.flowId) : findFlow k (updateFlow k fn l) = (findFlow k l).map fn := by
  induction l <;> first | grind [findFlow, updateFlow] | grind (splits := 20) [findFlow, updateFlow, Option.isSome]
theorem updateFlow_other (k j : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (hf : ∀ e, (fn e).flowId = e.flowId) (h : j ≠ k) : findFlow j (updateFlow k fn l) = findFlow j l := by
  induction l <;> first | grind [findFlow, updateFlow] | grind (splits := 20) [findFlow, updateFlow, Option.isSome]
theorem totalQueued_updateFlow (k : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (h : findFlow k l = some e) : totalQueued (updateFlow k fn l) + (e.queue.length) = totalQueued l + ((fn e).queue.length) := by
  induction l <;> first | grind [findFlow, updateFlow, totalQueued] | grind (splits := 20) [findFlow, updateFlow, totalQueued, Option.isSome]
theorem totalQueuedOrphans_updateFlow (k : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (h : findFlow k l = some e) : totalQueuedOrphans (updateFlow k fn l) + ((e.queue.filter (·.isOrphan)).length) = totalQueuedOrphans l + (((fn e).queue.filter (·.isOrphan)).length) := by
  induction l <;> first | grind [findFlow, updateFlow, totalQueuedOrphans] | grind (splits := 20) [findFlow, updateFlow, totalQueuedOrphans, Option.isSome]
theorem totalCredits_updateFlow (k : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (h : findFlow k l = some e) : totalCredits (updateFlow k fn l) + (e.credit) = totalCredits l + ((fn e).credit) := by
  induction l <;> first | grind [findFlow, updateFlow, totalCredits] | grind (splits := 20) [findFlow, updateFlow, totalCredits, Option.isSome]
theorem totalQueued_findFlow_le (k : Nat) (l : List FqFlow) (e : FqFlow) (h : findFlow k l = some e) : (e.queue.length) ≤ totalQueued l := by
  induction l <;> first | grind [findFlow, totalQueued] | grind (splits := 20) [findFlow, totalQueued, Option.isSome]
theorem totalQueuedOrphans_findFlow_le (k : Nat) (l : List FqFlow) (e : FqFlow) (h : findFlow k l = some e) : ((e.queue.filter (·.isOrphan)).length) ≤ totalQueuedOrphans l := by
  induction l <;> first | grind [findFlow, totalQueuedOrphans] | grind (splits := 20) [findFlow, totalQueuedOrphans, Option.isSome]
theorem totalCredits_findFlow_le (k : Nat) (l : List FqFlow) (e : FqFlow) (h : findFlow k l = some e) : (e.credit) ≤ totalCredits l := by
  induction l <;> first | grind [findFlow, totalCredits] | grind (splits := 20) [findFlow, totalCredits, Option.isSome]
theorem updateFlow_length (k : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) : (updateFlow k fn l).length = l.length := by
  induction l <;> first | grind [updateFlow] | grind (splits := 20) [updateFlow, Option.isSome]
theorem totalQueued_append (l m : List FqFlow) : totalQueued (l ++ m) = totalQueued l + totalQueued m := by
  induction l <;> first | grind [totalQueued] | grind (splits := 20) [totalQueued, Option.isSome]
theorem totalQueuedOrphans_append (l m : List FqFlow) : totalQueuedOrphans (l ++ m) = totalQueuedOrphans l + totalQueuedOrphans m := by
  induction l <;> first | grind [totalQueuedOrphans] | grind (splits := 20) [totalQueuedOrphans, Option.isSome]
theorem totalCredits_append (l m : List FqFlow) : totalCredits (l ++ m) = totalCredits l + totalCredits m := by
  induction l <;> first | grind [totalCredits] | grind (splits := 20) [totalCredits, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findFlow_gs (fid : Nat) (l : List FqFlow) (x : FqFlow) (h : findFlow fid l = some x) : x ∈ l ∧ (x.flowId == fid) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_gn (fid : Nat) (l : List FqFlow) (h : findFlow fid l = none) : ∀ x ∈ l, ¬(x.flowId == fid) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem totalQueued_app_add  (l m : List FqFlow) : totalQueued  (l ++ m) = totalQueued  l + totalQueued  m := by
  induction l <;> first | grind [totalQueued] | grind (splits := 20) [totalQueued, Option.isSome]
theorem totalQueuedOrphans_app_add  (l m : List FqFlow) : totalQueuedOrphans  (l ++ m) = totalQueuedOrphans  l + totalQueuedOrphans  m := by
  induction l <;> first | grind [totalQueuedOrphans] | grind (splits := 20) [totalQueuedOrphans, Option.isSome]
theorem totalCredits_app_add  (l m : List FqFlow) : totalCredits  (l ++ m) = totalCredits  l + totalCredits  m := by
  induction l <;> first | grind [totalCredits] | grind (splits := 20) [totalCredits, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_flowId_ap_id (a : FqFlow) (l : List FqFlow) (h : NoDupNat (l.map (·.flowId))) (h2 : ∀ x ∈ l, x.flowId ≠ a.flowId) : NoDupNat ((l ++ [a]).map (·.flowId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateFlow_flowId_s_hh (fid : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (hf_fn : ∀ x, (fn x).flowId = x.flowId) : ((updateFlow fid fn l).map (·.flowId)).Sublist (l.map (·.flowId)) := by
  induction l with
  | nil => simp [updateFlow]
  | cons a0 t ih =>
    simp only [updateFlow, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_flowId_updateFlow_id (fid : Nat) (fn : FqFlow → FqFlow) (l : List FqFlow) (hf_fn : ∀ x, (fn x).flowId = x.flowId) (h : NoDupNat (l.map (·.flowId))) : NoDupNat ((updateFlow fid fn l).map (·.flowId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateFlow_flowId_s_hh fid fn l hf_fn)
theorem totalQueued_findFlow_fle  (k0 : Nat) (l0 : List FqFlow) (e0 : FqFlow) (h : findFlow k0 l0 = some e0) : e0.queue.length ≤ totalQueued l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; split at h
    · cases h; simp only [totalQueued]; omega
    · have := ih h; simp only [totalQueued]; omega
theorem totalQueuedOrphans_findFlow_fle  (k0 : Nat) (l0 : List FqFlow) (e0 : FqFlow) (h : findFlow k0 l0 = some e0) : (e0.queue.filter (·.isOrphan)).length ≤ totalQueuedOrphans l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; split at h
    · cases h; simp only [totalQueuedOrphans]; omega
    · have := ih h; simp only [totalQueuedOrphans]; omega
theorem totalCredits_findFlow_fle  (k0 : Nat) (l0 : List FqFlow) (e0 : FqFlow) (h : findFlow k0 l0 = some e0) : e0.credit ≤ totalCredits l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; split at h
    · cases h; simp only [totalCredits]; omega
    · have := ih h; simp only [totalCredits]; omega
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
theorem NoDupNat_FqFlow_flowId_uq_hh (l : List FqFlow) (hn : NoDupNat (l.map (·.flowId))) (x y : FqFlow) (hx : x ∈ l) (hy : y ∈ l) (e : x.flowId = y.flowId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_FqFlow_flowId_ax_hh (l : List FqFlow) (a : FqFlow) (hn : NoDupNat (l.map (·.flowId))) (h : ∀ y ∈ l, y.flowId ≠ a.flowId) : NoDupNat ((l ++ [a]).map (·.flowId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateFlow_yw (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (x : FqFlow) (h : x ∈ updateFlow fid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.flowId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateFlow] at h
  | cons a0 t ih => simp only [updateFlow] at h; grind
theorem updateFlow_yz_hh (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (h : ∀ y ∈ l, y.flowId ≠ fid0) : updateFlow fid0 fn0 l = l := by
  induction l with
  | nil => simp [updateFlow]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateFlow, *]
theorem updateFlow_flowId_yk_hh (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (hf : ∀ y, (fn0 y).flowId = y.flowId) (hn : (l.map (·.flowId)).Nodup) (x : FqFlow) (h : x ∈ updateFlow fid0 fn0 l) : (x ∈ l ∧ x.flowId ≠ fid0) ∨ ∃ y ∈ l, y.flowId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateFlow] at h
  | cons a0 t ih => have hz := updateFlow_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateFlow] at h; grind
theorem totalQueued_updateFlow_ym_hh  (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (hn : (l.map (·.flowId)).Nodup) (hm : e ∈ l) (hk : e.flowId = fid0) : totalQueued  (updateFlow fid0 fn0 l) + totalQueued  [e] = totalQueued  l + totalQueued  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateFlow_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateFlow, totalQueued, w, hk]; try omega
    · have := i g; have c : ¬ (a0.flowId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateFlow, totalQueued, c] at *; omega
theorem totalQueued_updateFlow_NoDupNat_yp_hh  (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (hn : NoDupNat (l.map (·.flowId))) (hm : e ∈ l) (hk : e.flowId = fid0) : totalQueued  (updateFlow fid0 fn0 l) + totalQueued  [e] = totalQueued  l + totalQueued  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact totalQueued_updateFlow_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern totalQueued_updateFlow_NoDupNat_yp_hh => totalQueued  (updateFlow fid0 fn0 l), e ∈ l
theorem totalQueuedOrphans_updateFlow_ym_hh  (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (hn : (l.map (·.flowId)).Nodup) (hm : e ∈ l) (hk : e.flowId = fid0) : totalQueuedOrphans  (updateFlow fid0 fn0 l) + totalQueuedOrphans  [e] = totalQueuedOrphans  l + totalQueuedOrphans  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateFlow_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateFlow, totalQueuedOrphans, w, hk]; try omega
    · have := i g; have c : ¬ (a0.flowId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateFlow, totalQueuedOrphans, c] at *; omega
theorem totalQueuedOrphans_updateFlow_NoDupNat_yp_hh  (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (hn : NoDupNat (l.map (·.flowId))) (hm : e ∈ l) (hk : e.flowId = fid0) : totalQueuedOrphans  (updateFlow fid0 fn0 l) + totalQueuedOrphans  [e] = totalQueuedOrphans  l + totalQueuedOrphans  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact totalQueuedOrphans_updateFlow_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern totalQueuedOrphans_updateFlow_NoDupNat_yp_hh => totalQueuedOrphans  (updateFlow fid0 fn0 l), e ∈ l
theorem totalCredits_updateFlow_ym_hh  (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (hn : (l.map (·.flowId)).Nodup) (hm : e ∈ l) (hk : e.flowId = fid0) : totalCredits  (updateFlow fid0 fn0 l) + totalCredits  [e] = totalCredits  l + totalCredits  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateFlow_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateFlow, totalCredits, w, hk]; try omega
    · have := i g; have c : ¬ (a0.flowId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateFlow, totalCredits, c] at *; omega
theorem totalCredits_updateFlow_NoDupNat_yp_hh  (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (e : FqFlow) (hn : NoDupNat (l.map (·.flowId))) (hm : e ∈ l) (hk : e.flowId = fid0) : totalCredits  (updateFlow fid0 fn0 l) + totalCredits  [e] = totalCredits  l + totalCredits  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact totalCredits_updateFlow_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern totalCredits_updateFlow_NoDupNat_yp_hh => totalCredits  (updateFlow fid0 fn0 l), e ∈ l
theorem updateFlow_findFlow_fs (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (hf : ∀ y, (fn0 y).flowId = y.flowId) : findFlow fid0 (updateFlow fid0 fn0 l) = (findFlow fid0 l).map fn0 := by
  induction l with
  | nil => simp [updateFlow, findFlow]
  | cons a0 t ih => by_cases c : a0.flowId = fid0 <;> simp [updateFlow, findFlow, c, hf, ih]
theorem updateFlow_findFlow_fo (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (j : Nat) (hf : ∀ y, (fn0 y).flowId = y.flowId) (hj : j ≠ fid0) : findFlow j (updateFlow fid0 fn0 l) = findFlow j l := by
  induction l with
  | nil => simp [updateFlow, findFlow]
  | cons a0 t ih => by_cases c : a0.flowId = fid0 <;> by_cases c2 : a0.flowId = j <;> first | (simp [updateFlow, findFlow, c, c2, hf, ih]; done) | (simp [updateFlow, findFlow, c, c2, hf, ih] <;> simp_all; done) | grind [updateFlow, findFlow]
theorem updateFlow_NoDupNat_yi_hh (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (y : FqFlow) (hn : NoDupNat (l.map (·.flowId))) (h : y ∈ l) : (y ∈ updateFlow fid0 fn0 l ∧ y.flowId ≠ fid0) ∨ (fn0 y ∈ updateFlow fid0 fn0 l ∧ y.flowId = fid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateFlow_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.flowId = fid0
      · exact Or.inr ⟨by simp [updateFlow, c], c⟩
      · exact Or.inl ⟨by simp [updateFlow, c], c⟩
    · by_cases c : a0.flowId = fid0
      · have e : y.flowId ≠ fid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateFlow, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateFlow, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateFlow, c, q.1], q.2⟩
grind_pattern updateFlow_NoDupNat_yi_hh => updateFlow fid0 fn0 l, y ∈ l
theorem updateFlow_NoDupNat_ye_hh (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (e x : FqFlow) (hf : ∀ y, (fn0 y).flowId = y.flowId) (hn : NoDupNat (l.map (·.flowId))) (hm : e ∈ l) (hk : e.flowId = fid0) (h : x ∈ updateFlow fid0 fn0 l) : (x ∈ l ∧ x.flowId ≠ fid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateFlow_flowId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_FqFlow_flowId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateFlow_NoDupNat_ye_hh => x ∈ updateFlow fid0 fn0 l, e ∈ l
theorem updateFlow_NoDupNat_yk (fid0 : Nat) (fn0 : FqFlow → FqFlow) (l : List FqFlow) (hf : ∀ y, (fn0 y).flowId = y.flowId) (hn : NoDupNat (l.map (·.flowId))) (x : FqFlow) (h : x ∈ updateFlow fid0 fn0 l) : (x ∈ l ∧ x.flowId ≠ fid0) ∨ ∃ y ∈ l, y.flowId = fid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateFlow_flowId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findFlow_pk_hh (fid0 : Nat) (l : List FqFlow) (e : FqFlow) (h : findFlow fid0 l = some e) : e ∈ l ∧ (e.flowId == fid0) := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
grind_pattern findFlow_pk_hh => findFlow fid0 l, some e
theorem findFlow_pk (fid0 : Nat) (l : List FqFlow) (e : FqFlow) (h : findFlow fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
theorem totalQueued_ml_hh  (l : List FqFlow) (e : FqFlow) (h : e ∈ l) : totalQueued  [e] ≤ totalQueued  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalQueued]; omega
                    · have := ih g; simp only [totalQueued] at *; omega
grind_pattern totalQueued_ml_hh => totalQueued  l, e ∈ l
theorem totalQueuedOrphans_ml_hh  (l : List FqFlow) (e : FqFlow) (h : e ∈ l) : totalQueuedOrphans  [e] ≤ totalQueuedOrphans  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalQueuedOrphans]; omega
                    · have := ih g; simp only [totalQueuedOrphans] at *; omega
grind_pattern totalQueuedOrphans_ml_hh => totalQueuedOrphans  l, e ∈ l
theorem totalCredits_ml_hh  (l : List FqFlow) (e : FqFlow) (h : e ∈ l) : totalCredits  [e] ≤ totalCredits  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [totalCredits]; omega
                    · have := ih g; simp only [totalCredits] at *; omega
grind_pattern totalCredits_ml_hh => totalCredits  l, e ∈ l
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
def cn (g : FqFlow → Nat) : List FqFlow → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : FqFlow → Nat) (l : List FqFlow) (x : FqFlow) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : FqFlow → FqFlow) (l : List FqFlow) (p : FqFlow) (h : findFlow i l = some p) (n : NoDupNat (l.map (·.flowId))) (hk : (f p).flowId = p.flowId) : (p ∈ l ∧ p.flowId = i) ∧ (updateFlow i f l).map (·.flowId) = l.map (·.flowId) ∧ (∀ x ∈ updateFlow i f l, x = f p ∨ (x ∈ l ∧ x.flowId ≠ i)) ∧ (∀ g : FqFlow → Nat, cn g (updateFlow i f l) + g p = cn g l + g (f p)) ∧ findFlow i (updateFlow i f l) = some (f p) ∧ f p ∈ updateFlow i f l ∧ ∀ y ∈ l, y.flowId ≠ i → y ∈ updateFlow i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findFlow] at h; simp only [updateFlow]; split at h
    · rename_i z; cases h; have z' : p.flowId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findFlow]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.flowId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findFlow]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem pd (b x y : Nat) (h : 0 < x) (g : x ≤ y) : pacingDelayNs b y ≤ pacingDelayNs b x := by
  unfold pacingDelayNs; rw [if_neg (by simp only [beq_iff_eq]; omega), if_neg (by simp only [beq_iff_eq]; omega)]; exact Nat.div_le_div_left g h
theorem pm (b x y : Nat) (h : 0 < x) (g : 0 < y) : pacingDelayNs b y ≤ pacingDelayNs b (Nat.min x y) := pd _ _ _ (Nat.lt_min.2 ⟨h, g⟩) (Nat.min_le_right _ _)
theorem cA (s : FqState) (i : Nat) (f : FqFlow) (p : FqPkt) (r : List FqPkt) (h : ValidFq s) (e : findFlow i s.flows = some f) (q : f.queue = p :: r) (a : f.nextSendNs ≤ s.nowNs) (b : p.tstampNs ≤ s.nowNs) (c : p.bytes ≤ f.credit) : ∃ g, findFlow i (stepFq s (.dequeue i)).flows = some g ∧ g.nextSendNs ≥ s.nowNs + pacingDelayNs p.bytes s.maxRateBps := by
  have h4 := h.2.2.2.1
  simp only [stepFq, e, q]; rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  have m := (ku i id _ f e h4 rfl).1.1
  exact ⟨_, (ku i _ _ f e h4 (by rfl)).2.2.2.2.1, Nat.add_le_add_left (pm _ _ _ (h.2.2.2.2.2.1 f m).1 h.2.2.1) _⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint pd
--nohint pm
--nohint cA


set_option maxHeartbeats 0 in
theorem step_ok (s : FqState) (op : FqOp) (h : ValidFq s) : ValidFq (stepFq s op) := by
  have hv0 := h
  simp only [ValidFq] at h
  cases op <;> (try simp only [stepFq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFq]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · grind [NoDupNat, totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, totalQueuedOrphans, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueuedOrphans_app_add, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalCredits_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalCredits_app_add, totalQueued_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [NoDupNat, totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, totalQueuedOrphans, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueuedOrphans_app_add, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueued, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalCredits_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalCredits_app_add, totalQueued_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [NoDupNat, totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_flowId_ap_id, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, totalQueuedOrphans, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalQueued_append, totalQueuedOrphans_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueuedOrphans_app_add, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, findFlow_pk]
  · grind [totalQueued, totalCredits, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalCredits_findFlow_le, totalQueued_append, totalCredits_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalCredits_app_add, totalQueued_findFlow_fle, totalCredits_findFlow_fle, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [NoDupNat, totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, NoDupNat_flowId_ap_id, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, findFlow_pk]
  · grind [totalQueued, totalQueuedOrphans, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalQueued_append, totalQueuedOrphans_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueuedOrphans_app_add, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, findFlow_pk]
  · grind [totalQueued, totalCredits, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, totalQueued_findFlow_le, totalCredits_findFlow_le, totalQueued_append, totalCredits_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalCredits_app_add, totalQueued_findFlow_fle, totalCredits_findFlow_fle, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [NoDupNat, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, updateFlow_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, updateFlow_length, findFlow_gs, findFlow_gn, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
  · grind [totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalQueuedOrphans, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueuedOrphans_updateFlow, totalQueuedOrphans_findFlow_le, updateFlow_length, totalQueuedOrphans_append, findFlow_gs, findFlow_gn, totalQueuedOrphans_app_add, totalQueuedOrphans_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalCredits_updateFlow, totalCredits_findFlow_le, updateFlow_length, totalCredits_append, findFlow_gs, findFlow_gn, totalCredits_app_add, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [NoDupNat, pacingDelayNs, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, updateFlow_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]
  · grind [pacingDelayNs, totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [pacingDelayNs, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, updateFlow_length, findFlow_gs, findFlow_gn, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
  · grind [pacingDelayNs, totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [pacingDelayNs, totalQueuedOrphans, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueuedOrphans_updateFlow, totalQueuedOrphans_findFlow_le, updateFlow_length, totalQueuedOrphans_append, findFlow_gs, findFlow_gn, totalQueuedOrphans_app_add, totalQueuedOrphans_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [pacingDelayNs, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalCredits_updateFlow, totalCredits_findFlow_le, updateFlow_length, totalCredits_append, findFlow_gs, findFlow_gn, totalCredits_app_add, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [NoDupNat, pacingDelayNs, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, updateFlow_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]
  · grind [pacingDelayNs, totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [pacingDelayNs, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, updateFlow_length, findFlow_gs, findFlow_gn, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
  · grind [pacingDelayNs, totalQueued, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueued_findFlow_le, updateFlow_length, totalQueued_append, findFlow_gs, findFlow_gn, totalQueued_app_add, totalQueued_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [pacingDelayNs, totalQueuedOrphans, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueuedOrphans_updateFlow, totalQueuedOrphans_findFlow_le, updateFlow_length, totalQueuedOrphans_append, findFlow_gs, findFlow_gn, totalQueuedOrphans_app_add, totalQueuedOrphans_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · grind [pacingDelayNs, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalCredits_updateFlow, totalCredits_findFlow_le, updateFlow_length, totalCredits_append, findFlow_gs, findFlow_gn, totalCredits_app_add, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_flowId_ap_id]
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
theorem run_ok (ops : List FqOp) : ∀ s, ValidFq s → ValidFq (runFq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (horizonNs maxRateBps quantum qLimit : Nat) : ValidFq (initFq horizonNs maxRateBps quantum qLimit) := by
  first | (simp [ValidFq, initFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]; done) | grind [ValidFq, initFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk] | (simp [ValidFq, initFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]; omega)
theorem reach_ok (horizonNs maxRateBps quantum qLimit : Nat) (ops : List FqOp) : ValidFq (runFq (initFq horizonNs maxRateBps quantum qLimit) ops) := run_ok ops _ (init_ok horizonNs maxRateBps quantum qLimit)
grind_pattern reach_ok => runFq (initFq horizonNs maxRateBps quantum qLimit) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i h g; exact pd _ _ _ h g
  · rename_i h g; exact pm _ _ _ h g
  · (with_reducible apply run_ok; first | (simp [ValidFq, initFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]; done) | grind [ValidFq, initFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk] | (simp [ValidFq, initFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]; omega))
  · (simp_all [NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, initFq, stepFq, runFq, ValidFq, fqWitness, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]; done)
  · (simp_all [NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, initFq, stepFq, runFq, ValidFq, fqWitness, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]; done)
  · (simp_all [NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, initFq, stepFq, runFq, ValidFq, fqWitness, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]; done)
  · grind [ValidFq, stepFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]
  · grind [ValidFq, stepFq, NoDupNat, pacingDelayNs, totalQueued, totalQueuedOrphans, totalCredits, findFlow, updateFlow, findFlow_mem, findFlow_none, findFlow_isNone, updateFlow_mem, updateFlow_same, updateFlow_other, totalQueued_updateFlow, totalQueuedOrphans_updateFlow, totalCredits_updateFlow, totalQueued_findFlow_le, totalQueuedOrphans_findFlow_le, totalCredits_findFlow_le, updateFlow_length, totalQueued_append, totalQueuedOrphans_append, totalCredits_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findFlow_gs, findFlow_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, totalQueued_app_add, totalQueuedOrphans_app_add, totalCredits_app_add, NoDupNat_flowId_ap_id, NoDupNat_flowId_updateFlow_id, totalQueued_findFlow_fle, totalQueuedOrphans_findFlow_fle, totalCredits_findFlow_fle, updateFlow_yw, updateFlow_findFlow_fs, updateFlow_findFlow_fo, updateFlow_NoDupNat_yk, findFlow_pk]
  · rename_i h e q a b c; exact cA _ _ _ _ _ h e q a b c
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
