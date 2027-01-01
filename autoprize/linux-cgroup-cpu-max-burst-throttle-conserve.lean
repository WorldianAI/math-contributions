/-
  AutoPrize (autoprize.org), problem linux-cgroup-cpu-max-burst-throttle-conserve
  Accepted 2026-12-31, proof id 60074, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSlice_mem (k : Nat) (l : List CpuSlice) (e : CpuSlice) (h : findSlice k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [findSlice] | grind (splits := 20) [findSlice, Option.isSome]
theorem findSlice_none (k : Nat) (l : List CpuSlice) (h : findSlice k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [findSlice] | grind (splits := 20) [findSlice, Option.isSome]
theorem findSlice_isNone (k : Nat) (l : List CpuSlice) (h : (findSlice k l).isSome = false) : findSlice k l = none := by
  induction l <;> first | grind [findSlice, Option.isSome] | grind (splits := 20) [findSlice, Option.isSome, Option.isSome]
theorem sumLocal_findSlice_le (k : Nat) (l : List CpuSlice) (e : CpuSlice) (h : findSlice k l = some e) : (e.localRuntime) ≤ sumLocal l := by
  induction l <;> first | grind [findSlice, sumLocal] | grind (splits := 20) [findSlice, sumLocal, Option.isSome]
theorem sumLocal_append (l m : List CpuSlice) : sumLocal (l ++ m) = sumLocal l + sumLocal m := by
  induction l <;> first | grind [sumLocal] | grind (splits := 20) [sumLocal, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateSlice_len_le (cid : Nat) (fn : CpuSlice → CpuSlice) (l : List CpuSlice) : (updateSlice cid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateSlice] | grind (splits := 20) [updateSlice, Option.isSome]
theorem updateSlice_len_eq (cid : Nat) (fn : CpuSlice → CpuSlice) (l : List CpuSlice) : (updateSlice cid fn l).length = l.length := by
  induction l <;> first | grind [updateSlice] | grind (splits := 20) [updateSlice, Option.isSome]
theorem unthrottleAll_len_le  (l : List CpuSlice) : (unthrottleAll  l).length ≤ l.length := by
  induction l <;> first | grind [unthrottleAll] | grind (splits := 20) [unthrottleAll, Option.isSome]
theorem unthrottleAll_len_eq  (l : List CpuSlice) : (unthrottleAll  l).length = l.length := by
  induction l <;> first | grind [unthrottleAll] | grind (splits := 20) [unthrottleAll, Option.isSome]
theorem sumLocal_unthrottleAll_eq  (l : List CpuSlice) : sumLocal (unthrottleAll  l) = sumLocal l := by
  induction l <;> first | grind [unthrottleAll, sumLocal] | grind (splits := 20) [unthrottleAll, sumLocal, Option.isSome]
theorem sumLocal_unthrottleAll_le  (l : List CpuSlice) : sumLocal (unthrottleAll  l) ≤ sumLocal l := by
  induction l <;> first | grind [unthrottleAll, sumLocal] | grind (splits := 20) [unthrottleAll, sumLocal, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findSlice_gs (cid : Nat) (l : List CpuSlice) (x : CpuSlice) (h : findSlice cid l = some x) : x ∈ l ∧ (x.cpuId == cid) := by
  induction l <;> first | grind [findSlice] | grind (splits := 20) [findSlice, Option.isSome]
theorem findSlice_gn (cid : Nat) (l : List CpuSlice) (h : findSlice cid l = none) : ∀ x ∈ l, ¬(x.cpuId == cid) := by
  induction l <;> first | grind [findSlice] | grind (splits := 20) [findSlice, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumLocal_app_add  (l m : List CpuSlice) : sumLocal  (l ++ m) = sumLocal  l + sumLocal  m := by
  induction l <;> first | grind [sumLocal] | grind (splits := 20) [sumLocal, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_cpuId_ap_id (a : CpuSlice) (l : List CpuSlice) (h : NoDupNat (l.map (·.cpuId))) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSlice_cpuId_s_hh (cid : Nat) (fn : CpuSlice → CpuSlice) (l : List CpuSlice) (hf_fn : ∀ x, (fn x).cpuId = x.cpuId) : ((updateSlice cid fn l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [updateSlice]
  | cons a0 t ih =>
    simp only [updateSlice, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpuId_updateSlice_id (cid : Nat) (fn : CpuSlice → CpuSlice) (l : List CpuSlice) (hf_fn : ∀ x, (fn x).cpuId = x.cpuId) (h : NoDupNat (l.map (·.cpuId))) : NoDupNat ((updateSlice cid fn l).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateSlice_cpuId_s_hh cid fn l hf_fn)
theorem unthrottleAll_cpuId_s_hh  (l : List CpuSlice) : ((unthrottleAll l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [unthrottleAll]
  | cons a0 t ih =>
    simp only [unthrottleAll, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpuId_unthrottleAll_id  (l : List CpuSlice) (h : NoDupNat (l.map (·.cpuId))) : NoDupNat ((unthrottleAll l).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (unthrottleAll_cpuId_s_hh  l)
theorem sumLocal_findSlice_fle  (k0 : Nat) (l0 : List CpuSlice) (e0 : CpuSlice) (h : findSlice k0 l0 = some e0) : e0.localRuntime ≤ sumLocal l0 := by
  induction l0 with
  | nil => simp [findSlice] at h
  | cons a0 t0 ih =>
    simp only [findSlice] at h; split at h
    · cases h; simp only [sumLocal]; omega
    · have := ih h; simp only [sumLocal]; omega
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
theorem NoDupNat_CpuSlice_cpuId_uq_hh (l : List CpuSlice) (hn : NoDupNat (l.map (·.cpuId))) (x y : CpuSlice) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpuId = y.cpuId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CpuSlice_cpuId_ax_hh (l : List CpuSlice) (a : CpuSlice) (hn : NoDupNat (l.map (·.cpuId))) (h : ∀ y ∈ l, y.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateSlice_yw (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (x : CpuSlice) (h : x ∈ updateSlice cid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSlice] at h
  | cons a0 t ih => simp only [updateSlice] at h; grind
theorem updateSlice_yz_hh (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (h : ∀ y ∈ l, y.cpuId ≠ cid0) : updateSlice cid0 fn0 l = l := by
  induction l with
  | nil => simp [updateSlice]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateSlice, *]
theorem updateSlice_cpuId_yk_hh (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (hf : ∀ y, (fn0 y).cpuId = y.cpuId) (hn : (l.map (·.cpuId)).Nodup) (x : CpuSlice) (h : x ∈ updateSlice cid0 fn0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSlice] at h
  | cons a0 t ih => have hz := updateSlice_yz_hh cid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateSlice] at h; grind
theorem sumLocal_updateSlice_ym_hh  (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (e : CpuSlice) (hn : (l.map (·.cpuId)).Nodup) (hm : e ∈ l) (hk : e.cpuId = cid0) : sumLocal  (updateSlice cid0 fn0 l) + sumLocal  [e] = sumLocal  l + sumLocal  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateSlice_yz_hh cid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateSlice, sumLocal, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cpuId = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateSlice, sumLocal, c] at *; omega
theorem sumLocal_updateSlice_NoDupNat_yp_hh  (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (e : CpuSlice) (hn : NoDupNat (l.map (·.cpuId))) (hm : e ∈ l) (hk : e.cpuId = cid0) : sumLocal  (updateSlice cid0 fn0 l) + sumLocal  [e] = sumLocal  l + sumLocal  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumLocal_updateSlice_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumLocal_updateSlice_NoDupNat_yp_hh => sumLocal  (updateSlice cid0 fn0 l), e ∈ l
theorem updateSlice_findSlice_fs (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (hf : ∀ y, (fn0 y).cpuId = y.cpuId) : findSlice cid0 (updateSlice cid0 fn0 l) = (findSlice cid0 l).map fn0 := by
  induction l with
  | nil => simp [updateSlice, findSlice]
  | cons a0 t ih => by_cases c : a0.cpuId = cid0 <;> simp [updateSlice, findSlice, c, hf, ih]
theorem updateSlice_findSlice_fo (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (j : Nat) (hf : ∀ y, (fn0 y).cpuId = y.cpuId) (hj : j ≠ cid0) : findSlice j (updateSlice cid0 fn0 l) = findSlice j l := by
  induction l with
  | nil => simp [updateSlice, findSlice]
  | cons a0 t ih => by_cases c : a0.cpuId = cid0 <;> by_cases c2 : a0.cpuId = j <;> first | (simp [updateSlice, findSlice, c, c2, hf, ih]; done) | (simp [updateSlice, findSlice, c, c2, hf, ih] <;> simp_all; done) | grind [updateSlice, findSlice]
theorem updateSlice_NoDupNat_yi_hh (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (y : CpuSlice) (hn : NoDupNat (l.map (·.cpuId))) (h : y ∈ l) : (y ∈ updateSlice cid0 fn0 l ∧ y.cpuId ≠ cid0) ∨ (fn0 y ∈ updateSlice cid0 fn0 l ∧ y.cpuId = cid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateSlice_yz_hh cid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cpuId = cid0
      · exact Or.inr ⟨by simp [updateSlice, c], c⟩
      · exact Or.inl ⟨by simp [updateSlice, c], c⟩
    · by_cases c : a0.cpuId = cid0
      · have e : y.cpuId ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateSlice, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateSlice, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateSlice, c, q.1], q.2⟩
grind_pattern updateSlice_NoDupNat_yi_hh => updateSlice cid0 fn0 l, y ∈ l
theorem updateSlice_NoDupNat_ye_hh (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (e x : CpuSlice) (hf : ∀ y, (fn0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (hm : e ∈ l) (hk : e.cpuId = cid0) (h : x ∈ updateSlice cid0 fn0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateSlice_cpuId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CpuSlice_cpuId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateSlice_NoDupNat_ye_hh => x ∈ updateSlice cid0 fn0 l, e ∈ l
theorem updateSlice_NoDupNat_yk (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (hf : ∀ y, (fn0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (x : CpuSlice) (h : x ∈ updateSlice cid0 fn0 l) : (x ∈ l ∧ x.cpuId ≠ cid0) ∨ ∃ y ∈ l, y.cpuId = cid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateSlice_cpuId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSlice_pk_hh (cid0 : Nat) (l : List CpuSlice) (e : CpuSlice) (h : findSlice cid0 l = some e) : e ∈ l ∧ (e.cpuId == cid0) := by
  induction l generalizing e with
  | nil => simp [findSlice] at h
  | cons a0 t ih => first | grind [findSlice] | (simp only [findSlice] at h; (repeat' split at h) <;> grind)
grind_pattern findSlice_pk_hh => findSlice cid0 l, some e
theorem findSlice_pk (cid0 : Nat) (l : List CpuSlice) (e : CpuSlice) (h : findSlice cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSlice] at h
  | cons a0 t ih => first | grind [findSlice] | (simp only [findSlice] at h; (repeat' split at h) <;> grind)
theorem sumLocal_ml_hh  (l : List CpuSlice) (e : CpuSlice) (h : e ∈ l) : sumLocal  [e] ≤ sumLocal  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLocal]; omega
                    · have := ih g; simp only [sumLocal] at *; omega
grind_pattern sumLocal_ml_hh => sumLocal  l, e ∈ l
theorem updateSlice_mp_hh (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) : updateSlice cid0 fn0 l = l.map (fun y => (if y.cpuId == cid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateSlice, List.map_cons, ih]
theorem updateSlice_mp_e_hh (cid0 : Nat) (fn0 : CpuSlice → CpuSlice) (l : List CpuSlice) (x : CpuSlice) (h : x ∈ updateSlice cid0 fn0 l) : ∃ y ∈ l, x = (if y.cpuId == cid0 then fn0 y else y) := by
  rw [updateSlice_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateSlice_mp_e_hh => x ∈ updateSlice cid0 fn0 l
theorem unthrottleAll_mp_hh  (l : List CpuSlice) : unthrottleAll l = l.map (fun y => { y with throttled := false }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [unthrottleAll, List.map_cons, ih]
theorem unthrottleAll_mp_e_hh  (l : List CpuSlice) (x : CpuSlice) (h : x ∈ unthrottleAll l) : ∃ y ∈ l, x = { y with throttled := false } := by
  rw [unthrottleAll_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern unthrottleAll_mp_e_hh => x ∈ unthrottleAll l
theorem sumLocal_unthrottleAll_lx_hh   (l : List CpuSlice) : sumLocal  (unthrottleAll l) ≤ sumLocal  l := by
  induction l with
  | nil => simp [unthrottleAll, sumLocal]
  | cons a0 t ih => simp only [unthrottleAll, sumLocal]; (repeat' split) <;> simp_all [sumLocal] <;> omega
grind_pattern sumLocal_unthrottleAll_lx_hh => sumLocal  (unthrottleAll l)
--auto


set_option maxHeartbeats 0 in
theorem step_ok (s : CfsBwState) (op : CfsBwOp) (h : ValidCfsBw s) : ValidCfsBw (stepCfsBw s op) := by
  simp only [ValidCfsBw] at h
  cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCfsBw]); (repeat' apply And.intro)))
  · grind [NoDupNat, findSlice, findSlice_mem, findSlice_none, findSlice_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, findSlice_pk]
  · omega
  · omega
  · omega
  · grind [findSlice, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, findSlice_gs, findSlice_gn, sumLocal_app_add, sumLocal_findSlice_fle, findSlice_pk]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id]
  · grind []
  · grind []
  · grind []
  · grind [sumLocal, totalPooled, sumLocal_append, sumLocal_app_add]
  · grind [NoDupNat, findSlice, updateSlice, findSlice_mem, findSlice_none, findSlice_isNone, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · omega
  · omega
  · omega
  · grind [findSlice, updateSlice, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, updateSlice_len_le, updateSlice_len_eq, findSlice_gs, findSlice_gn, sumLocal_app_add, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, findSlice_pk]
  · grind [NoDupNat, findSlice, updateSlice, findSlice_mem, findSlice_none, findSlice_isNone, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · omega
  · omega
  · omega
  · grind [findSlice, updateSlice, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, updateSlice_len_le, updateSlice_len_eq, findSlice_gs, findSlice_gn, sumLocal_app_add, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, findSlice_pk]
  · grind [NoDupNat, findSlice, updateSlice, findSlice_mem, findSlice_none, findSlice_isNone, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · omega
  · omega
  · omega
  · grind [findSlice, updateSlice, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, updateSlice_len_le, updateSlice_len_eq, findSlice_gs, findSlice_gn, sumLocal_app_add, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, findSlice_pk]
  · grind [NoDupNat, findSlice, updateSlice, findSlice_mem, findSlice_none, findSlice_isNone, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · omega
  · omega
  · omega
  · grind [findSlice, updateSlice, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, updateSlice_len_le, updateSlice_len_eq, findSlice_gs, findSlice_gn, sumLocal_app_add, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, findSlice_pk]
  · grind [NoDupNat, unthrottleAll, NoDupNat_append, unthrottleAll_len_le, unthrottleAll_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_unthrottleAll_id]
  · omega
  · omega
  · omega
  · grind [unthrottleAll, sumLocal, totalPooled, sumLocal_append, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, sumLocal_app_add]
theorem run_ok (ops : List CfsBwOp) : ∀ s, ValidCfsBw s → ValidCfsBw (runCfsBw s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCfsBw (initCfsBw ) := by
  first | (simp [ValidCfsBw, initCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]; done) | grind [ValidCfsBw, initCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk] | (simp [ValidCfsBw, initCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]; omega)
theorem reach_ok  (ops : List CfsBwOp) : ValidCfsBw (runCfsBw (initCfsBw ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCfsBw (initCfsBw ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCfsBw, initCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]; done) | grind [ValidCfsBw, initCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk] | (simp [ValidCfsBw, initCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]; omega))
  · grind [ValidCfsBw, stepCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · grind [ValidCfsBw, stepCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · grind [ValidCfsBw, stepCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · (simp_all [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, initCfsBw, stepCfsBw, runCfsBw, totalPooled, ValidCfsBw, cfsBwWitnessTrace, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]; done)
  · (simp_all [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, initCfsBw, stepCfsBw, runCfsBw, totalPooled, ValidCfsBw, cfsBwWitnessTrace, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]; done)
  · grind [ValidCfsBw, stepCfsBw, NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCfsBw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findSlice, updateSlice, unthrottleAll, sumLocal, totalPooled, findSlice_mem, findSlice_none, findSlice_isNone, sumLocal_findSlice_le, sumLocal_append, NoDupNat_append, updateSlice_len_le, updateSlice_len_eq, unthrottleAll_len_le, unthrottleAll_len_eq, sumLocal_unthrottleAll_eq, sumLocal_unthrottleAll_le, NoDupNat_app, NoDupNat_cat, findSlice_gs, findSlice_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLocal_app_add, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_updateSlice_id, NoDupNat_cpuId_unthrottleAll_id, sumLocal_findSlice_fle, updateSlice_yw, updateSlice_findSlice_fs, updateSlice_findSlice_fo, updateSlice_NoDupNat_yk, findSlice_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
