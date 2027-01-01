/-
  AutoPrize (autoprize.org), problem linux-arch-x86-kvm-nvmx-vmcs12-lifecycle-fsm
  Accepted 2026-12-31, proof id 60148, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVmcs_mem (k : Nat) (l : List Vmcs12) (e : Vmcs12) (h : findVmcs k l = some e) : e ∈ l ∧ e.gpa = k := by
  induction l <;> first | grind [findVmcs] | grind (splits := 20) [findVmcs, Option.isSome]
theorem findVmcs_none (k : Nat) (l : List Vmcs12) (h : findVmcs k l = none) : ∀ e ∈ l, e.gpa ≠ k := by
  induction l <;> first | grind [findVmcs] | grind (splits := 20) [findVmcs, Option.isSome]
theorem findVmcs_isNone (k : Nat) (l : List Vmcs12) (h : (findVmcs k l).isSome = false) : findVmcs k l = none := by
  induction l <;> first | grind [findVmcs, Option.isSome] | grind (splits := 20) [findVmcs, Option.isSome, Option.isSome]
theorem updateVmcs_mem (k : Nat) (fn : Vmcs12 → Vmcs12) (l : List Vmcs12) (x : Vmcs12) (h : x ∈ updateVmcs k fn l) : x ∈ l ∨ ∃ e, findVmcs k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVmcs, updateVmcs] | grind (splits := 20) [findVmcs, updateVmcs, Option.isSome]
theorem updateVmcs_same (k : Nat) (fn : Vmcs12 → Vmcs12) (l : List Vmcs12) (hf : ∀ e, (fn e).gpa = e.gpa) : findVmcs k (updateVmcs k fn l) = (findVmcs k l).map fn := by
  induction l <;> first | grind [findVmcs, updateVmcs] | grind (splits := 20) [findVmcs, updateVmcs, Option.isSome]
theorem updateVmcs_other (k j : Nat) (fn : Vmcs12 → Vmcs12) (l : List Vmcs12) (hf : ∀ e, (fn e).gpa = e.gpa) (h : j ≠ k) : findVmcs j (updateVmcs k fn l) = findVmcs j l := by
  induction l <;> first | grind [findVmcs, updateVmcs] | grind (splits := 20) [findVmcs, updateVmcs, Option.isSome]
theorem countCurrent_updateVmcs (k : Nat) (fn : Vmcs12 → Vmcs12) (l : List Vmcs12) (e : Vmcs12) (h : findVmcs k l = some e) : countCurrent (updateVmcs k fn l) + ((if e.isCurrent then 1 else 0)) = countCurrent l + ((if (fn e).isCurrent then 1 else 0)) := by
  induction l <;> first | grind [findVmcs, updateVmcs, countCurrent] | grind (splits := 20) [findVmcs, updateVmcs, countCurrent, Option.isSome]
theorem countCurrent_findVmcs_le (k : Nat) (l : List Vmcs12) (e : Vmcs12) (h : findVmcs k l = some e) : ((if e.isCurrent then 1 else 0)) ≤ countCurrent l := by
  induction l <;> first | grind [findVmcs, countCurrent] | grind (splits := 20) [findVmcs, countCurrent, Option.isSome]
theorem updateVmcs_length (k : Nat) (fn : Vmcs12 → Vmcs12) (l : List Vmcs12) : (updateVmcs k fn l).length = l.length := by
  induction l <;> first | grind [updateVmcs] | grind (splits := 20) [updateVmcs, Option.isSome]
theorem countCurrent_append (l m : List Vmcs12) : countCurrent (l ++ m) = countCurrent l + countCurrent m := by
  induction l <;> first | grind [countCurrent] | grind (splits := 20) [countCurrent, Option.isSome]
theorem clearAllCurrent_len_le  (l : List Vmcs12) : (clearAllCurrent  l).length ≤ l.length := by
  induction l <;> first | grind [clearAllCurrent] | grind (splits := 20) [clearAllCurrent, Option.isSome]
theorem clearAllCurrent_len_eq  (l : List Vmcs12) : (clearAllCurrent  l).length = l.length := by
  induction l <;> first | grind [clearAllCurrent] | grind (splits := 20) [clearAllCurrent, Option.isSome]
theorem countCurrent_clearAllCurrent_le  (l : List Vmcs12) : countCurrent (clearAllCurrent  l) ≤ countCurrent l := by
  induction l <;> first | grind [clearAllCurrent, countCurrent] | grind (splits := 20) [clearAllCurrent, countCurrent, Option.isSome]
theorem findVmcs_gs (gpa : Nat) (l : List Vmcs12) (x : Vmcs12) (h : findVmcs gpa l = some x) : x ∈ l ∧ (x.gpa == gpa) := by
  induction l <;> first | grind [findVmcs] | grind (splits := 20) [findVmcs, Option.isSome]
theorem findVmcs_gn (gpa : Nat) (l : List Vmcs12) (h : findVmcs gpa l = none) : ∀ x ∈ l, ¬(x.gpa == gpa) := by
  induction l <;> first | grind [findVmcs] | grind (splits := 20) [findVmcs, Option.isSome]
theorem countCurrent_app_add  (l m : List Vmcs12) : countCurrent  (l ++ m) = countCurrent  l + countCurrent  m := by
  induction l <;> first | grind [countCurrent] | grind (splits := 20) [countCurrent, Option.isSome]
theorem noDupVmcs_n_hh (l : List Vmcs12) : (noDupVmcs l) ↔ (l.map (·.gpa)).Nodup := by
  induction l with
  | nil => simp [noDupVmcs]
  | cons a0 t ih => simp only [noDupVmcs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupVmcs_ap_id (a : Vmcs12) (l : List Vmcs12) (h : noDupVmcs l) (h2 : ∀ x ∈ l, x.gpa ≠ a.gpa) : noDupVmcs (l ++ [a]) := by
  rw [noDupVmcs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateVmcs_gpa_s_hh (gpa : Nat) (f : Vmcs12 → Vmcs12) (l : List Vmcs12) (hf_f : ∀ x, (f x).gpa = x.gpa) : ((updateVmcs gpa f l).map (·.gpa)).Sublist (l.map (·.gpa)) := by
  induction l with
  | nil => simp [updateVmcs]
  | cons a0 t ih =>
    simp only [updateVmcs, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupVmcs_updateVmcs_id (gpa : Nat) (f : Vmcs12 → Vmcs12) (l : List Vmcs12) (hf_f : ∀ x, (f x).gpa = x.gpa) (h : noDupVmcs l) : noDupVmcs (updateVmcs gpa f l) := by
  rw [noDupVmcs_n_hh] at h ⊢; exact h.sublist (updateVmcs_gpa_s_hh gpa f l hf_f)
theorem clearAllCurrent_gpa_s_hh  (l : List Vmcs12) : ((clearAllCurrent l).map (·.gpa)).Sublist (l.map (·.gpa)) := by
  induction l with
  | nil => simp [clearAllCurrent]
  | cons a0 t ih =>
    simp only [clearAllCurrent, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupVmcs_clearAllCurrent_id  (l : List Vmcs12) (h : noDupVmcs l) : noDupVmcs (clearAllCurrent l) := by
  rw [noDupVmcs_n_hh] at h ⊢; exact h.sublist (clearAllCurrent_gpa_s_hh  l)
theorem countCurrent_findVmcs_fle  (k0 : Nat) (l0 : List Vmcs12) (e0 : Vmcs12) (h : findVmcs k0 l0 = some e0) : (if e0.isCurrent then 1 else 0) ≤ countCurrent l0 := by
  induction l0 with
  | nil => simp [findVmcs] at h
  | cons a0 t0 ih =>
    simp only [findVmcs] at h; split at h
    · cases h; simp only [countCurrent]; omega
    · have := ih h; simp only [countCurrent]; omega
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
theorem noDupVmcs_Vmcs12_gpa_uq_hh (l : List Vmcs12) (hn : noDupVmcs l) (x y : Vmcs12) (hx : x ∈ l) (hy : y ∈ l) (e : x.gpa = y.gpa) : x = y := by
  rw [noDupVmcs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateVmcs_yw (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (x : Vmcs12) (h : x ∈ updateVmcs gpa0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.gpa = gpa0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateVmcs] at h
  | cons a0 t ih => simp only [updateVmcs] at h; grind
theorem updateVmcs_yz_hh (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (h : ∀ y ∈ l, y.gpa ≠ gpa0) : updateVmcs gpa0 f0 l = l := by
  induction l with
  | nil => simp [updateVmcs]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateVmcs, *]
theorem updateVmcs_gpa_yk_hh (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (hf : ∀ y, (f0 y).gpa = y.gpa) (hn : (l.map (·.gpa)).Nodup) (x : Vmcs12) (h : x ∈ updateVmcs gpa0 f0 l) : (x ∈ l ∧ x.gpa ≠ gpa0) ∨ ∃ y ∈ l, y.gpa = gpa0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateVmcs] at h
  | cons a0 t ih => have hz := updateVmcs_yz_hh gpa0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateVmcs] at h; grind
theorem countCurrent_updateVmcs_ym_hh  (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (e : Vmcs12) (hn : (l.map (·.gpa)).Nodup) (hm : e ∈ l) (hk : e.gpa = gpa0) : countCurrent  (updateVmcs gpa0 f0 l) + countCurrent  [e] = countCurrent  l + countCurrent  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateVmcs_yz_hh gpa0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateVmcs, countCurrent, w, hk]; try omega
    · have := i g; have c : ¬ (a0.gpa = gpa0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateVmcs, countCurrent, c] at *; omega
theorem countCurrent_updateVmcs_noDupVmcs_yp_hh  (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (e : Vmcs12) (hn : noDupVmcs l) (hm : e ∈ l) (hk : e.gpa = gpa0) : countCurrent  (updateVmcs gpa0 f0 l) + countCurrent  [e] = countCurrent  l + countCurrent  [f0 e] := by
  rw [noDupVmcs_n_hh] at hn; exact countCurrent_updateVmcs_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countCurrent_updateVmcs_noDupVmcs_yp_hh => countCurrent  (updateVmcs gpa0 f0 l), e ∈ l
theorem updateVmcs_findVmcs_fs (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (hf : ∀ y, (f0 y).gpa = y.gpa) : findVmcs gpa0 (updateVmcs gpa0 f0 l) = (findVmcs gpa0 l).map f0 := by
  induction l with
  | nil => simp [updateVmcs, findVmcs]
  | cons a0 t ih => by_cases c : a0.gpa = gpa0 <;> simp [updateVmcs, findVmcs, c, hf, ih]
theorem updateVmcs_findVmcs_fo (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (j : Nat) (hf : ∀ y, (f0 y).gpa = y.gpa) (hj : j ≠ gpa0) : findVmcs j (updateVmcs gpa0 f0 l) = findVmcs j l := by
  induction l with
  | nil => simp [updateVmcs, findVmcs]
  | cons a0 t ih => by_cases c : a0.gpa = gpa0 <;> by_cases c2 : a0.gpa = j <;> first | (simp [updateVmcs, findVmcs, c, c2, hf, ih]; done) | (simp [updateVmcs, findVmcs, c, c2, hf, ih] <;> simp_all; done) | grind [updateVmcs, findVmcs]
theorem updateVmcs_noDupVmcs_yi_hh (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (y : Vmcs12) (hn : noDupVmcs l) (h : y ∈ l) : (y ∈ updateVmcs gpa0 f0 l ∧ y.gpa ≠ gpa0) ∨ (f0 y ∈ updateVmcs gpa0 f0 l ∧ y.gpa = gpa0) := by
  rw [noDupVmcs_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateVmcs_yz_hh gpa0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.gpa = gpa0
      · exact Or.inr ⟨by simp [updateVmcs, c], c⟩
      · exact Or.inl ⟨by simp [updateVmcs, c], c⟩
    · by_cases c : a0.gpa = gpa0
      · have e : y.gpa ≠ gpa0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateVmcs, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateVmcs, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateVmcs, c, q.1], q.2⟩
grind_pattern updateVmcs_noDupVmcs_yi_hh => updateVmcs gpa0 f0 l, y ∈ l
theorem updateVmcs_noDupVmcs_ye_hh (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (e x : Vmcs12) (hf : ∀ y, (f0 y).gpa = y.gpa) (hn : noDupVmcs l) (hm : e ∈ l) (hk : e.gpa = gpa0) (h : x ∈ updateVmcs gpa0 f0 l) : (x ∈ l ∧ x.gpa ≠ gpa0) ∨ x = f0 e := by
  have q := hn; rw [noDupVmcs_n_hh] at q
  rcases updateVmcs_gpa_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupVmcs_Vmcs12_gpa_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateVmcs_noDupVmcs_ye_hh => x ∈ updateVmcs gpa0 f0 l, e ∈ l
theorem updateVmcs_noDupVmcs_yk (gpa0 : Nat) (f0 : Vmcs12 → Vmcs12) (l : List Vmcs12) (hf : ∀ y, (f0 y).gpa = y.gpa) (hn : noDupVmcs l) (x : Vmcs12) (h : x ∈ updateVmcs gpa0 f0 l) : (x ∈ l ∧ x.gpa ≠ gpa0) ∨ ∃ y ∈ l, y.gpa = gpa0 ∧ x = f0 y := by
  rw [noDupVmcs_n_hh] at hn; exact updateVmcs_gpa_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findVmcs_pk_hh (gpa0 : Nat) (l : List Vmcs12) (e : Vmcs12) (h : findVmcs gpa0 l = some e) : e ∈ l ∧ (e.gpa == gpa0) := by
  induction l generalizing e with
  | nil => simp [findVmcs] at h
  | cons a0 t ih => first | grind [findVmcs] | (simp only [findVmcs] at h; (repeat' split at h) <;> grind)
grind_pattern findVmcs_pk_hh => findVmcs gpa0 l, some e
theorem findVmcs_pk (gpa0 : Nat) (l : List Vmcs12) (e : Vmcs12) (h : findVmcs gpa0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findVmcs] at h
  | cons a0 t ih => first | grind [findVmcs] | (simp only [findVmcs] at h; (repeat' split at h) <;> grind)
theorem countCurrent_ml_hh  (l : List Vmcs12) (e : Vmcs12) (h : e ∈ l) : countCurrent  [e] ≤ countCurrent  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countCurrent]; omega
                    · have := ih g; simp only [countCurrent] at *; omega
grind_pattern countCurrent_ml_hh => countCurrent  l, e ∈ l
theorem clearAllCurrent_mp_hh  (l : List Vmcs12) : clearAllCurrent l = l.map (fun y => { y with isCurrent := false }) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [clearAllCurrent, List.map_cons, ih]
theorem clearAllCurrent_mp_e_hh  (l : List Vmcs12) (x : Vmcs12) (h : x ∈ clearAllCurrent l) : ∃ y ∈ l, x = { y with isCurrent := false } := by
  rw [clearAllCurrent_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern clearAllCurrent_mp_e_hh => x ∈ clearAllCurrent l
theorem countCurrent_clearAllCurrent_lx_hh   (l : List Vmcs12) : countCurrent  (clearAllCurrent l) ≤ countCurrent  l := by
  induction l with
  | nil => simp [clearAllCurrent, countCurrent]
  | cons a0 t ih => simp only [clearAllCurrent, countCurrent]; (repeat' split) <;> simp_all [countCurrent] <;> omega
grind_pattern countCurrent_clearAllCurrent_lx_hh => countCurrent  (clearAllCurrent l)
--auto
theorem cz (l : List Vmcs12) : countCurrent (clearAllCurrent l) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [clearAllCurrent, countCurrent, ih]
theorem cg (l : List Vmcs12) : ∀ x ∈ clearAllCurrent l, x.isCurrent = false := by
  induction l with
  | nil => simp [clearAllCurrent]
  | cons a t ih => simp only [clearAllCurrent, List.forall_mem_cons]; exact ⟨trivial, ih⟩
theorem fg (k : Nat) (l : List Vmcs12) (v : Vmcs12) (h : findVmcs k l = some v) : v ∈ l := by
  induction l with
  | nil => simp [findVmcs] at h
  | cons a t ih => simp only [findVmcs] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem cu (k : Nat) (l : List Vmcs12) (v : Vmcs12) (h : findVmcs k l = some v) (hc : v.isCurrent = false) : countCurrent (updateVmcs k (fun v => { gpa := v.gpa, launchState := v.launchState, isCurrent := true }) l) = countCurrent l + 1 := by
  induction l with
  | nil => simp [findVmcs] at h
  | cons a t ih => simp only [findVmcs] at h; simp only [updateVmcs]; split at h
                   · rename_i c; cases h; rw [if_pos c]; simp [countCurrent, hc]; omega
                   · rename_i c; rw [if_neg c]; simp only [countCurrent, ih h]; omega
--nohint cz
--nohint cg
--nohint fg
--nohint cu

set_option maxHeartbeats 0 in
theorem step_ok (s : NvmxState) (op : NvmxOp) (h : ValidNvmx s) : ValidNvmx (stepNvmx s op) := by
  simp only [ValidNvmx] at h
  cases op <;> (try simp only [stepNvmx]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNvmx]); (repeat' apply And.intro)))
  · grind [noDupVmcs, noDupVmcs_ap_id]
  · grind []
  · grind []
  · omega
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind []
  · grind []
  · omega
  · grind [clearAllCurrent, noDupVmcs, clearAllCurrent_len_le, clearAllCurrent_len_eq, noDupVmcs_ap_id, noDupVmcs_clearAllCurrent_id]
  · grind [clearAllCurrent, clearAllCurrent_len_le, clearAllCurrent_len_eq]
  · grind [clearAllCurrent, clearAllCurrent_len_le, clearAllCurrent_len_eq]
  · grind [clearAllCurrent, countCurrent, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, countCurrent_app_add]
  · grind [findVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [clearAllCurrent, clearAllCurrent_len_le, clearAllCurrent_len_eq]
  · grind []
  · omega
  · grind [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · grind [findVmcs, updateVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · have q := cu _ _ _ ‹findVmcs _ _ = some _› (cg _ _ (fg _ _ _ ‹findVmcs _ _ = some _›)); rw [q, cz]; exact Nat.le_refl _
  · grind [findVmcs, updateVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, clearAllCurrent, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, noDupVmcs_clearAllCurrent_id, findVmcs_pk]
  · grind [findVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · simp only [countCurrent, cz]; exact Nat.le_refl _
  · intro g; constructor
    · intro e; cases e; exact ⟨{ gpa := _, launchState := .clear, isCurrent := true }, by simp only [findVmcs]; rw [if_pos (by simp)], rfl⟩
    · rintro ⟨v, v1, v2⟩; simp only [findVmcs] at v1; split at v1
      · rename_i c; simp at c; rw [c]
      · rw [cg _ _ (fg _ _ _ v1)] at v2; cases v2
  · grind [findVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, clearAllCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, clearAllCurrent_len_le, clearAllCurrent_len_eq, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, updateVmcs, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, findVmcs_gs, findVmcs_gn, countCurrent_app_add, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, countCurrent_findVmcs_le, countCurrent_append, findVmcs_gs, findVmcs_gn, countCurrent_app_add, countCurrent_findVmcs_fle, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, updateVmcs, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, findVmcs_gs, findVmcs_gn, countCurrent_app_add, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, countCurrent_findVmcs_le, countCurrent_append, findVmcs_gs, findVmcs_gn, countCurrent_app_add, countCurrent_findVmcs_fle, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, updateVmcs, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, findVmcs_gs, findVmcs_gn, countCurrent_app_add, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, updateVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, updateVmcs_length, findVmcs_gs, findVmcs_gn, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, noDupVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, noDupVmcs_ap_id, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · grind [findVmcs, findVmcs_mem, findVmcs_none, findVmcs_isNone, findVmcs_gs, findVmcs_gn, findVmcs_pk]
  · omega
theorem run_ok (ops : List NvmxOp) : ∀ s, ValidNvmx s → ValidNvmx (runNvmx s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidNvmx (initNvmx ) := by
  first | (simp [ValidNvmx, initNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done) | grind [ValidNvmx, initNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk] | (simp [ValidNvmx, initNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; omega)
theorem reach_ok  (ops : List NvmxOp) : ValidNvmx (runNvmx (initNvmx ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runNvmx (initNvmx ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNvmx, initNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done) | grind [ValidNvmx, initNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk] | (simp [ValidNvmx, initNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; omega))
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · rename_i s g v e m; simp only [stepNvmx]; rw [if_pos (by simp [e, m])]; dsimp only; split
    · rename_i w hw; rw [cu _ _ _ hw (cg _ _ (fg _ _ _ hw)), cz]
    · simp only [countCurrent, cz]; rfl
  · grind [ValidNvmx, stepNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · (simp_all [findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, initNvmx, stepNvmx, runNvmx, ValidNvmx, nvmxWitnessTrace, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]; done)
  · grind [ValidNvmx, stepNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · grind [ValidNvmx, stepNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · grind [ValidNvmx, stepNvmx, findVmcs, updateVmcs, clearAllCurrent, noDupVmcs, countCurrent, findVmcs_mem, findVmcs_none, findVmcs_isNone, updateVmcs_mem, updateVmcs_same, updateVmcs_other, countCurrent_updateVmcs, countCurrent_findVmcs_le, updateVmcs_length, countCurrent_append, clearAllCurrent_len_le, clearAllCurrent_len_eq, countCurrent_clearAllCurrent_le, findVmcs_gs, findVmcs_gn, countCurrent_app_add, noDupVmcs_ap_id, noDupVmcs_updateVmcs_id, noDupVmcs_clearAllCurrent_id, countCurrent_findVmcs_fle, updateVmcs_yw, updateVmcs_findVmcs_fs, updateVmcs_findVmcs_fo, updateVmcs_noDupVmcs_yk, findVmcs_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
