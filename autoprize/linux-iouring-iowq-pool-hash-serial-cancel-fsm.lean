/-
  AutoPrize (autoprize.org), problem linux-iouring-iowq-pool-hash-serial-cancel-fsm
  Accepted 2026-12-31, proof id 60091, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findWork_mem (k : Nat) (l : List WqWork) (e : WqWork) (h : findWork k l = some e) : e ∈ l ∧ e.workId = k := by
  induction l <;> first | grind [findWork] | grind (splits := 20) [findWork, Option.isSome]
theorem findWork_none (k : Nat) (l : List WqWork) (h : findWork k l = none) : ∀ e ∈ l, e.workId ≠ k := by
  induction l <;> first | grind [findWork] | grind (splits := 20) [findWork, Option.isSome]
theorem findWork_isNone (k : Nat) (l : List WqWork) (h : (findWork k l).isSome = false) : findWork k l = none := by
  induction l <;> first | grind [findWork, Option.isSome] | grind (splits := 20) [findWork, Option.isSome, Option.isSome]
theorem updateWork_mem (k : Nat) (fn : WqWork → WqWork) (l : List WqWork) (x : WqWork) (h : x ∈ updateWork k fn l) : x ∈ l ∨ ∃ e, findWork k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findWork, updateWork] | grind (splits := 20) [findWork, updateWork, Option.isSome]
theorem updateWork_same (k : Nat) (fn : WqWork → WqWork) (l : List WqWork) (hf : ∀ e, (fn e).workId = e.workId) : findWork k (updateWork k fn l) = (findWork k l).map fn := by
  induction l <;> first | grind [findWork, updateWork] | grind (splits := 20) [findWork, updateWork, Option.isSome]
theorem updateWork_other (k j : Nat) (fn : WqWork → WqWork) (l : List WqWork) (hf : ∀ e, (fn e).workId = e.workId) (h : j ≠ k) : findWork j (updateWork k fn l) = findWork j l := by
  induction l <;> first | grind [findWork, updateWork] | grind (splits := 20) [findWork, updateWork, Option.isSome]
theorem updateWork_length (k : Nat) (fn : WqWork → WqWork) (l : List WqWork) : (updateWork k fn l).length = l.length := by
  induction l <;> first | grind [updateWork] | grind (splits := 20) [updateWork, Option.isSome]
theorem cancelPendingList_len_le  (l : List WqWork) : (cancelPendingList  l).length ≤ l.length := by
  induction l <;> first | grind [cancelPendingList] | grind (splits := 20) [cancelPendingList, Option.isSome]
theorem cancelPendingList_len_eq  (l : List WqWork) : (cancelPendingList  l).length = l.length := by
  induction l <;> first | grind [cancelPendingList] | grind (splits := 20) [cancelPendingList, Option.isSome]
theorem findWork_gs (wid : Nat) (l : List WqWork) (x : WqWork) (h : findWork wid l = some x) : x ∈ l ∧ (x.workId == wid) := by
  induction l <;> first | grind [findWork] | grind (splits := 20) [findWork, Option.isSome]
theorem findWork_gn (wid : Nat) (l : List WqWork) (h : findWork wid l = none) : ∀ x ∈ l, ¬(x.workId == wid) := by
  induction l <;> first | grind [findWork] | grind (splits := 20) [findWork, Option.isSome]
theorem hasRunningHash_gx (h : Nat) (l : List WqWork) : hasRunningHash h l = true ↔ ∃ x ∈ l, (((x.phase == .running) && (x.hashKey == some h))) := by
  induction l <;> first | grind [hasRunningHash] | grind (splits := 20) [hasRunningHash, Option.isSome]
theorem countRunning_app_add (k : WqKind) (l m : List WqWork) : countRunning k (l ++ m) = countRunning k l + countRunning k m := by
  induction l <;> first | grind [countRunning] | grind (splits := 20) [countRunning, Option.isSome]
theorem countPhase_app_add (p : WorkPhase) (l m : List WqWork) : countPhase p (l ++ m) = countPhase p l + countPhase p m := by
  induction l <;> first | grind [countPhase] | grind (splits := 20) [countPhase, Option.isSome]
theorem hasRunningHash_app_or (h : Nat) (l m : List WqWork) : hasRunningHash h (l ++ m) = (hasRunningHash h l || hasRunningHash h m) := by
  induction l <;> first | grind [hasRunningHash] | grind (splits := 20) [hasRunningHash, Option.isSome]
theorem countPhase_updateWork (p : WorkPhase) (k : Nat) (fn : WqWork → WqWork) (l : List WqWork) (e : WqWork) (h : findWork k l = some e) : countPhase p (updateWork k fn l) + ((if e.phase == p then 1 else 0)) = countPhase p l + ((if (fn e).phase == p then 1 else 0)) := by
  induction l <;> first | grind [findWork, updateWork, countPhase] | grind (splits := 20) [findWork, updateWork, countPhase, Option.isSome]
theorem countPhase_findWork_ge (p : WorkPhase) (k : Nat) (l : List WqWork) (e : WqWork) (h : findWork k l = some e) : ((if e.phase == p then 1 else 0)) ≤ countPhase p l := by
  induction l <;> first | grind [findWork, countPhase] | grind (splits := 20) [findWork, countPhase, Option.isSome]
theorem noDupWorks_n_hh (l : List WqWork) : (noDupWorks l) ↔ (l.map (·.workId)).Nodup := by
  induction l with
  | nil => simp [noDupWorks]
  | cons a0 t ih => simp only [noDupWorks, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupWorks_ap_id (a : WqWork) (l : List WqWork) (h : noDupWorks l) (h2 : ∀ x ∈ l, x.workId ≠ a.workId) : noDupWorks (l ++ [a]) := by
  rw [noDupWorks_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateWork_workId_s_hh (wid : Nat) (f : WqWork → WqWork) (l : List WqWork) (hf_f : ∀ x, (f x).workId = x.workId) : ((updateWork wid f l).map (·.workId)).Sublist (l.map (·.workId)) := by
  induction l with
  | nil => simp [updateWork]
  | cons a0 t ih =>
    simp only [updateWork, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupWorks_updateWork_id (wid : Nat) (f : WqWork → WqWork) (l : List WqWork) (hf_f : ∀ x, (f x).workId = x.workId) (h : noDupWorks l) : noDupWorks (updateWork wid f l) := by
  rw [noDupWorks_n_hh] at h ⊢; exact h.sublist (updateWork_workId_s_hh wid f l hf_f)
theorem cancelPendingList_workId_s_hh  (l : List WqWork) : ((cancelPendingList l).map (·.workId)).Sublist (l.map (·.workId)) := by
  induction l with
  | nil => simp [cancelPendingList]
  | cons a0 t ih =>
    simp only [cancelPendingList, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupWorks_cancelPendingList_id  (l : List WqWork) (h : noDupWorks l) : noDupWorks (cancelPendingList l) := by
  rw [noDupWorks_n_hh] at h ⊢; exact h.sublist (cancelPendingList_workId_s_hh  l)
theorem countRunning_findWork_fle (k : WqKind) (k0 : Nat) (l0 : List WqWork) (e0 : WqWork) (h : findWork k0 l0 = some e0) : (if e0.kind == k && e0.phase == .running then 1 else 0) ≤ countRunning k l0 := by
  induction l0 with
  | nil => simp [findWork] at h
  | cons a0 t0 ih =>
    simp only [findWork] at h; split at h
    · cases h; simp only [countRunning]; omega
    · have := ih h; simp only [countRunning]; omega
theorem countPhase_findWork_fle (p : WorkPhase) (k0 : Nat) (l0 : List WqWork) (e0 : WqWork) (h : findWork k0 l0 = some e0) : (if e0.phase == p then 1 else 0) ≤ countPhase p l0 := by
  induction l0 with
  | nil => simp [findWork] at h
  | cons a0 t0 ih =>
    simp only [findWork] at h; split at h
    · cases h; simp only [countPhase]; omega
    · have := ih h; simp only [countPhase]; omega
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
theorem noDupWorks_WqWork_workId_uq_hh (l : List WqWork) (hn : noDupWorks l) (x y : WqWork) (hx : x ∈ l) (hy : y ∈ l) (e : x.workId = y.workId) : x = y := by
  rw [noDupWorks_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateWork_yw (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (x : WqWork) (h : x ∈ updateWork wid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.workId = wid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateWork] at h
  | cons a0 t ih => simp only [updateWork] at h; grind
theorem updateWork_yz_hh (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (h : ∀ y ∈ l, y.workId ≠ wid0) : updateWork wid0 f0 l = l := by
  induction l with
  | nil => simp [updateWork]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateWork, *]
theorem updateWork_workId_yk_hh (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (hf : ∀ y, (f0 y).workId = y.workId) (hn : (l.map (·.workId)).Nodup) (x : WqWork) (h : x ∈ updateWork wid0 f0 l) : (x ∈ l ∧ x.workId ≠ wid0) ∨ ∃ y ∈ l, y.workId = wid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateWork] at h
  | cons a0 t ih => have hz := updateWork_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateWork] at h; grind
theorem countRunning_updateWork_ym_hh (k0 : WqKind) (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (e : WqWork) (hn : (l.map (·.workId)).Nodup) (hm : e ∈ l) (hk : e.workId = wid0) : countRunning k0 (updateWork wid0 f0 l) + countRunning k0 [e] = countRunning k0 l + countRunning k0 [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateWork_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateWork, countRunning, w, hk]; try omega
    · have := i g; have c : ¬ (a0.workId = wid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateWork, countRunning, c] at *; omega
theorem countRunning_updateWork_noDupWorks_yp_hh (k0 : WqKind) (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (e : WqWork) (hn : noDupWorks l) (hm : e ∈ l) (hk : e.workId = wid0) : countRunning k0 (updateWork wid0 f0 l) + countRunning k0 [e] = countRunning k0 l + countRunning k0 [f0 e] := by
  rw [noDupWorks_n_hh] at hn; exact countRunning_updateWork_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countRunning_updateWork_noDupWorks_yp_hh => countRunning k0 (updateWork wid0 f0 l), e ∈ l
theorem countPhase_updateWork_ym_hh (p0 : WorkPhase) (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (e : WqWork) (hn : (l.map (·.workId)).Nodup) (hm : e ∈ l) (hk : e.workId = wid0) : countPhase p0 (updateWork wid0 f0 l) + countPhase p0 [e] = countPhase p0 l + countPhase p0 [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateWork_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateWork, countPhase, w, hk]; try omega
    · have := i g; have c : ¬ (a0.workId = wid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateWork, countPhase, c] at *; omega
theorem countPhase_updateWork_noDupWorks_yp_hh (p0 : WorkPhase) (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (e : WqWork) (hn : noDupWorks l) (hm : e ∈ l) (hk : e.workId = wid0) : countPhase p0 (updateWork wid0 f0 l) + countPhase p0 [e] = countPhase p0 l + countPhase p0 [f0 e] := by
  rw [noDupWorks_n_hh] at hn; exact countPhase_updateWork_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countPhase_updateWork_noDupWorks_yp_hh => countPhase p0 (updateWork wid0 f0 l), e ∈ l
theorem updateWork_findWork_fs (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (hf : ∀ y, (f0 y).workId = y.workId) : findWork wid0 (updateWork wid0 f0 l) = (findWork wid0 l).map f0 := by
  induction l with
  | nil => simp [updateWork, findWork]
  | cons a0 t ih => by_cases c : a0.workId = wid0 <;> simp [updateWork, findWork, c, hf, ih]
theorem updateWork_findWork_fo (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (j : Nat) (hf : ∀ y, (f0 y).workId = y.workId) (hj : j ≠ wid0) : findWork j (updateWork wid0 f0 l) = findWork j l := by
  induction l with
  | nil => simp [updateWork, findWork]
  | cons a0 t ih => by_cases c : a0.workId = wid0 <;> by_cases c2 : a0.workId = j <;> first | (simp [updateWork, findWork, c, c2, hf, ih]; done) | (simp [updateWork, findWork, c, c2, hf, ih] <;> simp_all; done) | grind [updateWork, findWork]
theorem updateWork_noDupWorks_yi_hh (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (y : WqWork) (hn : noDupWorks l) (h : y ∈ l) : (y ∈ updateWork wid0 f0 l ∧ y.workId ≠ wid0) ∨ (f0 y ∈ updateWork wid0 f0 l ∧ y.workId = wid0) := by
  rw [noDupWorks_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateWork_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.workId = wid0
      · exact Or.inr ⟨by simp [updateWork, c], c⟩
      · exact Or.inl ⟨by simp [updateWork, c], c⟩
    · by_cases c : a0.workId = wid0
      · have e : y.workId ≠ wid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateWork, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateWork, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateWork, c, q.1], q.2⟩
grind_pattern updateWork_noDupWorks_yi_hh => updateWork wid0 f0 l, y ∈ l
theorem updateWork_noDupWorks_ye_hh (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (e x : WqWork) (hf : ∀ y, (f0 y).workId = y.workId) (hn : noDupWorks l) (hm : e ∈ l) (hk : e.workId = wid0) (h : x ∈ updateWork wid0 f0 l) : (x ∈ l ∧ x.workId ≠ wid0) ∨ x = f0 e := by
  have q := hn; rw [noDupWorks_n_hh] at q
  rcases updateWork_workId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupWorks_WqWork_workId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateWork_noDupWorks_ye_hh => x ∈ updateWork wid0 f0 l, e ∈ l
theorem updateWork_noDupWorks_yk (wid0 : Nat) (f0 : WqWork → WqWork) (l : List WqWork) (hf : ∀ y, (f0 y).workId = y.workId) (hn : noDupWorks l) (x : WqWork) (h : x ∈ updateWork wid0 f0 l) : (x ∈ l ∧ x.workId ≠ wid0) ∨ ∃ y ∈ l, y.workId = wid0 ∧ x = f0 y := by
  rw [noDupWorks_n_hh] at hn; exact updateWork_workId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findWork_pk_hh (wid0 : Nat) (l : List WqWork) (e : WqWork) (h : findWork wid0 l = some e) : e ∈ l ∧ (e.workId == wid0) := by
  induction l generalizing e with
  | nil => simp [findWork] at h
  | cons a0 t ih => first | grind [findWork] | (simp only [findWork] at h; (repeat' split at h) <;> grind)
grind_pattern findWork_pk_hh => findWork wid0 l, some e
theorem findWork_pk (wid0 : Nat) (l : List WqWork) (e : WqWork) (h : findWork wid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findWork] at h
  | cons a0 t ih => first | grind [findWork] | (simp only [findWork] at h; (repeat' split at h) <;> grind)
theorem countRunning_ml_hh (k0 : WqKind) (l : List WqWork) (e : WqWork) (h : e ∈ l) : countRunning k0 [e] ≤ countRunning k0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countRunning]; omega
                    · have := ih g; simp only [countRunning] at *; omega
grind_pattern countRunning_ml_hh => countRunning k0 l, e ∈ l
theorem countPhase_ml_hh (p0 : WorkPhase) (l : List WqWork) (e : WqWork) (h : e ∈ l) : countPhase p0 [e] ≤ countPhase p0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPhase]; omega
                    · have := ih g; simp only [countPhase] at *; omega
grind_pattern countPhase_ml_hh => countPhase p0 l, e ∈ l
theorem cancelPendingList_mp_hh  (l : List WqWork) : cancelPendingList l = l.map (fun y => (if y.phase == .pending then { y with phase := .canceled } else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [cancelPendingList, List.map_cons, ih]
theorem cancelPendingList_mp_e_hh  (l : List WqWork) (x : WqWork) (h : x ∈ cancelPendingList l) : ∃ y ∈ l, x = (if y.phase == .pending then { y with phase := .canceled } else y) := by
  rw [cancelPendingList_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern cancelPendingList_mp_e_hh => x ∈ cancelPendingList l
theorem countRunning_cancelPendingList_lx_hh (k1 : WqKind)  (l : List WqWork) : countRunning k1 (cancelPendingList l) ≤ countRunning k1 l := by
  induction l with
  | nil => simp [cancelPendingList, countRunning]
  | cons a0 t ih => simp only [cancelPendingList, countRunning]; (repeat' split) <;> simp_all [countRunning] <;> omega
grind_pattern countRunning_cancelPendingList_lx_hh => countRunning k1 (cancelPendingList l)
--auto
theorem cp (l : List WqWork) : countPhase .running (cancelPendingList l) = countPhase .running l ∧ countPhase .done (cancelPendingList l) = countPhase .done l ∧ countPhase .canceled (cancelPendingList l) = countPhase .canceled l + countPhase .pending l ∧ countPhase .pending (cancelPendingList l) = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a t ih => obtain ⟨i1, i2, i3, i4⟩ := ih; simp only [cancelPendingList, countPhase, i1, i2, i3, i4]; cases e : a.phase <;> simp [e] <;> omega
theorem cm (l : List WqWork) (w : WqWork) (h : w ∈ l) (e : w.phase = .running) : w ∈ cancelPendingList l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [cancelPendingList]; rcases List.mem_cons.1 h with g | g
                   · subst g; simp [e]
                   · exact List.mem_cons_of_mem _ (ih g)
--nohint cp
--nohint cm

set_option maxHeartbeats 0 in
theorem step_ok (s : WqState) (op : WqOp) (h : ValidWq s) : ValidWq (stepWq s op) := by
  simp only [ValidWq] at h
  cases op <;> (try simp only [stepWq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWq]); (repeat' apply And.intro)))
  · grind [findWork, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, findWork_pk]
  · grind [findWork, noDupWorks, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, noDupWorks_ap_id, findWork_pk]
  · grind [findWork, countRunning, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, countRunning_app_add, countRunning_findWork_fle, findWork_pk]
  · grind [findWork, countRunning, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, countRunning_app_add, countRunning_findWork_fle, findWork_pk]
  · grind [findWork, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, findWork_pk]
  · grind [findWork, countPhase, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, countPhase_app_add, countPhase_findWork_ge, countPhase_findWork_fle, findWork_pk]
  · grind [findWork, countPhase, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, countPhase_app_add, countPhase_findWork_ge, countPhase_findWork_fle, findWork_pk]
  · grind [findWork, countPhase, findWork_mem, findWork_none, findWork_isNone, findWork_gs, findWork_gn, countPhase_app_add, countPhase_findWork_ge, countPhase_findWork_fle, findWork_pk]
  · grind [findWork, updateWork, noDupWorks, countRunning, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, noDupWorks_ap_id, noDupWorks_updateWork_id, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]
  · grind [findWork, updateWork, countRunning, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, countPhase, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, countPhase, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, countPhase, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, noDupWorks, countRunning, hasRunningHash, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, hasRunningHash_app_or, noDupWorks_ap_id, noDupWorks_updateWork_id, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]
  · grind [findWork, updateWork, countRunning, hasRunningHash, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, hasRunningHash_app_or, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, hasRunningHash, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, hasRunningHash_app_or, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, hasRunningHash, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, hasRunningHash_app_or, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, countPhase, hasRunningHash, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, countPhase, hasRunningHash, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, countPhase, hasRunningHash, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, noDupWorks, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, noDupWorks_ap_id, noDupWorks_updateWork_id, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]
  · grind [findWork, updateWork, countRunning, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countPhase, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countPhase, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countPhase, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, noDupWorks, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, noDupWorks_ap_id, noDupWorks_updateWork_id, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]
  · grind [findWork, updateWork, countRunning, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countRunning, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countRunning_app_add, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countPhase, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countPhase, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [findWork, updateWork, countPhase, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, findWork_gs, findWork_gn, countPhase_app_add, countPhase_updateWork, countPhase_findWork_ge, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, findWork_pk]
  · grind [noDupWorks, cancelPendingList, cancelPendingList_len_le, cancelPendingList_len_eq, noDupWorks_ap_id, noDupWorks_cancelPendingList_id]
  · grind [countRunning, cancelPendingList, cancelPendingList_len_le, cancelPendingList_len_eq, countRunning_app_add]
  · grind [countRunning, cancelPendingList, cancelPendingList_len_le, cancelPendingList_len_eq, countRunning_app_add]
  · grind [cancelPendingList, cancelPendingList_len_le, cancelPendingList_len_eq]
  · rw [(cp _).1]; exact h.2.2.2.2.1
  · rw [(cp _).2.1]; exact h.2.2.2.2.2.1
  · rw [(cp _).2.2.1, h.2.2.2.2.2.2]
theorem run_ok (ops : List WqOp) : ∀ s, ValidWq s → ValidWq (runWq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mb mu : Nat) : ValidWq (initWq mb mu) := by
  first | (simp [ValidWq, initWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]; done) | grind [ValidWq, initWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk] | (simp [ValidWq, initWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]; omega)
theorem reach_ok (mb mu : Nat) (ops : List WqOp) : ValidWq (runWq (initWq mb mu) ops) := run_ok ops _ (init_ok mb mu)
grind_pattern reach_ok => runWq (initWq mb mu) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWq, initWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]; done) | grind [ValidWq, initWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk] | (simp [ValidWq, initWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]; omega))
  · (simp_all [findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]; done)
  · (simp_all [findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]; done)
  · (simp_all [findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, initWq, stepWq, runWq, ValidWq, wqWitnessTrace, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]; done)
  · grind [ValidWq, stepWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]
  · grind [ValidWq, stepWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]
  · grind [ValidWq, stepWq, findWork, updateWork, noDupWorks, countRunning, countPhase, hasRunningHash, cancelPendingList, poolCap, findWork_mem, findWork_none, findWork_isNone, updateWork_mem, updateWork_same, updateWork_other, updateWork_length, cancelPendingList_len_le, cancelPendingList_len_eq, findWork_gs, findWork_gn, hasRunningHash_gx, countRunning_app_add, countPhase_app_add, hasRunningHash_app_or, countPhase_updateWork, countPhase_findWork_ge, noDupWorks_ap_id, noDupWorks_updateWork_id, noDupWorks_cancelPendingList_id, countRunning_findWork_fle, countPhase_findWork_fle, updateWork_yw, updateWork_findWork_fs, updateWork_findWork_fo, updateWork_noDupWorks_yk, findWork_pk]
  · exact (cp _).2.2.2
  · rfl
  · exact cm _ _ (by assumption) (by assumption)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
