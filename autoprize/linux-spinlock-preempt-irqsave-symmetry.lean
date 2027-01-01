/-
  AutoPrize (autoprize.org), problem linux-spinlock-preempt-irqsave-symmetry
  Accepted 2026-12-31, proof id 61240, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCpuCtx_mem (k : Nat) (l : List CpuLockCtx) (e : CpuLockCtx) (h : getCpuCtx k l = some e) : e ∈ l ∧ e.cpuId = k := by
  induction l <;> first | grind [getCpuCtx] | grind (splits := 20) [getCpuCtx, Option.isSome]
theorem getCpuCtx_none (k : Nat) (l : List CpuLockCtx) (h : getCpuCtx k l = none) : ∀ e ∈ l, e.cpuId ≠ k := by
  induction l <;> first | grind [getCpuCtx] | grind (splits := 20) [getCpuCtx, Option.isSome]
theorem getCpuCtx_isNone (k : Nat) (l : List CpuLockCtx) (h : (getCpuCtx k l).isSome = false) : getCpuCtx k l = none := by
  induction l <;> first | grind [getCpuCtx, Option.isSome] | grind (splits := 20) [getCpuCtx, Option.isSome, Option.isSome]
theorem getLock_mem (k : Nat) (l : List SpinLockEntry) (e : SpinLockEntry) (h : getLock k l = some e) : e ∈ l ∧ e.lockId = k := by
  induction l <;> first | grind [getLock] | grind (splits := 20) [getLock, Option.isSome]
theorem getLock_none (k : Nat) (l : List SpinLockEntry) (h : getLock k l = none) : ∀ e ∈ l, e.lockId ≠ k := by
  induction l <;> first | grind [getLock] | grind (splits := 20) [getLock, Option.isSome]
theorem getLock_isNone (k : Nat) (l : List SpinLockEntry) (h : (getLock k l).isSome = false) : getLock k l = none := by
  induction l <;> first | grind [getLock, Option.isSome] | grind (splits := 20) [getLock, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setCpuCtx_len_le (id : Nat) (f : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) : (setCpuCtx id f l).length ≤ l.length := by
  induction l <;> first | grind [setCpuCtx] | grind (splits := 20) [setCpuCtx, Option.isSome]
theorem setCpuCtx_len_eq (id : Nat) (f : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) : (setCpuCtx id f l).length = l.length := by
  induction l <;> first | grind [setCpuCtx] | grind (splits := 20) [setCpuCtx, Option.isSome]
theorem setLock_len_le (id : Nat) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) : (setLock id f l).length ≤ l.length := by
  induction l <;> first | grind [setLock] | grind (splits := 20) [setLock, Option.isSome]
theorem setLock_len_eq (id : Nat) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) : (setLock id f l).length = l.length := by
  induction l <;> first | grind [setLock] | grind (splits := 20) [setLock, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCpuCtx_gs (id : Nat) (l : List CpuLockCtx) (x : CpuLockCtx) (h : getCpuCtx id l = some x) : x ∈ l ∧ (x.cpuId == id) := by
  induction l <;> first | grind [getCpuCtx] | grind (splits := 20) [getCpuCtx, Option.isSome]
theorem getCpuCtx_gn (id : Nat) (l : List CpuLockCtx) (h : getCpuCtx id l = none) : ∀ x ∈ l, ¬(x.cpuId == id) := by
  induction l <;> first | grind [getCpuCtx] | grind (splits := 20) [getCpuCtx, Option.isSome]
theorem getLock_gs (id : Nat) (l : List SpinLockEntry) (x : SpinLockEntry) (h : getLock id l = some x) : x ∈ l ∧ (x.lockId == id) := by
  induction l <;> first | grind [getLock] | grind (splits := 20) [getLock, Option.isSome]
theorem getLock_gn (id : Nat) (l : List SpinLockEntry) (h : getLock id l = none) : ∀ x ∈ l, ¬(x.lockId == id) := by
  induction l <;> first | grind [getLock] | grind (splits := 20) [getLock, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_lockId_ap_id (a : HeldFrame) (l : List HeldFrame) (h : NoDupNat (l.map (·.lockId))) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupNat ((l ++ [a]).map (·.lockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setLock_lockId_s_hh (id : Nat) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (hf_f : ∀ x, (f x).lockId = x.lockId) : ((setLock id f l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [setLock]
  | cons a0 t ih =>
    simp only [setLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_lockId_setLock_id (id : Nat) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (hf_f : ∀ x, (f x).lockId = x.lockId) (h : NoDupNat (l.map (·.lockId))) : NoDupNat ((setLock id f l).map (·.lockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setLock_lockId_s_hh id f l hf_f)
theorem NoDupNat_cpuId_ap_id (a : CpuLockCtx) (l : List CpuLockCtx) (h : NoDupNat (l.map (·.cpuId))) (h2 : ∀ x ∈ l, x.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setCpuCtx_cpuId_s_hh (id : Nat) (f : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (hf_f : ∀ x, (f x).cpuId = x.cpuId) : ((setCpuCtx id f l).map (·.cpuId)).Sublist (l.map (·.cpuId)) := by
  induction l with
  | nil => simp [setCpuCtx]
  | cons a0 t ih =>
    simp only [setCpuCtx, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpuId_setCpuCtx_id (id : Nat) (f : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (hf_f : ∀ x, (f x).cpuId = x.cpuId) (h : NoDupNat (l.map (·.cpuId))) : NoDupNat ((setCpuCtx id f l).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setCpuCtx_cpuId_s_hh id f l hf_f)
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
theorem NoDupNat_HeldFrame_lockId_uq_hh (l : List HeldFrame) (hn : NoDupNat (l.map (·.lockId))) (x y : HeldFrame) (hx : x ∈ l) (hy : y ∈ l) (e : x.lockId = y.lockId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_HeldFrame_lockId_ax_hh (l : List HeldFrame) (a : HeldFrame) (hn : NoDupNat (l.map (·.lockId))) (h : ∀ y ∈ l, y.lockId ≠ a.lockId) : NoDupNat ((l ++ [a]).map (·.lockId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_SpinLockEntry_lockId_uq_hh (l : List SpinLockEntry) (hn : NoDupNat (l.map (·.lockId))) (x y : SpinLockEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.lockId = y.lockId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SpinLockEntry_lockId_ax_hh (l : List SpinLockEntry) (a : SpinLockEntry) (hn : NoDupNat (l.map (·.lockId))) (h : ∀ y ∈ l, y.lockId ≠ a.lockId) : NoDupNat ((l ++ [a]).map (·.lockId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_CpuLockCtx_cpuId_uq_hh (l : List CpuLockCtx) (hn : NoDupNat (l.map (·.cpuId))) (x y : CpuLockCtx) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpuId = y.cpuId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CpuLockCtx_cpuId_ax_hh (l : List CpuLockCtx) (a : CpuLockCtx) (hn : NoDupNat (l.map (·.cpuId))) (h : ∀ y ∈ l, y.cpuId ≠ a.cpuId) : NoDupNat ((l ++ [a]).map (·.cpuId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setCpuCtx_yw (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (x : CpuLockCtx) (h : x ∈ setCpuCtx id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpuId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setCpuCtx] at h
  | cons a0 t ih => simp only [setCpuCtx] at h; grind
theorem setCpuCtx_yz_hh (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (h : ∀ y ∈ l, y.cpuId ≠ id0) : setCpuCtx id0 f0 l = l := by
  induction l with
  | nil => simp [setCpuCtx]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setCpuCtx, *]
theorem setCpuCtx_cpuId_yk_hh (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : (l.map (·.cpuId)).Nodup) (x : CpuLockCtx) (h : x ∈ setCpuCtx id0 f0 l) : (x ∈ l ∧ x.cpuId ≠ id0) ∨ ∃ y ∈ l, y.cpuId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setCpuCtx] at h
  | cons a0 t ih => have hz := setCpuCtx_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setCpuCtx] at h; grind
theorem setCpuCtx_getCpuCtx_fs (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (hf : ∀ y, (f0 y).cpuId = y.cpuId) : getCpuCtx id0 (setCpuCtx id0 f0 l) = (getCpuCtx id0 l).map f0 := by
  induction l with
  | nil => simp [setCpuCtx, getCpuCtx]
  | cons a0 t ih => by_cases c : a0.cpuId = id0 <;> simp [setCpuCtx, getCpuCtx, c, hf, ih]
theorem setCpuCtx_getCpuCtx_fo (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (j : Nat) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hj : j ≠ id0) : getCpuCtx j (setCpuCtx id0 f0 l) = getCpuCtx j l := by
  induction l with
  | nil => simp [setCpuCtx, getCpuCtx]
  | cons a0 t ih => by_cases c : a0.cpuId = id0 <;> by_cases c2 : a0.cpuId = j <;> first | (simp [setCpuCtx, getCpuCtx, c, c2, hf, ih]; done) | (simp [setCpuCtx, getCpuCtx, c, c2, hf, ih] <;> simp_all; done) | grind [setCpuCtx, getCpuCtx]
theorem setCpuCtx_NoDupNat_yi_hh (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (y : CpuLockCtx) (hn : NoDupNat (l.map (·.cpuId))) (h : y ∈ l) : (y ∈ setCpuCtx id0 f0 l ∧ y.cpuId ≠ id0) ∨ (f0 y ∈ setCpuCtx id0 f0 l ∧ y.cpuId = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setCpuCtx_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.cpuId = id0
      · exact Or.inr ⟨by simp [setCpuCtx, c], c⟩
      · exact Or.inl ⟨by simp [setCpuCtx, c], c⟩
    · by_cases c : a0.cpuId = id0
      · have e : y.cpuId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setCpuCtx, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setCpuCtx, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setCpuCtx, c, q.1], q.2⟩
grind_pattern setCpuCtx_NoDupNat_yi_hh => setCpuCtx id0 f0 l, y ∈ l
theorem setCpuCtx_NoDupNat_ye_hh (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (e x : CpuLockCtx) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (hm : e ∈ l) (hk : e.cpuId = id0) (h : x ∈ setCpuCtx id0 f0 l) : (x ∈ l ∧ x.cpuId ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setCpuCtx_cpuId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CpuLockCtx_cpuId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setCpuCtx_NoDupNat_ye_hh => x ∈ setCpuCtx id0 f0 l, e ∈ l
theorem setCpuCtx_NoDupNat_yk (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (hf : ∀ y, (f0 y).cpuId = y.cpuId) (hn : NoDupNat (l.map (·.cpuId))) (x : CpuLockCtx) (h : x ∈ setCpuCtx id0 f0 l) : (x ∈ l ∧ x.cpuId ≠ id0) ∨ ∃ y ∈ l, y.cpuId = id0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setCpuCtx_cpuId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem setLock_yw (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (x : SpinLockEntry) (h : x ∈ setLock id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.lockId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setLock] at h
  | cons a0 t ih => simp only [setLock] at h; grind
theorem setLock_yz_hh (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (h : ∀ y ∈ l, y.lockId ≠ id0) : setLock id0 f0 l = l := by
  induction l with
  | nil => simp [setLock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setLock, *]
theorem setLock_lockId_yk_hh (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (hf : ∀ y, (f0 y).lockId = y.lockId) (hn : (l.map (·.lockId)).Nodup) (x : SpinLockEntry) (h : x ∈ setLock id0 f0 l) : (x ∈ l ∧ x.lockId ≠ id0) ∨ ∃ y ∈ l, y.lockId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setLock] at h
  | cons a0 t ih => have hz := setLock_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setLock] at h; grind
theorem setLock_getLock_fs (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (hf : ∀ y, (f0 y).lockId = y.lockId) : getLock id0 (setLock id0 f0 l) = (getLock id0 l).map f0 := by
  induction l with
  | nil => simp [setLock, getLock]
  | cons a0 t ih => by_cases c : a0.lockId = id0 <;> simp [setLock, getLock, c, hf, ih]
theorem setLock_getLock_fo (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (j : Nat) (hf : ∀ y, (f0 y).lockId = y.lockId) (hj : j ≠ id0) : getLock j (setLock id0 f0 l) = getLock j l := by
  induction l with
  | nil => simp [setLock, getLock]
  | cons a0 t ih => by_cases c : a0.lockId = id0 <;> by_cases c2 : a0.lockId = j <;> first | (simp [setLock, getLock, c, c2, hf, ih]; done) | (simp [setLock, getLock, c, c2, hf, ih] <;> simp_all; done) | grind [setLock, getLock]
theorem setLock_NoDupNat_yi_hh (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (y : SpinLockEntry) (hn : NoDupNat (l.map (·.lockId))) (h : y ∈ l) : (y ∈ setLock id0 f0 l ∧ y.lockId ≠ id0) ∨ (f0 y ∈ setLock id0 f0 l ∧ y.lockId = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setLock_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.lockId = id0
      · exact Or.inr ⟨by simp [setLock, c], c⟩
      · exact Or.inl ⟨by simp [setLock, c], c⟩
    · by_cases c : a0.lockId = id0
      · have e : y.lockId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setLock, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setLock, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setLock, c, q.1], q.2⟩
grind_pattern setLock_NoDupNat_yi_hh => setLock id0 f0 l, y ∈ l
theorem setLock_NoDupNat_ye_hh (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (e x : SpinLockEntry) (hf : ∀ y, (f0 y).lockId = y.lockId) (hn : NoDupNat (l.map (·.lockId))) (hm : e ∈ l) (hk : e.lockId = id0) (h : x ∈ setLock id0 f0 l) : (x ∈ l ∧ x.lockId ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setLock_lockId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_SpinLockEntry_lockId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setLock_NoDupNat_ye_hh => x ∈ setLock id0 f0 l, e ∈ l
theorem setLock_NoDupNat_yk (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (hf : ∀ y, (f0 y).lockId = y.lockId) (hn : NoDupNat (l.map (·.lockId))) (x : SpinLockEntry) (h : x ∈ setLock id0 f0 l) : (x ∈ l ∧ x.lockId ≠ id0) ∨ ∃ y ∈ l, y.lockId = id0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setLock_lockId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getCpuCtx_pk_hh (id0 : Nat) (l : List CpuLockCtx) (e : CpuLockCtx) (h : getCpuCtx id0 l = some e) : e ∈ l ∧ (e.cpuId == id0) := by
  induction l generalizing e with
  | nil => simp [getCpuCtx] at h
  | cons a0 t ih => first | grind [getCpuCtx] | (simp only [getCpuCtx] at h; (repeat' split at h) <;> grind)
grind_pattern getCpuCtx_pk_hh => getCpuCtx id0 l, some e
theorem getCpuCtx_pk (id0 : Nat) (l : List CpuLockCtx) (e : CpuLockCtx) (h : getCpuCtx id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCpuCtx] at h
  | cons a0 t ih => first | grind [getCpuCtx] | (simp only [getCpuCtx] at h; (repeat' split at h) <;> grind)
theorem getLock_pk_hh (id0 : Nat) (l : List SpinLockEntry) (e : SpinLockEntry) (h : getLock id0 l = some e) : e ∈ l ∧ (e.lockId == id0) := by
  induction l generalizing e with
  | nil => simp [getLock] at h
  | cons a0 t ih => first | grind [getLock] | (simp only [getLock] at h; (repeat' split at h) <;> grind)
grind_pattern getLock_pk_hh => getLock id0 l, some e
theorem getLock_pk (id0 : Nat) (l : List SpinLockEntry) (e : SpinLockEntry) (h : getLock id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getLock] at h
  | cons a0 t ih => first | grind [getLock] | (simp only [getLock] at h; (repeat' split at h) <;> grind)
theorem setCpuCtx_mp_hh (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) : setCpuCtx id0 f0 l = l.map (fun y => (if y.cpuId == id0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setCpuCtx, List.map_cons, ih]
theorem setCpuCtx_mp_e_hh (id0 : Nat) (f0 : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (x : CpuLockCtx) (h : x ∈ setCpuCtx id0 f0 l) : ∃ y ∈ l, x = (if y.cpuId == id0 then f0 y else y) := by
  rw [setCpuCtx_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setCpuCtx_mp_e_hh => x ∈ setCpuCtx id0 f0 l
theorem setLock_mp_hh (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) : setLock id0 f0 l = l.map (fun y => (if y.lockId == id0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setLock, List.map_cons, ih]
theorem setLock_mp_e_hh (id0 : Nat) (f0 : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (x : SpinLockEntry) (h : x ∈ setLock id0 f0 l) : ∃ y ∈ l, x = (if y.lockId == id0 then f0 y else y) := by
  rw [setLock_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setLock_mp_e_hh => x ∈ setLock id0 f0 l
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
def cn (g : CpuLockCtx → Nat) : List CpuLockCtx → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : CpuLockCtx → Nat) (l : List CpuLockCtx) (x : CpuLockCtx) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (h : i ∉ l.map (·.cpuId)) : setCpuCtx i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setCpuCtx]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (p : CpuLockCtx) (h : getCpuCtx i l = some p) (n : NoDupNat (l.map (·.cpuId))) (hk : (f p).cpuId = p.cpuId) : (p ∈ l ∧ p.cpuId = i) ∧ (setCpuCtx i f l).map (·.cpuId) = l.map (·.cpuId) ∧ (∀ x ∈ setCpuCtx i f l, x = f p ∨ (x ∈ l ∧ x.cpuId ≠ i)) ∧ (∀ g : CpuLockCtx → Nat, cn g (setCpuCtx i f l) + g p = cn g l + g (f p)) ∧ getCpuCtx i (setCpuCtx i f l) = some (f p) ∧ f p ∈ setCpuCtx i f l ∧ ∀ y ∈ l, y.cpuId ≠ i → y ∈ setCpuCtx i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCpuCtx] at h; simp only [setCpuCtx]; split at h
    · rename_i z; cases h; have z' : p.cpuId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getCpuCtx]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.cpuId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getCpuCtx]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List CpuLockCtx) (h : getCpuCtx i l = none) : ∀ r ∈ l, r.cpuId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getCpuCtx] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List CpuLockCtx) (h : getCpuCtx i l = none) : i ∉ l.map (·.cpuId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
def t_cn (g : SpinLockEntry → Nat) : List SpinLockEntry → Nat | [] => 0 | b :: r => g b + t_cn g r
theorem t_ca (g : SpinLockEntry → Nat) (l : List SpinLockEntry) (x : SpinLockEntry) : t_cn g (l ++ [x]) = t_cn g l + g x := by
  induction l with
  | nil => simp [t_cn]
  | cons a t ih => simp only [List.cons_append, t_cn, ih]; omega
theorem t_uo (i : Nat) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (h : i ∉ l.map (·.lockId)) : setLock i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setLock]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem t_ku (i : Nat) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (p : SpinLockEntry) (h : getLock i l = some p) (n : NoDupNat (l.map (·.lockId))) (hk : (f p).lockId = p.lockId) : (p ∈ l ∧ p.lockId = i) ∧ (setLock i f l).map (·.lockId) = l.map (·.lockId) ∧ (∀ x ∈ setLock i f l, x = f p ∨ (x ∈ l ∧ x.lockId ≠ i)) ∧ (∀ g : SpinLockEntry → Nat, t_cn g (setLock i f l) + g p = t_cn g l + g (f p)) ∧ getLock i (setLock i f l) = some (f p) ∧ f p ∈ setLock i f l ∧ ∀ y ∈ l, y.lockId ≠ i → y ∈ setLock i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getLock] at h; simp only [setLock]; split at h
    · rename_i z; cases h; have z' : p.lockId = i := by simpa using z
      rw [if_pos z, t_uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [t_cn]; omega, by simp only [getLock]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.lockId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [t_cn]; omega, by simp only [getLock]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem t_gn (i : Nat) (l : List SpinLockEntry) (h : getLock i l = none) : ∀ r ∈ l, r.lockId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getLock] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem t_gk (i : Nat) (l : List SpinLockEntry) (h : getLock i l = none) : i ∉ l.map (·.lockId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact t_gn i l h x m q
theorem t_mf (l : List SpinLockEntry) (h : NoDupNat (l.map (·.lockId))) (d : SpinLockEntry) (m : d ∈ l) : getLock d.lockId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getLock]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem bm (a b : LockMode) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
theorem iv (a b : List CpuLockCtx) (h : b.map (·.cpuId) = a.map (·.cpuId)) (o : Option Nat) (q : ∃ c ∈ a, o = some c.cpuId) : ∃ c ∈ b, o = some c.cpuId := by
  obtain ⟨c, m, q⟩ := q; have : c.cpuId ∈ a.map (·.cpuId) := List.mem_map.2 ⟨c, m, rfl⟩; rw [← h] at this; obtain ⟨d, d1, d2⟩ := List.mem_map.1 this
  exact ⟨d, d1, by rw [q]; exact congrArg some d2.symm⟩
theorem lk (s : SpinState) (c l : Nat) (m : LockMode) (h : ValidSpin s) : ValidSpin (doLock s c l m) := by
  have ⟨h1, h2, h3, h4⟩ := h; unfold doLock; split
  · rename_i p q e1 e2; split
    · exact h
    · rename_i z; have z : q.locked = false := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, -, -, a6, a7⟩ := ku c (fun x => { x with preemptCount := x.preemptCount + 1, irqsEnabled := if m == .irqsave then false else p.irqsEnabled, heldStack := ⟨l, m, p.irqsEnabled⟩ :: x.heldStack }) _ p e1 h1 rfl
      obtain ⟨⟨d1, d0⟩, d2, d3, -, -, d6, d7⟩ := t_ku l (fun x => { x with locked := true, nextTicket := x.nextTicket + 1, ownerCpu := some c }) _ q e2 h2 rfl
      have K : ∀ x ∈ s.cpus, ∀ f ∈ x.heldStack, f.lockId ≠ l := fun x x1 f f1 k => by
        obtain ⟨u, u1, u2, u3, -⟩ := (h4 x x1).2.2.2 f f1; have w := t_mf _ h2 u u1; rw [u2, k, e2] at w; cases w; rw [z] at u3; cases u3
      have N : ∀ x ∈ s.cpus, ∀ f ∈ x.heldStack, ∃ u ∈ setLock l (fun x => { x with locked := true, nextTicket := x.nextTicket + 1, ownerCpu := some c }) s.locks, u.lockId = f.lockId ∧ u.locked = true ∧ u.ownerCpu = some x.cpuId := fun x x1 f f1 => by
        obtain ⟨u, u1, u2, u3⟩ := (h4 x x1).2.2.2 f f1; exact ⟨u, d7 u u1 (by rw [u2]; exact K x x1 f f1), u2, u3⟩
      refine ⟨by (try dsimp only); rw [a2]; exact h1, by (try dsimp only); rw [d2]; exact h2, fun x x1 => ?_, fun x x1 => ?_⟩
      · rcases d3 x x1 with r | r
        · rw [r]; exact ⟨fun k => (by cases k), fun _ => ⟨congrArg (· + 1) ((h3 q d1).1 z).1, _, a6, congrArg some a0.symm⟩⟩
        · exact ⟨(h3 x r.1).1, fun k => ⟨((h3 x r.1).2 k).1, iv _ _ a2 _ ((h3 x r.1).2 k).2⟩⟩
      · rcases a3 x x1 with r | r
        · obtain ⟨b1, b2, b3, b4⟩ := h4 p a1; rw [r]; refine ⟨?_, ⟨fun k => ?_, fun k => ?_, b2⟩, ⟨fun k => ?_, b3⟩, fun f f1 => ?_⟩
          · simp only [List.length_cons]; omega
          · simp only [bm]; rw [show m = .irqsave from k]; rfl
          · simp only [bm]; rw [show m = .plain from k]; rfl
          · obtain ⟨f, f1, f2⟩ := List.mem_map.1 k; exact K p a1 f f1 f2
          · rcases List.mem_cons.1 f1 with f1 | f1
            · rw [f1]; exact ⟨_, d6, d0, rfl, congrArg some a0.symm⟩
            · exact N p a1 f f1
        · obtain ⟨b1, b2, b3, b4⟩ := h4 x r.1; exact ⟨b1, b2, b3, N x r.1⟩
  · exact h
theorem ul (s : SpinState) (c l : Nat) (m : LockMode) (h : ValidSpin s) : ValidSpin (doUnlock s c l m) := by
  have ⟨h1, h2, h3, h4⟩ := h; unfold doUnlock; split
  · rename_i p q e1 e2; split
    · rename_i fr rest hs; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or] at z; have z1 : q.locked = true := by simpa using z.1.1.1
        have z2 : q.ownerCpu = some c := by simpa using z.1.1.2
        have z3 : fr.lockId = l := by simpa using z.1.2
        have z4 : fr.mode = m := by simpa [bne, bm] using z.2
        obtain ⟨⟨a1, a0⟩, a2, a3, -, -, a6, a7⟩ := ku c (fun x => { x with preemptCount := x.preemptCount - 1, irqsEnabled := if m == .irqsave then fr.savedIrq else p.irqsEnabled, heldStack := rest }) _ p e1 h1 rfl
        obtain ⟨⟨d1, d0⟩, d2, d3, -, -, d6, d7⟩ := t_ku l (fun x => { x with locked := false, ownerTicket := x.ownerTicket + 1, ownerCpu := none }) _ q e2 h2 rfl
        refine ⟨by (try dsimp only); rw [a2]; exact h1, by (try dsimp only); rw [d2]; exact h2, fun x x1 => ?_, fun x x1 => ?_⟩
        · rcases d3 x x1 with r | r
          · rw [r]; exact ⟨fun _ => ⟨((h3 q d1).2 z1).1, rfl⟩, fun k => (by cases k)⟩
          · exact ⟨(h3 x r.1).1, fun k => ⟨((h3 x r.1).2 k).1, iv _ _ a2 _ ((h3 x r.1).2 k).2⟩⟩
        · rcases a3 x x1 with r | r
          · obtain ⟨b1, b2, b3, b4⟩ := h4 p a1; rw [hs] at b1 b2 b3 b4; rw [r]; refine ⟨?_, ?_, b3.2, fun f f1 => ?_⟩
            · simp only [List.length_cons] at b1; (try dsimp only); omega
            · obtain ⟨g1, g2, g3⟩ := b2; rw [z4] at g1 g2; cases m
              · have g2 := g2 rfl; rw [g2] at g3; exact g3
              · exact g3
            · obtain ⟨u, u1, u2, u3⟩ := b4 f (List.mem_cons_of_mem _ f1)
              exact ⟨u, d7 u u1 (fun k => b3.1 (List.mem_map.2 ⟨f, f1, by rw [← u2, k]; exact z3.symm⟩)), u2, u3⟩
          · obtain ⟨b1, b2, b3, b4⟩ := h4 x r.1; refine ⟨b1, b2, b3, fun f f1 => ?_⟩
            obtain ⟨u, u1, u2, u3, u4⟩ := b4 f f1
            exact ⟨u, d7 u u1 (fun k => by have w := t_mf _ h2 u u1; rw [k, e2] at w; cases w; rw [z2] at u4; cases u4; exact r.2 rfl), u2, u3, u4⟩
    · exact h
  · exact h
theorem pu (s : SpinState) (h : ValidSpin s) (c : Nat) (p : CpuLockCtx) (e : getCpuCtx c s.cpus = some p) (f : CpuLockCtx → CpuLockCtx) (k1 : (f p).cpuId = p.cpuId) (k2 : (f p).heldStack = p.heldStack) (k3 : (f p).irqsEnabled = p.irqsEnabled) (k4 : p.preemptCount = p.explicitPreempt + p.heldStack.length → (f p).preemptCount = (f p).explicitPreempt + p.heldStack.length) : ValidSpin { s with cpus := setCpuCtx c f s.cpus } := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, -, -, a6, a7⟩ := ku c f _ p e h1 k1
  refine ⟨by (try dsimp only); rw [a2]; exact h1, h2, fun x x1 => ⟨(h3 x x1).1, fun k => ⟨((h3 x x1).2 k).1, iv _ _ a2 _ ((h3 x x1).2 k).2⟩⟩, fun x x1 => ?_⟩
  rcases a3 x x1 with r | r
  · obtain ⟨b1, b2, b3, b4⟩ := h4 p a1; rw [r, k1, k2, k3]; exact ⟨k4 b1, b2, b3, b4⟩
  · exact h4 x r.1
theorem f1 (i : Nat) (f : CpuLockCtx → CpuLockCtx) (l : List CpuLockCtx) (p : CpuLockCtx) (h : getCpuCtx i l = some p) (k : ∀ x, (f x).cpuId = x.cpuId) : getCpuCtx i (setCpuCtx i f l) = some (f p) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCpuCtx] at h; simp only [setCpuCtx]; split at h
    · rename_i z; cases h; rw [if_pos z, getCpuCtx, k, if_pos z]
    · rename_i z; rw [if_neg z, getCpuCtx, if_neg z]; exact ih h
theorem f2 (i : Nat) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (p : SpinLockEntry) (h : getLock i l = some p) (k : ∀ x, (f x).lockId = x.lockId) : getLock i (setLock i f l) = some (f p) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getLock] at h; simp only [setLock]; split at h
    · rename_i z; cases h; rw [if_pos z, getLock, k, if_pos z]
    · rename_i z; rw [if_neg z, getLock, if_neg z]; exact ih h
theorem f3 (i j : Nat) (n : j ≠ i) (f : SpinLockEntry → SpinLockEntry) (l : List SpinLockEntry) (k : ∀ x, (f x).lockId = x.lockId) : getLock j (setLock i f l) = getLock j l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [setLock, getLock]; rw [ih]; by_cases z : a.lockId = i
    · have y : ¬ a.lockId = j := fun q => n (q.symm.trans z)
      simp [z, k, Ne.symm n]
    · simp [z]
theorem lq (s : SpinState) (c l : Nat) (p : CpuLockCtx) (e : SpinLockEntry) (h1 : getCpuCtx c s.cpus = some p) (h2 : getLock l s.locks = some e) (h3 : e.locked = false) :
    getCpuCtx c (doLock s c l .irqsave).cpus = some { p with preemptCount := p.preemptCount + 1, irqsEnabled := false, heldStack := ⟨l, .irqsave, p.irqsEnabled⟩ :: p.heldStack } ∧ getLock l (doLock s c l .irqsave).locks = some { e with locked := true, nextTicket := e.nextTicket + 1, ownerCpu := some c } ∧ ∀ j, j ≠ l → getLock j (doLock s c l .irqsave).locks = getLock j s.locks := by
  have E : doLock s c l .irqsave = { s with cpus := setCpuCtx c (fun x => { x with preemptCount := x.preemptCount + 1, irqsEnabled := false, heldStack := ⟨l, .irqsave, p.irqsEnabled⟩ :: x.heldStack }) s.cpus, locks := setLock l (fun x => { x with locked := true, nextTicket := x.nextTicket + 1, ownerCpu := some c }) s.locks, acquireCount := s.acquireCount + 1 } := by
    simp only [doLock, h1, h2, h3]; rfl
  rw [E]; exact ⟨f1 _ _ _ _ h1 fun _ => rfl, f2 _ _ _ _ h2 fun _ => rfl, fun j n => f3 _ _ n _ _ fun _ => rfl⟩
theorem uq (s : SpinState) (c l : Nat) (p : CpuLockCtx) (e : SpinLockEntry) (b : Bool) (r : List HeldFrame) (h1 : getCpuCtx c s.cpus = some p) (h2 : getLock l s.locks = some e) (h3 : e.locked = true) (h4 : e.ownerCpu = some c) (h5 : p.heldStack = ⟨l, .irqsave, b⟩ :: r) :
    getCpuCtx c (doUnlock s c l .irqsave).cpus = some { p with preemptCount := p.preemptCount - 1, irqsEnabled := b, heldStack := r } ∧ ∀ j, j ≠ l → getLock j (doUnlock s c l .irqsave).locks = getLock j s.locks := by
  have E : doUnlock s c l .irqsave = { s with cpus := setCpuCtx c (fun x => { x with preemptCount := x.preemptCount - 1, irqsEnabled := b, heldStack := r }) s.cpus, locks := setLock l (fun x => { x with locked := false, ownerTicket := x.ownerTicket + 1, ownerCpu := none }) s.locks, releaseCount := s.releaseCount + 1 } := by
    simp only [doUnlock, h1, h2, h5]; rw [if_neg (by simp [h3, h4, bne, bm])]; rfl
  rw [E]; exact ⟨f1 _ _ _ _ h1 fun _ => rfl, fun j n => f3 _ _ n _ _ fun _ => rfl⟩
theorem c34 (s : SpinState) (cid l1 l2 : Nat) (c : CpuLockCtx) (e1 e2 : SpinLockEntry) (n : l1 ≠ l2) (hc : getCpuCtx cid s.cpus = some c) (hi : c.irqsEnabled = true) (a1 : getLock l1 s.locks = some e1) (b1 : e1.locked = false) (a2 : getLock l2 s.locks = some e2) (b2 : e2.locked = false) :
    (getCpuCtx cid (doUnlock (doLock (doLock s cid l1 .irqsave) cid l2 .irqsave) cid l2 .irqsave).cpus).map (·.irqsEnabled) = some false ∧
    (getCpuCtx cid (doUnlock (doUnlock (doLock (doLock s cid l1 .irqsave) cid l2 .irqsave) cid l2 .irqsave) cid l1 .irqsave).cpus).map (fun x => (x.preemptCount, x.irqsEnabled)) = some (c.preemptCount, true) := by
  obtain ⟨p1, p2, p3⟩ := lq s cid l1 c e1 hc a1 b1
  obtain ⟨q1, q2, q3⟩ := lq _ cid l2 _ e2 p1 ((p3 l2 (Ne.symm n)).trans a2) b2
  obtain ⟨r1, r3⟩ := uq _ cid l2 _ _ _ _ q1 q2 rfl rfl rfl
  obtain ⟨t1, -⟩ := uq _ cid l1 _ _ _ _ r1 ((r3 l1 n).trans ((q3 l1 n).trans p2)) rfl rfl rfl
  rw [r1, t1]; refine ⟨rfl, ?_⟩; simp only [Option.map_some, hi]; congr 2
theorem step_ok (s : SpinState) (o : SpinOp) (h : ValidSpin s) : ValidSpin (stepSpin s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  cases o with
  | addCpu c =>
    simp only [stepSpin]; split
    · exact h
    · rename_i z; refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), h2, fun x x1 => ⟨(h3 x x1).1, fun k => ⟨((h3 x x1).2 k).1, ?_⟩⟩, fun x x1 => ?_⟩
      · obtain ⟨d, d1, d2⟩ := ((h3 x x1).2 k).2; exact ⟨d, List.mem_append_left _ d1, d2⟩
      · rcases List.mem_append.1 x1 with m | m
        · exact h4 x m
        · rw [List.mem_singleton.1 m]; exact ⟨rfl, trivial, trivial, fun f m => (by cases m)⟩
  | addLock l =>
    simp only [stepSpin]; split
    · exact h
    · rename_i z; refine ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (t_gk _ _ (oi _ (Bool.eq_false_iff.2 z))), fun x x1 => ?_, fun x x1 => ⟨(h4 x x1).1, (h4 x x1).2.1, (h4 x x1).2.2.1, fun f f1 => ?_⟩⟩
      · rcases List.mem_append.1 x1 with m | m
        · exact h3 x m
        · rw [List.mem_singleton.1 m]; exact ⟨fun _ => ⟨rfl, rfl⟩, fun k => (by cases k)⟩
      · obtain ⟨d, d1, d2⟩ := (h4 x x1).2.2.2 f f1; exact ⟨d, List.mem_append_left _ d1, d2⟩
  | preemptDisable c =>
    simp only [stepSpin]; rcases e : getCpuCtx c s.cpus with _ | p
    · exact h
    · exact pu s h c p e _ (by rfl) (by rfl) (by rfl) (fun k => by (try dsimp only); omega)
  | preemptEnable c =>
    simp only [stepSpin]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; have z : p.explicitPreempt ≠ 0 := by simpa using z
        exact pu s h c p e _ (by rfl) (by rfl) (by rfl) (fun k => by (try dsimp only); omega)
  | lockPlain c l => exact lk s c l _ h
  | unlockPlain c l => exact ul s c l _ h
  | lockIrqsave c l => exact lk s c l _ h
  | unlockIrqrestore c l => exact ul s c l _ h
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint gn
--nohint gk
--nohint t_cn
--nohint t_ca
--nohint t_uo
--nohint t_ku
--nohint t_gn
--nohint t_gk
--nohint t_mf
--nohint bm
--nohint iv
--nohint lk
--nohint ul
--nohint pu



theorem run_ok (ops : List SpinOp) : ∀ s, ValidSpin s → ValidSpin (runSpin s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSpin (initSpin ) := by
  first | (simp [ValidSpin, initSpin, NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, rejSpin, doLock, doUnlock, StackIrqValid, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34]; done) | grind [ValidSpin, initSpin, NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, rejSpin, doLock, doUnlock, StackIrqValid, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34] | (simp [ValidSpin, initSpin, NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, rejSpin, doLock, doUnlock, StackIrqValid, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34]; omega)
theorem reach_ok  (ops : List SpinOp) : ValidSpin (runSpin (initSpin ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSpin (initSpin ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSpin, initSpin, NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, rejSpin, doLock, doUnlock, StackIrqValid, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34]; done) | grind [ValidSpin, initSpin, NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, rejSpin, doLock, doUnlock, StackIrqValid, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34] | (simp [ValidSpin, initSpin, NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, rejSpin, doLock, doUnlock, StackIrqValid, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34]; omega))
  · (simp_all [NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, initSpin, rejSpin, doLock, doUnlock, stepSpin, runSpin, StackIrqValid, ValidSpin, spinWitness, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34]; done)
  · (simp_all [NoDupNat, getCpuCtx, getLock, setCpuCtx, setLock, initSpin, rejSpin, doLock, doUnlock, stepSpin, runSpin, StackIrqValid, ValidSpin, spinWitness, getCpuCtx_mem, getCpuCtx_none, getCpuCtx_isNone, getLock_mem, getLock_none, getLock_isNone, NoDupNat_append, setCpuCtx_len_le, setCpuCtx_len_eq, setLock_len_le, setLock_len_eq, NoDupNat_app, NoDupNat_cat, getCpuCtx_gs, getCpuCtx_gn, getLock_gs, getLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_lockId_ap_id, NoDupNat_lockId_setLock_id, NoDupNat_cpuId_ap_id, NoDupNat_cpuId_setCpuCtx_id, setCpuCtx_yw, setCpuCtx_getCpuCtx_fs, setCpuCtx_getCpuCtx_fo, setCpuCtx_NoDupNat_yk, setLock_yw, setLock_getLock_fs, setLock_getLock_fo, setLock_NoDupNat_yk, getCpuCtx_pk, getLock_pk, f1, f2, f3, lq, uq, c34]; done)
  · rename_i h n hc hi a1 b1 a2 b2; exact (c34 _ _ _ _ _ _ _ n hc hi a1 b1 a2 b2).1
  · rename_i h n hc hi a1 b1 a2 b2; exact (c34 _ _ _ _ _ _ _ n hc hi a1 b1 a2 b2).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
