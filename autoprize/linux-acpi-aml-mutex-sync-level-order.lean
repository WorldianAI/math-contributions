/-
  AutoPrize (autoprize.org), problem linux-acpi-aml-mutex-sync-level-order
  Accepted 2026-12-31, proof id 61217, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getMutex_mem (k : Nat) (l : List AmlMutex) (e : AmlMutex) (h : getMutex k l = some e) : e ∈ l ∧ e.mutexId = k := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem getMutex_none (k : Nat) (l : List AmlMutex) (h : getMutex k l = none) : ∀ e ∈ l, e.mutexId ≠ k := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem getMutex_isNone (k : Nat) (l : List AmlMutex) (h : (getMutex k l).isSome = false) : getMutex k l = none := by
  induction l <;> first | grind [getMutex, Option.isSome] | grind (splits := 20) [getMutex, Option.isSome, Option.isSome]
theorem updateMutex_mem (k : Nat) (fn : AmlMutex → AmlMutex) (l : List AmlMutex) (x : AmlMutex) (h : x ∈ updateMutex k fn l) : x ∈ l ∨ ∃ e, getMutex k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getMutex, updateMutex] | grind (splits := 20) [getMutex, updateMutex, Option.isSome]
theorem updateMutex_same (k : Nat) (fn : AmlMutex → AmlMutex) (l : List AmlMutex) (hf : ∀ e, (fn e).mutexId = e.mutexId) : getMutex k (updateMutex k fn l) = (getMutex k l).map fn := by
  induction l <;> first | grind [getMutex, updateMutex] | grind (splits := 20) [getMutex, updateMutex, Option.isSome]
theorem updateMutex_other (k j : Nat) (fn : AmlMutex → AmlMutex) (l : List AmlMutex) (hf : ∀ e, (fn e).mutexId = e.mutexId) (h : j ≠ k) : getMutex j (updateMutex k fn l) = getMutex j l := by
  induction l <;> first | grind [getMutex, updateMutex] | grind (splits := 20) [getMutex, updateMutex, Option.isSome]
theorem getAmlThread_mem (k : Nat) (l : List AmlThread) (e : AmlThread) (h : getAmlThread k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getAmlThread] | grind (splits := 20) [getAmlThread, Option.isSome]
theorem getAmlThread_none (k : Nat) (l : List AmlThread) (h : getAmlThread k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getAmlThread] | grind (splits := 20) [getAmlThread, Option.isSome]
theorem getAmlThread_isNone (k : Nat) (l : List AmlThread) (h : (getAmlThread k l).isSome = false) : getAmlThread k l = none := by
  induction l <;> first | grind [getAmlThread, Option.isSome] | grind (splits := 20) [getAmlThread, Option.isSome, Option.isSome]
theorem updateAmlThread_mem (k : Nat) (fn : AmlThread → AmlThread) (l : List AmlThread) (x : AmlThread) (h : x ∈ updateAmlThread k fn l) : x ∈ l ∨ ∃ e, getAmlThread k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getAmlThread, updateAmlThread] | grind (splits := 20) [getAmlThread, updateAmlThread, Option.isSome]
theorem updateAmlThread_same (k : Nat) (fn : AmlThread → AmlThread) (l : List AmlThread) (hf : ∀ e, (fn e).tid = e.tid) : getAmlThread k (updateAmlThread k fn l) = (getAmlThread k l).map fn := by
  induction l <;> first | grind [getAmlThread, updateAmlThread] | grind (splits := 20) [getAmlThread, updateAmlThread, Option.isSome]
theorem updateAmlThread_other (k j : Nat) (fn : AmlThread → AmlThread) (l : List AmlThread) (hf : ∀ e, (fn e).tid = e.tid) (h : j ≠ k) : getAmlThread j (updateAmlThread k fn l) = getAmlThread j l := by
  induction l <;> first | grind [getAmlThread, updateAmlThread] | grind (splits := 20) [getAmlThread, updateAmlThread, Option.isSome]
theorem updateMutex_length (k : Nat) (fn : AmlMutex → AmlMutex) (l : List AmlMutex) : (updateMutex k fn l).length = l.length := by
  induction l <;> first | grind [updateMutex] | grind (splits := 20) [updateMutex, Option.isSome]
theorem updateAmlThread_length (k : Nat) (fn : AmlThread → AmlThread) (l : List AmlThread) : (updateAmlThread k fn l).length = l.length := by
  induction l <;> first | grind [updateAmlThread] | grind (splits := 20) [updateAmlThread, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getMutex_gs (id : Nat) (l : List AmlMutex) (x : AmlMutex) (h : getMutex id l = some x) : x ∈ l ∧ (x.mutexId == id) := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem getMutex_gn (id : Nat) (l : List AmlMutex) (h : getMutex id l = none) : ∀ x ∈ l, ¬(x.mutexId == id) := by
  induction l <;> first | grind [getMutex] | grind (splits := 20) [getMutex, Option.isSome]
theorem getAmlThread_gs (tid : Nat) (l : List AmlThread) (x : AmlThread) (h : getAmlThread tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getAmlThread] | grind (splits := 20) [getAmlThread, Option.isSome]
theorem getAmlThread_gn (tid : Nat) (l : List AmlThread) (h : getAmlThread tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getAmlThread] | grind (splits := 20) [getAmlThread, Option.isSome]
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
theorem NoDupNat_mutexId_ap_id (a : AmlMutex) (l : List AmlMutex) (h : NoDupNat (l.map (·.mutexId))) (h2 : ∀ x ∈ l, x.mutexId ≠ a.mutexId) : NoDupNat ((l ++ [a]).map (·.mutexId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateMutex_mutexId_s_hh (id : Nat) (f : AmlMutex → AmlMutex) (l : List AmlMutex) (hf_f : ∀ x, (f x).mutexId = x.mutexId) : ((updateMutex id f l).map (·.mutexId)).Sublist (l.map (·.mutexId)) := by
  induction l with
  | nil => simp [updateMutex]
  | cons a0 t ih =>
    simp only [updateMutex, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_mutexId_updateMutex_id (id : Nat) (f : AmlMutex → AmlMutex) (l : List AmlMutex) (hf_f : ∀ x, (f x).mutexId = x.mutexId) (h : NoDupNat (l.map (·.mutexId))) : NoDupNat ((updateMutex id f l).map (·.mutexId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateMutex_mutexId_s_hh id f l hf_f)
theorem NoDupNat_tid_ap_id (a : AmlThread) (l : List AmlThread) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateAmlThread_tid_s_hh (tid : Nat) (f : AmlThread → AmlThread) (l : List AmlThread) (hf_f : ∀ x, (f x).tid = x.tid) : ((updateAmlThread tid f l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [updateAmlThread]
  | cons a0 t ih =>
    simp only [updateAmlThread, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_updateAmlThread_id (tid : Nat) (f : AmlThread → AmlThread) (l : List AmlThread) (hf_f : ∀ x, (f x).tid = x.tid) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((updateAmlThread tid f l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateAmlThread_tid_s_hh tid f l hf_f)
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
theorem NoDupNat_AmlMutex_mutexId_uq_hh (l : List AmlMutex) (hn : NoDupNat (l.map (·.mutexId))) (x y : AmlMutex) (hx : x ∈ l) (hy : y ∈ l) (e : x.mutexId = y.mutexId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_AmlMutex_mutexId_ax_hh (l : List AmlMutex) (a : AmlMutex) (hn : NoDupNat (l.map (·.mutexId))) (h : ∀ y ∈ l, y.mutexId ≠ a.mutexId) : NoDupNat ((l ++ [a]).map (·.mutexId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_AmlThread_tid_uq_hh (l : List AmlThread) (hn : NoDupNat (l.map (·.tid))) (x y : AmlThread) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_AmlThread_tid_ax_hh (l : List AmlThread) (a : AmlThread) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateMutex_yw (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (x : AmlMutex) (h : x ∈ updateMutex id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.mutexId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateMutex] at h
  | cons a0 t ih => simp only [updateMutex] at h; grind
theorem updateMutex_yz_hh (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (h : ∀ y ∈ l, y.mutexId ≠ id0) : updateMutex id0 f0 l = l := by
  induction l with
  | nil => simp [updateMutex]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateMutex, *]
theorem updateMutex_mutexId_yk_hh (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (hf : ∀ y, (f0 y).mutexId = y.mutexId) (hn : (l.map (·.mutexId)).Nodup) (x : AmlMutex) (h : x ∈ updateMutex id0 f0 l) : (x ∈ l ∧ x.mutexId ≠ id0) ∨ ∃ y ∈ l, y.mutexId = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateMutex] at h
  | cons a0 t ih => have hz := updateMutex_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateMutex] at h; grind
theorem updateMutex_getMutex_fs (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (hf : ∀ y, (f0 y).mutexId = y.mutexId) : getMutex id0 (updateMutex id0 f0 l) = (getMutex id0 l).map f0 := by
  induction l with
  | nil => simp [updateMutex, getMutex]
  | cons a0 t ih => by_cases c : a0.mutexId = id0 <;> simp [updateMutex, getMutex, c, hf, ih]
theorem updateMutex_getMutex_fo (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (j : Nat) (hf : ∀ y, (f0 y).mutexId = y.mutexId) (hj : j ≠ id0) : getMutex j (updateMutex id0 f0 l) = getMutex j l := by
  induction l with
  | nil => simp [updateMutex, getMutex]
  | cons a0 t ih => by_cases c : a0.mutexId = id0 <;> by_cases c2 : a0.mutexId = j <;> first | (simp [updateMutex, getMutex, c, c2, hf, ih]; done) | (simp [updateMutex, getMutex, c, c2, hf, ih] <;> simp_all; done) | grind [updateMutex, getMutex]
theorem updateMutex_NoDupNat_yi_hh (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (y : AmlMutex) (hn : NoDupNat (l.map (·.mutexId))) (h : y ∈ l) : (y ∈ updateMutex id0 f0 l ∧ y.mutexId ≠ id0) ∨ (f0 y ∈ updateMutex id0 f0 l ∧ y.mutexId = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateMutex_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mutexId = id0
      · exact Or.inr ⟨by simp [updateMutex, c], c⟩
      · exact Or.inl ⟨by simp [updateMutex, c], c⟩
    · by_cases c : a0.mutexId = id0
      · have e : y.mutexId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateMutex, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateMutex, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateMutex, c, q.1], q.2⟩
grind_pattern updateMutex_NoDupNat_yi_hh => updateMutex id0 f0 l, y ∈ l
theorem updateMutex_NoDupNat_ye_hh (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (e x : AmlMutex) (hf : ∀ y, (f0 y).mutexId = y.mutexId) (hn : NoDupNat (l.map (·.mutexId))) (hm : e ∈ l) (hk : e.mutexId = id0) (h : x ∈ updateMutex id0 f0 l) : (x ∈ l ∧ x.mutexId ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateMutex_mutexId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_AmlMutex_mutexId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateMutex_NoDupNat_ye_hh => x ∈ updateMutex id0 f0 l, e ∈ l
theorem updateMutex_NoDupNat_yk (id0 : Nat) (f0 : AmlMutex → AmlMutex) (l : List AmlMutex) (hf : ∀ y, (f0 y).mutexId = y.mutexId) (hn : NoDupNat (l.map (·.mutexId))) (x : AmlMutex) (h : x ∈ updateMutex id0 f0 l) : (x ∈ l ∧ x.mutexId ≠ id0) ∨ ∃ y ∈ l, y.mutexId = id0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateMutex_mutexId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updateAmlThread_yw (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (x : AmlThread) (h : x ∈ updateAmlThread tid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateAmlThread] at h
  | cons a0 t ih => simp only [updateAmlThread] at h; grind
theorem updateAmlThread_yz_hh (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (h : ∀ y ∈ l, y.tid ≠ tid0) : updateAmlThread tid0 f0 l = l := by
  induction l with
  | nil => simp [updateAmlThread]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateAmlThread, *]
theorem updateAmlThread_tid_yk_hh (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (hf : ∀ y, (f0 y).tid = y.tid) (hn : (l.map (·.tid)).Nodup) (x : AmlThread) (h : x ∈ updateAmlThread tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateAmlThread] at h
  | cons a0 t ih => have hz := updateAmlThread_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateAmlThread] at h; grind
theorem updateAmlThread_getAmlThread_fs (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (hf : ∀ y, (f0 y).tid = y.tid) : getAmlThread tid0 (updateAmlThread tid0 f0 l) = (getAmlThread tid0 l).map f0 := by
  induction l with
  | nil => simp [updateAmlThread, getAmlThread]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> simp [updateAmlThread, getAmlThread, c, hf, ih]
theorem updateAmlThread_getAmlThread_fo (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (j : Nat) (hf : ∀ y, (f0 y).tid = y.tid) (hj : j ≠ tid0) : getAmlThread j (updateAmlThread tid0 f0 l) = getAmlThread j l := by
  induction l with
  | nil => simp [updateAmlThread, getAmlThread]
  | cons a0 t ih => by_cases c : a0.tid = tid0 <;> by_cases c2 : a0.tid = j <;> first | (simp [updateAmlThread, getAmlThread, c, c2, hf, ih]; done) | (simp [updateAmlThread, getAmlThread, c, c2, hf, ih] <;> simp_all; done) | grind [updateAmlThread, getAmlThread]
theorem updateAmlThread_NoDupNat_yi_hh (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (y : AmlThread) (hn : NoDupNat (l.map (·.tid))) (h : y ∈ l) : (y ∈ updateAmlThread tid0 f0 l ∧ y.tid ≠ tid0) ∨ (f0 y ∈ updateAmlThread tid0 f0 l ∧ y.tid = tid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateAmlThread_yz_hh tid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.tid = tid0
      · exact Or.inr ⟨by simp [updateAmlThread, c], c⟩
      · exact Or.inl ⟨by simp [updateAmlThread, c], c⟩
    · by_cases c : a0.tid = tid0
      · have e : y.tid ≠ tid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateAmlThread, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateAmlThread, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateAmlThread, c, q.1], q.2⟩
grind_pattern updateAmlThread_NoDupNat_yi_hh => updateAmlThread tid0 f0 l, y ∈ l
theorem updateAmlThread_NoDupNat_ye_hh (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (e x : AmlThread) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (hm : e ∈ l) (hk : e.tid = tid0) (h : x ∈ updateAmlThread tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateAmlThread_tid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_AmlThread_tid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateAmlThread_NoDupNat_ye_hh => x ∈ updateAmlThread tid0 f0 l, e ∈ l
theorem updateAmlThread_NoDupNat_yk (tid0 : Nat) (f0 : AmlThread → AmlThread) (l : List AmlThread) (hf : ∀ y, (f0 y).tid = y.tid) (hn : NoDupNat (l.map (·.tid))) (x : AmlThread) (h : x ∈ updateAmlThread tid0 f0 l) : (x ∈ l ∧ x.tid ≠ tid0) ∨ ∃ y ∈ l, y.tid = tid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateAmlThread_tid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getMutex_pk_hh (id0 : Nat) (l : List AmlMutex) (e : AmlMutex) (h : getMutex id0 l = some e) : e ∈ l ∧ (e.mutexId == id0) := by
  induction l generalizing e with
  | nil => simp [getMutex] at h
  | cons a0 t ih => first | grind [getMutex] | (simp only [getMutex] at h; (repeat' split at h) <;> grind)
grind_pattern getMutex_pk_hh => getMutex id0 l, some e
theorem getMutex_pk (id0 : Nat) (l : List AmlMutex) (e : AmlMutex) (h : getMutex id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getMutex] at h
  | cons a0 t ih => first | grind [getMutex] | (simp only [getMutex] at h; (repeat' split at h) <;> grind)
theorem getAmlThread_pk_hh (tid0 : Nat) (l : List AmlThread) (e : AmlThread) (h : getAmlThread tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getAmlThread] at h
  | cons a0 t ih => first | grind [getAmlThread] | (simp only [getAmlThread] at h; (repeat' split at h) <;> grind)
grind_pattern getAmlThread_pk_hh => getAmlThread tid0 l, some e
theorem getAmlThread_pk (tid0 : Nat) (l : List AmlThread) (e : AmlThread) (h : getAmlThread tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getAmlThread] at h
  | cons a0 t ih => first | grind [getAmlThread] | (simp only [getAmlThread] at h; (repeat' split at h) <;> grind)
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
def cn (g : AmlMutex → Nat) : List AmlMutex → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : AmlMutex → Nat) (l : List AmlMutex) (x : AmlMutex) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : AmlMutex → AmlMutex) (l : List AmlMutex) (p : AmlMutex) (h : getMutex i l = some p) (n : NoDupNat (l.map (·.mutexId))) (hk : (f p).mutexId = p.mutexId) : (p ∈ l ∧ p.mutexId = i) ∧ (updateMutex i f l).map (·.mutexId) = l.map (·.mutexId) ∧ (∀ x ∈ updateMutex i f l, x = f p ∨ (x ∈ l ∧ x.mutexId ≠ i)) ∧ (∀ g : AmlMutex → Nat, cn g (updateMutex i f l) + g p = cn g l + g (f p)) ∧ getMutex i (updateMutex i f l) = some (f p) ∧ f p ∈ updateMutex i f l ∧ ∀ y ∈ l, y.mutexId ≠ i → y ∈ updateMutex i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getMutex] at h; simp only [updateMutex]; split at h
    · rename_i z; cases h; have z' : p.mutexId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getMutex]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.mutexId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getMutex]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List AmlMutex) (h : getMutex i l = none) : ∀ r ∈ l, r.mutexId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getMutex] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List AmlMutex) (h : getMutex i l = none) : i ∉ l.map (·.mutexId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List AmlMutex) (h : NoDupNat (l.map (·.mutexId))) (d : AmlMutex) (m : d ∈ l) : getMutex d.mutexId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getMutex]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem un (l : List AmlMutex) (h : NoDupNat (l.map (·.mutexId))) (a b : AmlMutex) (ha : a ∈ l) (hb : b ∈ l) (e : a.mutexId = b.mutexId) : a = b := by
  have p := mf l h a ha; rw [e, mf l h b hb] at p; cases p; rfl
def t_cn (g : AmlThread → Nat) : List AmlThread → Nat | [] => 0 | b :: r => g b + t_cn g r
theorem t_ca (g : AmlThread → Nat) (l : List AmlThread) (x : AmlThread) : t_cn g (l ++ [x]) = t_cn g l + g x := by
  induction l with
  | nil => simp [t_cn]
  | cons a t ih => simp only [List.cons_append, t_cn, ih]; omega
theorem t_ku (i : Nat) (f : AmlThread → AmlThread) (l : List AmlThread) (p : AmlThread) (h : getAmlThread i l = some p) (n : NoDupNat (l.map (·.tid))) (hk : (f p).tid = p.tid) : (p ∈ l ∧ p.tid = i) ∧ (updateAmlThread i f l).map (·.tid) = l.map (·.tid) ∧ (∀ x ∈ updateAmlThread i f l, x = f p ∨ (x ∈ l ∧ x.tid ≠ i)) ∧ (∀ g : AmlThread → Nat, t_cn g (updateAmlThread i f l) + g p = t_cn g l + g (f p)) ∧ getAmlThread i (updateAmlThread i f l) = some (f p) ∧ f p ∈ updateAmlThread i f l ∧ ∀ y ∈ l, y.tid ≠ i → y ∈ updateAmlThread i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getAmlThread] at h; simp only [updateAmlThread]; split at h
    · rename_i z; cases h; have z' : p.tid = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [t_cn]; omega, by simp only [getAmlThread]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.tid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [t_cn]; omega, by simp only [getAmlThread]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem t_gn (i : Nat) (l : List AmlThread) (h : getAmlThread i l = none) : ∀ r ∈ l, r.tid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getAmlThread] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem t_gk (i : Nat) (l : List AmlThread) (h : getAmlThread i l = none) : i ∉ l.map (·.tid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact t_gn i l h x m q
theorem t_mf (l : List AmlThread) (h : NoDupNat (l.map (·.tid))) (d : AmlThread) (m : d ∈ l) : getAmlThread d.tid l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getAmlThread]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem t_un (l : List AmlThread) (h : NoDupNat (l.map (·.tid))) (a b : AmlThread) (ha : a ∈ l) (hb : b ∈ l) (e : a.tid = b.tid) : a = b := by
  have p := t_mf l h a ha; rw [e, t_mf l h b hb] at p; cases p; rfl
def L (a b : List AmlMutex) : Prop := ∀ j x, getMutex j a = some x → ∃ y, getMutex j b = some y ∧ y.syncLevel = x.syncLevel
theorem lu (i : Nat) (f : AmlMutex → AmlMutex) (hf : ∀ x, (f x).mutexId = x.mutexId ∧ (f x).syncLevel = x.syncLevel) (l : List AmlMutex) : L l (updateMutex i f l) := by
  induction l with
  | nil => intro j x h; cases h
  | cons a t ih =>
    intro j x h; simp only [getMutex] at h; simp only [updateMutex]; split at h
    · rename_i z; cases h; split
      · exact ⟨f a, by simp only [getMutex, (hf a).1]; rw [if_pos z], (hf a).2⟩
      · exact ⟨a, by simp only [getMutex]; rw [if_pos z], rfl⟩
    · rename_i z; split
      · exact ⟨x, by simp only [getMutex, (hf a).1]; rw [if_neg z]; exact h, rfl⟩
      · obtain ⟨y, y1, y2⟩ := ih j x h; exact ⟨y, by simp only [getMutex]; rw [if_neg z]; exact y1, y2⟩
theorem la (l r : List AmlMutex) : L l (l ++ r) := by
  induction l with
  | nil => intro j x h; cases h
  | cons a t ih => intro j x h; simp only [getMutex] at h; simp only [List.cons_append, getMutex]; split at h
                   · rename_i z; rw [if_pos z]; exact ⟨x, h, rfl⟩
                   · rename_i z; rw [if_neg z]; exact ih j x h
theorem ln (a b : List AmlMutex) (h : L a b) (l : List Nat) (g : NonIncreasingLevels a l) : NonIncreasingLevels b l := by
  induction l with
  | nil => trivial
  | cons x r ih => cases r with
    | nil => trivial
    | cons y t => obtain ⟨⟨x1, x2, e1, e2, e3⟩, g⟩ := g; obtain ⟨y1, f1, f2⟩ := h _ _ e1; obtain ⟨y2, f3, f4⟩ := h _ _ e2
                  exact ⟨⟨y1, y2, f1, f3, by rw [f2, f4]; exact e3⟩, ih g⟩
theorem nt (a : List AmlMutex) (x : Nat) (r : List Nat) (g : NonIncreasingLevels a (x :: r)) : NonIncreasingLevels a r := by
  cases r with
  | nil => trivial
  | cons y t => exact g.2
theorem uid (i : Nat) (l : List AmlThread) : updateAmlThread i (fun x => x) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateAmlThread, ih, ite_self]
theorem up (s : AcpiMutexState) (h : ValidAcpiMutex s) (i j : Nat) (t : AmlThread) (e1 : getAmlThread i s.threads = some t) (m : AmlMutex) (e2 : getMutex j s.mutexes = some m) (F : AmlMutex → AmlMutex) (G : AmlThread → AmlThread) (hf : ∀ x, (F x).mutexId = x.mutexId ∧ (F x).syncLevel = x.syncLevel) (hg : (G t).tid = t.tid)
    (d1 : (F m).owner.isSome ↔ (F m).acqDepth ≥ 1) (d2 : ∀ k, k ≠ j → (k ∈ (G t).heldStack ↔ k ∈ t.heldStack)) (d3 : j ∈ (G t).heldStack ↔ (F m).owner = some i) (d4 : ∀ u, (F m).owner = some u → u = i) (d5 : ∀ u, m.owner = some u → u = i) (d6 : NoDupNat (G t).heldStack) (d7 : NonIncreasingLevels s.mutexes (G t).heldStack) (a b c d e : Nat) : ValidAcpiMutex ⟨updateMutex j F s.mutexes, updateAmlThread i G s.threads, a, b, c, d, e⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨⟨a1, a0⟩, a2, a3, -, a5, a6, a7⟩ := ku j F _ m e2 h1 (hf m).1; obtain ⟨⟨b1, b0⟩, b2, b3, -, b5, b6, b7⟩ := t_ku i G _ t e1 h2 hg
  refine ⟨by (try dsimp only); rw [a2]; exact h1, by (try dsimp only); rw [b2]; exact h2, fun x k => ?_, fun x k => ?_⟩
  · rcases a3 x k with q | ⟨q, n⟩
    · rw [q]; refine ⟨by rw [(hf m).2]; exact (h3 m a1).1, d1, fun u v => ⟨_, b6, hg.trans (b0.trans (d4 u v).symm), by rw [(hf m).1, a0]; exact d3.2 (by rw [v, d4 u v])⟩⟩
    · have w := h3 x q; refine ⟨w.1, w.2.1, fun u v => ?_⟩; obtain ⟨y, y1, y2, y3⟩ := w.2.2 u v; by_cases z : y.tid = i
      · rw [t_un _ h2 y t y1 b1 (z.trans b0.symm)] at y3 y2; exact ⟨_, b6, hg.trans y2, (d2 _ n).2 y3⟩
      · exact ⟨y, b7 y y1 z, y2, y3⟩
  · have O : ∀ k, k ≠ j → ∀ u, (∃ m ∈ s.mutexes, m.mutexId = k ∧ m.owner = some u) → ∃ m ∈ updateMutex j F s.mutexes, m.mutexId = k ∧ m.owner = some u := fun k n u ⟨y, y1, y2, y3⟩ => ⟨y, a7 y y1 (by rw [y2]; exact n), y2, y3⟩
    rcases b3 x k with q | ⟨q, n⟩
    · rw [q]; refine ⟨d6, ln _ _ (lu _ _ hf _) _ d7, fun k v => ?_⟩; by_cases z : k = j
      · rw [z] at v ⊢; exact ⟨_, a6, (hf m).1.trans a0, by rw [d3.1 v, hg, b0]⟩
      · rw [hg]; exact O k z _ ((h4 t b1).2.2 k ((d2 k z).1 v))
    · have w := h4 x q; refine ⟨w.1, ln _ _ (lu _ _ hf _) _ w.2.1, fun k v => ?_⟩; by_cases z : k = j
      · obtain ⟨y, y1, y2, y3⟩ := w.2.2 k v; rw [un _ h1 y m y1 a1 (y2.trans (z.trans a0.symm))] at y3; exact absurd (d5 _ y3) n
      · exact O k z _ (w.2.2 k v)
theorem step_ok (s : AcpiMutexState) (o : AcpiMutexOp) (h : ValidAcpiMutex s) : ValidAcpiMutex (stepAcpiMutex s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  have M : ∀ a m, getMutex a s.mutexes = some m → m ∈ s.mutexes ∧ m.mutexId = a := fun a m e => (ku a id _ m e h1 rfl).1
  have N : ∀ a m, getAmlThread a s.threads = some m → m ∈ s.threads ∧ m.tid = a := fun a m e => (t_ku a id _ m e h2 rfl).1
  have W : ∀ a t j m, getAmlThread a s.threads = some t → getMutex j s.mutexes = some m → (j ∈ t.heldStack ↔ m.owner = some a) := fun a t j m e1 e2 => by
    obtain ⟨p1, p2⟩ := M _ _ e2; obtain ⟨q1, q2⟩ := N _ _ e1; constructor
    · intro k; obtain ⟨y, y1, y2, y3⟩ := (h4 t q1).2.2 j k; rw [un _ h1 y m y1 p1 (y2.trans p2.symm), q2] at y3; exact y3
    · intro k; obtain ⟨y, y1, y2, y3⟩ := (h3 m p1).2.2 a k; rw [t_un _ h2 y t y1 q1 (y2.trans q2.symm), p2] at y3; exact y3
  cases o with
  | createMutex j l =>
    simp only [stepAcpiMutex]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z.2))), h2, fun x m => ?_, fun x m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact h3 x m
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.le_of_not_lt z.1, ⟨fun k => (by cases k), fun k => (by cases k)⟩, fun u k => (by cases k)⟩
      · have w := h4 x m; refine ⟨w.1, ln _ _ (la _ _) _ w.2.1, fun k v => ?_⟩; obtain ⟨y, y1, y2⟩ := w.2.2 k v; exact ⟨y, List.mem_append_left _ y1, y2⟩
  | createThread i =>
    simp only [stepAcpiMutex]; split
    · exact h
    · rename_i z; refine ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 (t_gk _ _ (oi _ (Bool.eq_false_iff.2 z))), fun x m => ?_, fun x m => ?_⟩
      · have w := h3 x m; refine ⟨w.1, w.2.1, fun u k => ?_⟩; obtain ⟨y, y1, y2⟩ := w.2.2 u k; exact ⟨y, List.mem_append_left _ y1, y2⟩
      · rcases List.mem_append.1 m with m | m
        · exact h4 x m
        · rw [List.mem_singleton.1 m]; exact ⟨trivial, trivial, fun k m => (by cases m)⟩
  | acquireMutex i j =>
    simp only [stepAcpiMutex]; split
    · rename_i t m e1 e2; have w := h4 t (N _ _ e1).1; have H := W _ _ _ _ e1 e2; split
      · exact h
      · rename_i z; split
        · rename_i o; rw [o] at H; have nj : j ∉ t.heldStack := fun k => (by cases H.1 k)
          refine up s h i j t e1 m e2 (fun x => { x with owner := some i, acqDepth := 1 }) (fun x => { x with heldStack := j :: x.heldStack }) (fun _ => ⟨rfl, rfl⟩) (by rfl) ⟨fun _ => Nat.le_refl _, fun _ => rfl⟩ (fun k n => by simp [n]) (by simp) (fun u k => (Option.some.inj k).symm) (fun u k => by rw [o] at k; cases k) ⟨nj, w.1⟩ ?_ _ _ _ _ _
          have w2 := w.2.1; have w3 := w.2.2; (try dsimp only); cases e : t.heldStack with
          | nil => trivial
          | cons x r =>
            rw [e] at w2 w3; obtain ⟨y, y1, y2, y3⟩ := w3 x (by simp); have g := mf _ h1 y y1; rw [y2] at g
            refine ⟨⟨m, y, e2, g, ?_⟩, w2⟩; simp only [topSyncLevel, e, g, List.isEmpty_cons, Bool.not_false, Bool.true_and, decide_eq_true_eq] at z; omega
        · rename_i u o; split
          · rename_i q; have q : u = i := by simpa using q
            rw [q] at o; have R := up s h i j t e1 m e2 (fun x => { x with acqDepth := x.acqDepth + 1 }) (fun x => x) (fun _ => ⟨rfl, rfl⟩) rfl ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _), fun _ => by (try dsimp only); rw [o]; rfl⟩ (fun _ _ => Iff.rfl) H (fun u k => by have k : m.owner = some u := k; rw [o] at k; exact (Option.some.inj k).symm) (fun u k => by rw [o] at k; exact (Option.some.inj k).symm) w.1 w.2.1 (s.acquireCount + 1) s.releaseCount s.orderRejectCount s.busyRejectCount s.rejectCount
            rw [uid] at R; exact R
          · exact h
    · exact h
  | releaseMutex i j =>
    simp only [stepAcpiMutex]; split
    · rename_i t m e1 e2; have w := h4 t (N _ _ e1).1; have H := W _ _ _ _ e1 e2; split
      · exact h
      · rename_i o; have o : m.owner = some i := by simpa using o
        split
        · rename_i q; have R := up s h i j t e1 m e2 (fun x => { x with acqDepth := x.acqDepth - 1 }) (fun x => x) (fun _ => ⟨rfl, rfl⟩) rfl ⟨fun _ => by (try dsimp only); omega, fun _ => by (try dsimp only); rw [o]; rfl⟩ (fun _ _ => Iff.rfl) H (fun u k => by have k : m.owner = some u := k; rw [o] at k; exact (Option.some.inj k).symm) (fun u k => by rw [o] at k; exact (Option.some.inj k).symm) w.1 w.2.1 s.acquireCount (s.releaseCount + 1) s.orderRejectCount s.busyRejectCount s.rejectCount
          rw [uid] at R; exact R
        · split
          · rename_i x r e; split
            · rename_i q; have q : x = j := by simpa using q
              rw [e, q] at w; exact up s h i j t e1 m e2 (fun x => { x with owner := none, acqDepth := 0 }) (fun x => { x with heldStack := r }) (fun _ => ⟨rfl, rfl⟩) (by rfl) ⟨fun k => (by cases k), fun k => (by cases k)⟩ (fun k n => by (try dsimp only); rw [e, q]; simp [n]) ⟨fun k => absurd k w.1.1, fun k => (by cases k)⟩ (fun u k => (by cases k)) (fun u k => by rw [o] at k; exact (Option.some.inj k).symm) w.1.2 (nt _ _ _ w.2.1) _ _ _ _ _
            · exact h
          · exact h
    · exact h
theorem tp (a : List AmlMutex) (x : Nat) (r : List Nat) (g : NonIncreasingLevels a (x :: r)) (y : Nat) (m : y ∈ r) : ∃ p q, getMutex x a = some p ∧ getMutex y a = some q ∧ p.syncLevel ≥ q.syncLevel := by
  induction r generalizing x with
  | nil => cases m
  | cons z t ih => obtain ⟨⟨x1, x2, e1, e2, e3⟩, g⟩ := g; rcases List.mem_cons.1 m with m | m
                   · rw [m]; exact ⟨x1, x2, e1, e2, e3⟩
                   · obtain ⟨p, q, f1, f2, f3⟩ := ih z g m; rw [e2] at f1; cases f1; exact ⟨x1, q, e1, f2, Nat.le_trans f3 e3⟩
theorem cA (s : AcpiMutexState) (t : AmlThread) (m : AmlMutex) (h : ValidAcpiMutex s) (a : t ∈ s.threads) (b : m ∈ s.mutexes) (c : t.heldStack ≠ []) (d : m.syncLevel < topSyncLevel s.mutexes t) : (stepAcpiMutex s (.acquireMutex t.tid m.mutexId)).mutexes = s.mutexes ∧ (stepAcpiMutex s (.acquireMutex t.tid m.mutexId)).threads = s.threads ∧ (stepAcpiMutex s (.acquireMutex t.tid m.mutexId)).orderRejectCount = s.orderRejectCount + 1 := by
  simp only [stepAcpiMutex, t_mf _ h.2.1 t a, mf _ h.1 m b]; rw [if_pos (by simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]; exact ⟨c, d⟩)]; exact ⟨rfl, rfl, rfl⟩
theorem cB (s : AcpiMutexState) (t u : AmlThread) (j : Nat) (h : ValidAcpiMutex s) (a : t ∈ s.threads) (b : u ∈ s.threads) (c : j ∈ t.heldStack) (d : j ∈ u.heldStack) : t.tid = u.tid := by
  obtain ⟨x, x1, x2, x3⟩ := (h.2.2.2 t a).2.2 j c; obtain ⟨y, y1, y2, y3⟩ := (h.2.2.2 u b).2.2 j d
  rw [un _ h.1 x y x1 y1 (x2.trans y2.symm), y3] at x3; exact (Option.some.inj x3).symm
theorem cC (s : AcpiMutexState) (t : AmlThread) (m n : AmlMutex) (h : ValidAcpiMutex s) (a : t ∈ s.threads) (b : m ∈ s.mutexes) (c : n ∈ s.mutexes) (d : n.mutexId ∈ t.heldStack) (e : m.syncLevel < n.syncLevel) : m.syncLevel < topSyncLevel s.mutexes t := by
  have w := (h.2.2.2 t a).2.1; have g := mf _ h.1 n c; unfold topSyncLevel; cases q : t.heldStack with
  | nil => rw [q] at d; cases d
  | cons x r => rw [q] at d w; rcases List.mem_cons.1 d with d | d
                · (try dsimp only); rw [← d, g]; exact e
                · obtain ⟨p, k, f1, f2, f3⟩ := tp _ _ _ w _ d; rw [g] at f2; cases f2; (try dsimp only); rw [f1]; exact Nat.lt_of_lt_of_le e f3
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint un
--nohint t_cn
--nohint t_ca
--nohint t_ku
--nohint t_gn
--nohint t_gk
--nohint t_mf
--nohint t_un
--nohint L
--nohint lu
--nohint la
--nohint ln
--nohint nt
--nohint uid
--nohint up
--nohint tp
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List AcpiMutexOp) : ∀ s, ValidAcpiMutex s → ValidAcpiMutex (runAcpiMutex s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidAcpiMutex (initAcpiMutex ) := by
  first | (simp [ValidAcpiMutex, initAcpiMutex, NoDupNat, getMutex, updateMutex, getAmlThread, updateAmlThread, topSyncLevel, NonIncreasingLevels, getMutex_mem, getMutex_none, getMutex_isNone, updateMutex_mem, updateMutex_same, updateMutex_other, getAmlThread_mem, getAmlThread_none, getAmlThread_isNone, updateAmlThread_mem, updateAmlThread_same, updateAmlThread_other, updateMutex_length, updateAmlThread_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMutex_gs, getMutex_gn, getAmlThread_gs, getAmlThread_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mutexId_ap_id, NoDupNat_mutexId_updateMutex_id, NoDupNat_tid_ap_id, NoDupNat_tid_updateAmlThread_id, updateMutex_yw, updateMutex_getMutex_fs, updateMutex_getMutex_fo, updateMutex_NoDupNat_yk, updateAmlThread_yw, updateAmlThread_getAmlThread_fs, updateAmlThread_getAmlThread_fo, updateAmlThread_NoDupNat_yk, getMutex_pk, getAmlThread_pk]; done) | grind [ValidAcpiMutex, initAcpiMutex, NoDupNat, getMutex, updateMutex, getAmlThread, updateAmlThread, topSyncLevel, NonIncreasingLevels, getMutex_mem, getMutex_none, getMutex_isNone, updateMutex_mem, updateMutex_same, updateMutex_other, getAmlThread_mem, getAmlThread_none, getAmlThread_isNone, updateAmlThread_mem, updateAmlThread_same, updateAmlThread_other, updateMutex_length, updateAmlThread_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMutex_gs, getMutex_gn, getAmlThread_gs, getAmlThread_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mutexId_ap_id, NoDupNat_mutexId_updateMutex_id, NoDupNat_tid_ap_id, NoDupNat_tid_updateAmlThread_id, updateMutex_yw, updateMutex_getMutex_fs, updateMutex_getMutex_fo, updateMutex_NoDupNat_yk, updateAmlThread_yw, updateAmlThread_getAmlThread_fs, updateAmlThread_getAmlThread_fo, updateAmlThread_NoDupNat_yk, getMutex_pk, getAmlThread_pk] | (simp [ValidAcpiMutex, initAcpiMutex, NoDupNat, getMutex, updateMutex, getAmlThread, updateAmlThread, topSyncLevel, NonIncreasingLevels, getMutex_mem, getMutex_none, getMutex_isNone, updateMutex_mem, updateMutex_same, updateMutex_other, getAmlThread_mem, getAmlThread_none, getAmlThread_isNone, updateAmlThread_mem, updateAmlThread_same, updateAmlThread_other, updateMutex_length, updateAmlThread_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMutex_gs, getMutex_gn, getAmlThread_gs, getAmlThread_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mutexId_ap_id, NoDupNat_mutexId_updateMutex_id, NoDupNat_tid_ap_id, NoDupNat_tid_updateAmlThread_id, updateMutex_yw, updateMutex_getMutex_fs, updateMutex_getMutex_fo, updateMutex_NoDupNat_yk, updateAmlThread_yw, updateAmlThread_getAmlThread_fs, updateAmlThread_getAmlThread_fo, updateAmlThread_NoDupNat_yk, getMutex_pk, getAmlThread_pk]; omega)
theorem reach_ok  (ops : List AcpiMutexOp) : ValidAcpiMutex (runAcpiMutex (initAcpiMutex ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runAcpiMutex (initAcpiMutex ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAcpiMutex, initAcpiMutex, NoDupNat, getMutex, updateMutex, getAmlThread, updateAmlThread, topSyncLevel, NonIncreasingLevels, getMutex_mem, getMutex_none, getMutex_isNone, updateMutex_mem, updateMutex_same, updateMutex_other, getAmlThread_mem, getAmlThread_none, getAmlThread_isNone, updateAmlThread_mem, updateAmlThread_same, updateAmlThread_other, updateMutex_length, updateAmlThread_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMutex_gs, getMutex_gn, getAmlThread_gs, getAmlThread_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mutexId_ap_id, NoDupNat_mutexId_updateMutex_id, NoDupNat_tid_ap_id, NoDupNat_tid_updateAmlThread_id, updateMutex_yw, updateMutex_getMutex_fs, updateMutex_getMutex_fo, updateMutex_NoDupNat_yk, updateAmlThread_yw, updateAmlThread_getAmlThread_fs, updateAmlThread_getAmlThread_fo, updateAmlThread_NoDupNat_yk, getMutex_pk, getAmlThread_pk]; done) | grind [ValidAcpiMutex, initAcpiMutex, NoDupNat, getMutex, updateMutex, getAmlThread, updateAmlThread, topSyncLevel, NonIncreasingLevels, getMutex_mem, getMutex_none, getMutex_isNone, updateMutex_mem, updateMutex_same, updateMutex_other, getAmlThread_mem, getAmlThread_none, getAmlThread_isNone, updateAmlThread_mem, updateAmlThread_same, updateAmlThread_other, updateMutex_length, updateAmlThread_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMutex_gs, getMutex_gn, getAmlThread_gs, getAmlThread_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mutexId_ap_id, NoDupNat_mutexId_updateMutex_id, NoDupNat_tid_ap_id, NoDupNat_tid_updateAmlThread_id, updateMutex_yw, updateMutex_getMutex_fs, updateMutex_getMutex_fo, updateMutex_NoDupNat_yk, updateAmlThread_yw, updateAmlThread_getAmlThread_fs, updateAmlThread_getAmlThread_fo, updateAmlThread_NoDupNat_yk, getMutex_pk, getAmlThread_pk] | (simp [ValidAcpiMutex, initAcpiMutex, NoDupNat, getMutex, updateMutex, getAmlThread, updateAmlThread, topSyncLevel, NonIncreasingLevels, getMutex_mem, getMutex_none, getMutex_isNone, updateMutex_mem, updateMutex_same, updateMutex_other, getAmlThread_mem, getAmlThread_none, getAmlThread_isNone, updateAmlThread_mem, updateAmlThread_same, updateAmlThread_other, updateMutex_length, updateAmlThread_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getMutex_gs, getMutex_gn, getAmlThread_gs, getAmlThread_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_mutexId_ap_id, NoDupNat_mutexId_updateMutex_id, NoDupNat_tid_ap_id, NoDupNat_tid_updateAmlThread_id, updateMutex_yw, updateMutex_getMutex_fs, updateMutex_getMutex_fo, updateMutex_NoDupNat_yk, updateAmlThread_yw, updateAmlThread_getAmlThread_fs, updateAmlThread_getAmlThread_fo, updateAmlThread_NoDupNat_yk, getMutex_pk, getAmlThread_pk]; omega))
  · rename_i h a b c d; exact (cA _ _ _ h a b c d).1
  · rename_i h a b c d; exact (cA _ _ _ h a b c d).2.1
  · rename_i h a b c d; exact (cA _ _ _ h a b c d).2.2
  · rename_i h a b c d; exact cB _ _ _ _ h a b c d
  · rename_i h a b c d e; exact cC _ _ _ _ h a b c d e
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
