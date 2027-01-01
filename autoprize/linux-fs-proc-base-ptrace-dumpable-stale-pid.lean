/-
  AutoPrize (autoprize.org), problem linux-fs-proc-base-ptrace-dumpable-stale-pid
  Accepted 2026-12-31, proof id 61201, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findTask_mem (k : Nat) (l : List ProcTask) (e : ProcTask) (h : findTask k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_none (k : Nat) (l : List ProcTask) (h : findTask k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_isNone (k : Nat) (l : List ProcTask) (h : (findTask k l).isSome = false) : findTask k l = none := by
  induction l <;> first | grind [findTask, Option.isSome] | grind (splits := 20) [findTask, Option.isSome, Option.isSome]
theorem findDentry_mem (k : Nat) (l : List ProcDentry) (e : ProcDentry) (h : findDentry k l = some e) : e ∈ l ∧ e.dentryId = k := by
  induction l <;> first | grind [findDentry] | grind (splits := 20) [findDentry, Option.isSome]
theorem findDentry_none (k : Nat) (l : List ProcDentry) (h : findDentry k l = none) : ∀ e ∈ l, e.dentryId ≠ k := by
  induction l <;> first | grind [findDentry] | grind (splits := 20) [findDentry, Option.isSome]
theorem findDentry_isNone (k : Nat) (l : List ProcDentry) (h : (findDentry k l).isSome = false) : findDentry k l = none := by
  induction l <;> first | grind [findDentry, Option.isSome] | grind (splits := 20) [findDentry, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateTask_len_le (pid : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) : (updateTask pid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem updateTask_len_eq (pid : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) : (updateTask pid fn l).length = l.length := by
  induction l <;> first | grind [updateTask] | grind (splits := 20) [updateTask, Option.isSome]
theorem updateDentry_len_le (did : Nat) (fn : ProcDentry → ProcDentry) (l : List ProcDentry) : (updateDentry did fn l).length ≤ l.length := by
  induction l <;> first | grind [updateDentry] | grind (splits := 20) [updateDentry, Option.isSome]
theorem updateDentry_len_eq (did : Nat) (fn : ProcDentry → ProcDentry) (l : List ProcDentry) : (updateDentry did fn l).length = l.length := by
  induction l <;> first | grind [updateDentry] | grind (splits := 20) [updateDentry, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findTask_gs (pid : Nat) (l : List ProcTask) (x : ProcTask) (h : findTask pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findTask_gn (pid : Nat) (l : List ProcTask) (h : findTask pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [findTask] | grind (splits := 20) [findTask, Option.isSome]
theorem findDentry_gs (did : Nat) (l : List ProcDentry) (x : ProcDentry) (h : findDentry did l = some x) : x ∈ l ∧ (x.dentryId == did) := by
  induction l <;> first | grind [findDentry] | grind (splits := 20) [findDentry, Option.isSome]
theorem findDentry_gn (did : Nat) (l : List ProcDentry) (h : findDentry did l = none) : ∀ x ∈ l, ¬(x.dentryId == did) := by
  induction l <;> first | grind [findDentry] | grind (splits := 20) [findDentry, Option.isSome]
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
theorem NoDupNat_pid_ap_id (a : ProcTask) (l : List ProcTask) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateTask_pid_s_hh (pid : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (hf_fn : ∀ x, (fn x).pid = x.pid) : ((updateTask pid fn l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih =>
    simp only [updateTask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_updateTask_id (pid : Nat) (fn : ProcTask → ProcTask) (l : List ProcTask) (hf_fn : ∀ x, (fn x).pid = x.pid) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((updateTask pid fn l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateTask_pid_s_hh pid fn l hf_fn)
theorem NoDupNat_dentryId_ap_id (a : ProcDentry) (l : List ProcDentry) (h : NoDupNat (l.map (·.dentryId))) (h2 : ∀ x ∈ l, x.dentryId ≠ a.dentryId) : NoDupNat ((l ++ [a]).map (·.dentryId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateDentry_dentryId_s_hh (did : Nat) (fn : ProcDentry → ProcDentry) (l : List ProcDentry) (hf_fn : ∀ x, (fn x).dentryId = x.dentryId) : ((updateDentry did fn l).map (·.dentryId)).Sublist (l.map (·.dentryId)) := by
  induction l with
  | nil => simp [updateDentry]
  | cons a0 t ih =>
    simp only [updateDentry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_dentryId_updateDentry_id (did : Nat) (fn : ProcDentry → ProcDentry) (l : List ProcDentry) (hf_fn : ∀ x, (fn x).dentryId = x.dentryId) (h : NoDupNat (l.map (·.dentryId))) : NoDupNat ((updateDentry did fn l).map (·.dentryId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateDentry_dentryId_s_hh did fn l hf_fn)
theorem updateDentry_pid_s_hh (did : Nat) (fn : ProcDentry → ProcDentry) (l : List ProcDentry) (hf_fn : ∀ x, (fn x).pid = x.pid) : ((updateDentry did fn l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updateDentry]
  | cons a0 t ih =>
    simp only [updateDentry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_updateDentry_id (did : Nat) (fn : ProcDentry → ProcDentry) (l : List ProcDentry) (hf_fn : ∀ x, (fn x).pid = x.pid) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((updateDentry did fn l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateDentry_pid_s_hh did fn l hf_fn)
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
theorem NoDupNat_ProcTask_pid_uq_hh (l : List ProcTask) (hn : NoDupNat (l.map (·.pid))) (x y : ProcTask) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_ProcTask_pid_ax_hh (l : List ProcTask) (a : ProcTask) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_ProcDentry_dentryId_uq_hh (l : List ProcDentry) (hn : NoDupNat (l.map (·.dentryId))) (x y : ProcDentry) (hx : x ∈ l) (hy : y ∈ l) (e : x.dentryId = y.dentryId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_ProcDentry_dentryId_ax_hh (l : List ProcDentry) (a : ProcDentry) (hn : NoDupNat (l.map (·.dentryId))) (h : ∀ y ∈ l, y.dentryId ≠ a.dentryId) : NoDupNat ((l ++ [a]).map (·.dentryId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_ProcDentry_pid_uq_hh (l : List ProcDentry) (hn : NoDupNat (l.map (·.pid))) (x y : ProcDentry) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_ProcDentry_pid_ax_hh (l : List ProcDentry) (a : ProcDentry) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateTask_yw (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (x : ProcTask) (h : x ∈ updateTask pid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => simp only [updateTask] at h; grind
theorem updateTask_yz_hh (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (h : ∀ y ∈ l, y.pid ≠ pid0) : updateTask pid0 fn0 l = l := by
  induction l with
  | nil => simp [updateTask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateTask, *]
theorem updateTask_pid_yk_hh (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : ProcTask) (h : x ∈ updateTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateTask] at h
  | cons a0 t ih => have hz := updateTask_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateTask] at h; grind
theorem updateTask_findTask_fs (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (hf : ∀ y, (fn0 y).pid = y.pid) : findTask pid0 (updateTask pid0 fn0 l) = (findTask pid0 l).map fn0 := by
  induction l with
  | nil => simp [updateTask, findTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [updateTask, findTask, c, hf, ih]
theorem updateTask_findTask_fo (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (j : Nat) (hf : ∀ y, (fn0 y).pid = y.pid) (hj : j ≠ pid0) : findTask j (updateTask pid0 fn0 l) = findTask j l := by
  induction l with
  | nil => simp [updateTask, findTask]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [updateTask, findTask, c, c2, hf, ih]; done) | (simp [updateTask, findTask, c, c2, hf, ih] <;> simp_all; done) | grind [updateTask, findTask]
theorem updateTask_NoDupNat_yi_hh (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (y : ProcTask) (hn : NoDupNat (l.map (·.pid))) (h : y ∈ l) : (y ∈ updateTask pid0 fn0 l ∧ y.pid ≠ pid0) ∨ (fn0 y ∈ updateTask pid0 fn0 l ∧ y.pid = pid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateTask_yz_hh pid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pid = pid0
      · exact Or.inr ⟨by simp [updateTask, c], c⟩
      · exact Or.inl ⟨by simp [updateTask, c], c⟩
    · by_cases c : a0.pid = pid0
      · have e : y.pid ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateTask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateTask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateTask, c, q.1], q.2⟩
grind_pattern updateTask_NoDupNat_yi_hh => updateTask pid0 fn0 l, y ∈ l
theorem updateTask_NoDupNat_ye_hh (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (e x : ProcTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ updateTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateTask_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_ProcTask_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateTask_NoDupNat_ye_hh => x ∈ updateTask pid0 fn0 l, e ∈ l
theorem updateTask_NoDupNat_yk (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (hf : ∀ y, (fn0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (x : ProcTask) (h : x ∈ updateTask pid0 fn0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateTask_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem updateDentry_yw (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (x : ProcDentry) (h : x ∈ updateDentry did0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.dentryId = did0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateDentry] at h
  | cons a0 t ih => simp only [updateDentry] at h; grind
theorem updateDentry_yz_hh (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (h : ∀ y ∈ l, y.dentryId ≠ did0) : updateDentry did0 fn0 l = l := by
  induction l with
  | nil => simp [updateDentry]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateDentry, *]
theorem updateDentry_dentryId_yk_hh (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (hf : ∀ y, (fn0 y).dentryId = y.dentryId) (hn : (l.map (·.dentryId)).Nodup) (x : ProcDentry) (h : x ∈ updateDentry did0 fn0 l) : (x ∈ l ∧ x.dentryId ≠ did0) ∨ ∃ y ∈ l, y.dentryId = did0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateDentry] at h
  | cons a0 t ih => have hz := updateDentry_yz_hh did0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateDentry] at h; grind
theorem updateDentry_findDentry_fs (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (hf : ∀ y, (fn0 y).dentryId = y.dentryId) : findDentry did0 (updateDentry did0 fn0 l) = (findDentry did0 l).map fn0 := by
  induction l with
  | nil => simp [updateDentry, findDentry]
  | cons a0 t ih => by_cases c : a0.dentryId = did0 <;> simp [updateDentry, findDentry, c, hf, ih]
theorem updateDentry_findDentry_fo (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (j : Nat) (hf : ∀ y, (fn0 y).dentryId = y.dentryId) (hj : j ≠ did0) : findDentry j (updateDentry did0 fn0 l) = findDentry j l := by
  induction l with
  | nil => simp [updateDentry, findDentry]
  | cons a0 t ih => by_cases c : a0.dentryId = did0 <;> by_cases c2 : a0.dentryId = j <;> first | (simp [updateDentry, findDentry, c, c2, hf, ih]; done) | (simp [updateDentry, findDentry, c, c2, hf, ih] <;> simp_all; done) | grind [updateDentry, findDentry]
theorem updateDentry_NoDupNat_yi_hh (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (y : ProcDentry) (hn : NoDupNat (l.map (·.dentryId))) (h : y ∈ l) : (y ∈ updateDentry did0 fn0 l ∧ y.dentryId ≠ did0) ∨ (fn0 y ∈ updateDentry did0 fn0 l ∧ y.dentryId = did0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateDentry_yz_hh did0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.dentryId = did0
      · exact Or.inr ⟨by simp [updateDentry, c], c⟩
      · exact Or.inl ⟨by simp [updateDentry, c], c⟩
    · by_cases c : a0.dentryId = did0
      · have e : y.dentryId ≠ did0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateDentry, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateDentry, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateDentry, c, q.1], q.2⟩
grind_pattern updateDentry_NoDupNat_yi_hh => updateDentry did0 fn0 l, y ∈ l
theorem updateDentry_NoDupNat_ye_hh (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (e x : ProcDentry) (hf : ∀ y, (fn0 y).dentryId = y.dentryId) (hn : NoDupNat (l.map (·.dentryId))) (hm : e ∈ l) (hk : e.dentryId = did0) (h : x ∈ updateDentry did0 fn0 l) : (x ∈ l ∧ x.dentryId ≠ did0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateDentry_dentryId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_ProcDentry_dentryId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateDentry_NoDupNat_ye_hh => x ∈ updateDentry did0 fn0 l, e ∈ l
theorem updateDentry_NoDupNat_yk (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (hf : ∀ y, (fn0 y).dentryId = y.dentryId) (hn : NoDupNat (l.map (·.dentryId))) (x : ProcDentry) (h : x ∈ updateDentry did0 fn0 l) : (x ∈ l ∧ x.dentryId ≠ did0) ∨ ∃ y ∈ l, y.dentryId = did0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateDentry_dentryId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findTask_pk_hh (pid0 : Nat) (l : List ProcTask) (e : ProcTask) (h : findTask pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
grind_pattern findTask_pk_hh => findTask pid0 l, some e
theorem findTask_pk (pid0 : Nat) (l : List ProcTask) (e : ProcTask) (h : findTask pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findTask] at h
  | cons a0 t ih => first | grind [findTask] | (simp only [findTask] at h; (repeat' split at h) <;> grind)
theorem findDentry_pk_hh (did0 : Nat) (l : List ProcDentry) (e : ProcDentry) (h : findDentry did0 l = some e) : e ∈ l ∧ (e.dentryId == did0) := by
  induction l generalizing e with
  | nil => simp [findDentry] at h
  | cons a0 t ih => first | grind [findDentry] | (simp only [findDentry] at h; (repeat' split at h) <;> grind)
grind_pattern findDentry_pk_hh => findDentry did0 l, some e
theorem findDentry_pk (did0 : Nat) (l : List ProcDentry) (e : ProcDentry) (h : findDentry did0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findDentry] at h
  | cons a0 t ih => first | grind [findDentry] | (simp only [findDentry] at h; (repeat' split at h) <;> grind)
theorem updateTask_mp_hh (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) : updateTask pid0 fn0 l = l.map (fun y => (if y.pid == pid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateTask, List.map_cons, ih]
theorem updateTask_mp_e_hh (pid0 : Nat) (fn0 : ProcTask → ProcTask) (l : List ProcTask) (x : ProcTask) (h : x ∈ updateTask pid0 fn0 l) : ∃ y ∈ l, x = (if y.pid == pid0 then fn0 y else y) := by
  rw [updateTask_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateTask_mp_e_hh => x ∈ updateTask pid0 fn0 l
theorem updateDentry_mp_hh (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) : updateDentry did0 fn0 l = l.map (fun y => (if y.dentryId == did0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateDentry, List.map_cons, ih]
theorem updateDentry_mp_e_hh (did0 : Nat) (fn0 : ProcDentry → ProcDentry) (l : List ProcDentry) (x : ProcDentry) (h : x ∈ updateDentry did0 fn0 l) : ∃ y ∈ l, x = (if y.dentryId == did0 then fn0 y else y) := by
  rw [updateDentry_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateDentry_mp_e_hh => x ∈ updateDentry did0 fn0 l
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
def cn (g : ProcTask → Nat) : List ProcTask → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : ProcTask → Nat) (l : List ProcTask) (x : ProcTask) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : ProcTask → ProcTask) (l : List ProcTask) (h : i ∉ l.map (·.pid)) : updateTask i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateTask]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : ProcTask → ProcTask) (l : List ProcTask) (p : ProcTask) (h : findTask i l = some p) (n : NoDupNat (l.map (·.pid))) (hk : (f p).pid = p.pid) : (p ∈ l ∧ p.pid = i) ∧ (updateTask i f l).map (·.pid) = l.map (·.pid) ∧ (∀ x ∈ updateTask i f l, x = f p ∨ (x ∈ l ∧ x.pid ≠ i)) ∧ (∀ g : ProcTask → Nat, cn g (updateTask i f l) + g p = cn g l + g (f p)) ∧ findTask i (updateTask i f l) = some (f p) ∧ f p ∈ updateTask i f l ∧ ∀ y ∈ l, y.pid ≠ i → y ∈ updateTask i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findTask] at h; simp only [updateTask]; split at h
    · rename_i z; cases h; have z' : p.pid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findTask]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.pid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findTask]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List ProcTask) (h : findTask i l = none) : ∀ r ∈ l, r.pid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findTask] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List ProcTask) (h : findTask i l = none) : i ∉ l.map (·.pid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
def dn (g : ProcDentry → Nat) : List ProcDentry → Nat | [] => 0 | b :: r => g b + dn g r
theorem da (g : ProcDentry → Nat) (l : List ProcDentry) (x : ProcDentry) : dn g (l ++ [x]) = dn g l + g x := by
  induction l with
  | nil => simp [dn]
  | cons a t ih => simp only [List.cons_append, dn, ih]; omega
theorem uu (i : Nat) (f : ProcDentry → ProcDentry) (l : List ProcDentry) (h : i ∉ l.map (·.dentryId)) : updateDentry i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateDentry]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem kv (i : Nat) (f : ProcDentry → ProcDentry) (l : List ProcDentry) (p : ProcDentry) (h : findDentry i l = some p) (n : NoDupNat (l.map (·.dentryId))) (hk : (f p).dentryId = p.dentryId) : (p ∈ l ∧ p.dentryId = i) ∧ (updateDentry i f l).map (·.dentryId) = l.map (·.dentryId) ∧ (∀ x ∈ updateDentry i f l, x = f p ∨ (x ∈ l ∧ x.dentryId ≠ i)) ∧ (∀ g : ProcDentry → Nat, dn g (updateDentry i f l) + g p = dn g l + g (f p)) ∧ findDentry i (updateDentry i f l) = some (f p) ∧ f p ∈ updateDentry i f l ∧ ∀ y ∈ l, y.dentryId ≠ i → y ∈ updateDentry i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findDentry] at h; simp only [updateDentry]; split at h
    · rename_i z; cases h; have z' : p.dentryId = i := by simpa using z
      rw [if_pos z, uu i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [dn]; omega, by simp only [findDentry]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.dentryId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [dn]; omega, by simp only [findDentry]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem tu (s : ProcState) (h : ValidProc s) (i : Nat) (t : ProcTask) (e : findTask i s.tasks = some t) (f : ProcTask → ProcTask) (hk : (f t).pid = t.pid) (N : Nat) (n : s.nextGen ≤ N) (g : (f t).generation < N) (g2 : t.generation ≤ (f t).generation) (a b c d : Nat) : ValidProc ⟨updateTask i f s.tasks, s.dentries, s.nextDentryId, N, a, b, c, d⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ t e h1 hk
  refine ⟨by dsimp only; rw [a2]; exact h1, h2, fun x m => ?_, fun x m => ?_⟩
  · rcases a3 x m with q | q
    · rw [q]; exact g
    · exact Nat.lt_of_lt_of_le (h3 x q.1) n
  · obtain ⟨p1, p2, y, y1, y2, y3⟩ := h4 x m; refine ⟨p1, Nat.lt_of_lt_of_le p2 n, ?_⟩; by_cases z : y.pid = i
    · have q : y = t := by
        have u := ku i id _ t e h1 rfl
        have L : ∀ l : List ProcTask, NoDupNat (l.map (·.pid)) → ∀ a ∈ l, ∀ b ∈ l, a.pid = b.pid → a = b := fun l => by
          induction l with
          | nil => intro _ a m; cases m
          | cons c r ih =>
            intro n a ma b mb q; rcases List.mem_cons.1 ma with ma | ma <;> rcases List.mem_cons.1 mb with mb | mb
            · rw [ma, mb]
            · exact absurd (List.mem_map.2 ⟨b, mb, by rw [← q, ma]⟩) n.1
            · exact absurd (List.mem_map.2 ⟨a, ma, by rw [q, mb]⟩) n.1
            · exact ih n.2 a ma b mb q
        exact L _ h1 y y1 t a1 (z.trans a0.symm)
      exact ⟨_, a6, by rw [hk, ← q]; exact y2, Nat.le_trans (by rw [← q]; exact y3) g2⟩
    · exact ⟨y, a7 y y1 z, y2, y3⟩
theorem du (s : ProcState) (h : ValidProc s) (i : Nat) (t : ProcDentry) (e : findDentry i s.dentries = some t) (a b c d : Nat) : ValidProc ⟨s.tasks, updateDentry i (fun x => { x with valid := false }) s.dentries, s.nextDentryId, s.nextGen, a, b, c, d⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := kv i (fun x => { x with valid := false }) _ t e h2 rfl
  exact ⟨h1, by dsimp only; rw [a2]; exact h2, h3, fun x m => (a3 x m).elim (fun q => by rw [q]; exact h4 t a1) fun q => h4 x q.1⟩
theorem step_ok (s : ProcState) (o : ProcOp) (h : ValidProc s) : ValidProc (stepProc s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  cases o with
  | spawnTask i u g d c =>
    simp only [stepProc]; split
    · rename_i e; refine ⟨by dsimp only; rw [List.map_append]; exact na _ _ h1 (gk _ _ e), h2, fun x m => ?_, fun x m => ?_⟩
      · rcases List.mem_append.1 m with m | m
        · exact Nat.lt_succ_of_lt (h3 x m)
        · rw [List.mem_singleton.1 m]; exact Nat.lt_succ_self _
      · obtain ⟨p1, p2, y, y1, y2⟩ := h4 x m; exact ⟨p1, Nat.lt_succ_of_lt p2, y, List.mem_append_left _ y1, y2⟩
    · rename_i t e; split
      · exact h
      · have m := (ku i id _ t e h1 rfl).1; exact tu s h i t e _ (by exact m.2.symm) _ (Nat.le_succ _) (by exact Nat.lt_succ_self _) (by exact Nat.le_of_lt (h3 t m.1)) _ _ _ _
  | exitTask i =>
    simp only [stepProc]; split
    · rename_i t e; split
      · exact h
      · have m := (ku i id _ t e h1 rfl).1; exact tu s h i t e _ (by rfl) _ (Nat.le_refl _) (by exact h3 t m.1) (by exact Nat.le_refl _) _ _ _ _
    · exact h
  | setDumpable i d =>
    simp only [stepProc]; split
    · rename_i t e; split
      · exact h
      · have m := (ku i id _ t e h1 rfl).1; exact tu s h i t e _ (by rfl) _ (Nat.le_refl _) (by exact h3 t m.1) (by exact Nat.le_refl _) _ _ _ _
    · exact h
  | lookupProc i =>
    simp only [stepProc]; split
    · rename_i t e; split
      · exact h
      · have m := (ku i id _ t e h1 rfl).1
        refine ⟨h1, by dsimp only; rw [List.map_append]; exact na _ _ h2 (fun m => by obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (h4 x m).1; dsimp only at q; omega), h3, fun x n => ?_⟩
        rcases List.mem_append.1 n with n | n
        · have := h4 x n; exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩
        · rw [List.mem_singleton.1 n]; exact ⟨Nat.lt_succ_self _, h3 t m.1, t, m.1, m.2, Nat.le_refl _⟩
    · exact h
  | openViaDentry c i =>
    simp only [stepProc]; split
    · rename_i t d e1 e2; split
      · exact h
      · split
        · exact du s h i d e2 _ _ _ _
        · split
          · exact du s h i d e2 _ _ _ _
          · split <;> exact h
    · exact h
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
--nohint dn
--nohint da
--nohint uu
--nohint kv
--nohint tu
--nohint du



theorem run_ok (ops : List ProcOp) : ∀ s, ValidProc s → ValidProc (runProc s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidProc (initProc ) := by
  first | (simp [ValidProc, initProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done) | grind [ValidProc, initProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk] | (simp [ValidProc, initProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; omega)
theorem reach_ok  (ops : List ProcOp) : ValidProc (runProc (initProc ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runProc (initProc ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidProc, initProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done) | grind [ValidProc, initProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk] | (simp [ValidProc, initProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; omega))
  · (simp_all [NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, initProc, stepProc, runProc, ValidProc, procWitness, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done)
  · (simp_all [NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, initProc, stepProc, runProc, ValidProc, procWitness, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done)
  · (simp_all [NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, initProc, stepProc, runProc, ValidProc, procWitness, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done)
  · (simp_all [NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, initProc, stepProc, runProc, ValidProc, procWitness, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done)
  · (simp_all [NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, initProc, stepProc, runProc, ValidProc, procWitness, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done)
  · (simp_all [NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, initProc, stepProc, runProc, ValidProc, procWitness, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]; done)
  · grind [ValidProc, stepProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]
  · grind [ValidProc, stepProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]
  · grind [ValidProc, stepProc, NoDupNat, findTask, updateTask, findDentry, updateDentry, ptraceMayAccess, findTask_mem, findTask_none, findTask_isNone, findDentry_mem, findDentry_none, findDentry_isNone, NoDupNat_append, updateTask_len_le, updateTask_len_eq, updateDentry_len_le, updateDentry_len_eq, NoDupNat_app, NoDupNat_cat, findTask_gs, findTask_gn, findDentry_gs, findDentry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_updateTask_id, NoDupNat_dentryId_ap_id, NoDupNat_dentryId_updateDentry_id, NoDupNat_pid_updateDentry_id, updateTask_yw, updateTask_findTask_fs, updateTask_findTask_fo, updateTask_NoDupNat_yk, updateDentry_yw, updateDentry_findDentry_fs, updateDentry_findDentry_fo, updateDentry_NoDupNat_yk, findTask_pk, findDentry_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
