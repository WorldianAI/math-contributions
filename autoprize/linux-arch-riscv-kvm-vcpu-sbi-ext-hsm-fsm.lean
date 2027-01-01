/-
  AutoPrize (autoprize.org), problem linux-arch-riscv-kvm-vcpu-sbi-ext-hsm-fsm
  Accepted 2026-12-31, proof id 60138, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findHart_mem (k : Nat) (l : List VcpuHart) (e : VcpuHart) (h : findHart k l = some e) : e ∈ l ∧ e.hartId = k := by
  induction l <;> first | grind [findHart] | grind (splits := 20) [findHart, Option.isSome]
theorem findHart_none (k : Nat) (l : List VcpuHart) (h : findHart k l = none) : ∀ e ∈ l, e.hartId ≠ k := by
  induction l <;> first | grind [findHart] | grind (splits := 20) [findHart, Option.isSome]
theorem findHart_isNone (k : Nat) (l : List VcpuHart) (h : (findHart k l).isSome = false) : findHart k l = none := by
  induction l <;> first | grind [findHart, Option.isSome] | grind (splits := 20) [findHart, Option.isSome, Option.isSome]
theorem updateHart_mem (k : Nat) (fn : VcpuHart → VcpuHart) (l : List VcpuHart) (x : VcpuHart) (h : x ∈ updateHart k fn l) : x ∈ l ∨ ∃ e, findHart k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findHart, updateHart] | grind (splits := 20) [findHart, updateHart, Option.isSome]
theorem updateHart_same (k : Nat) (fn : VcpuHart → VcpuHart) (l : List VcpuHart) (hf : ∀ e, (fn e).hartId = e.hartId) : findHart k (updateHart k fn l) = (findHart k l).map fn := by
  induction l <;> first | grind [findHart, updateHart] | grind (splits := 20) [findHart, updateHart, Option.isSome]
theorem updateHart_other (k j : Nat) (fn : VcpuHart → VcpuHart) (l : List VcpuHart) (hf : ∀ e, (fn e).hartId = e.hartId) (h : j ≠ k) : findHart j (updateHart k fn l) = findHart j l := by
  induction l <;> first | grind [findHart, updateHart] | grind (splits := 20) [findHart, updateHart, Option.isSome]
theorem updateHart_length (k : Nat) (fn : VcpuHart → VcpuHart) (l : List VcpuHart) : (updateHart k fn l).length = l.length := by
  induction l <;> first | grind [updateHart] | grind (splits := 20) [updateHart, Option.isSome]
theorem findHart_gs (hid : Nat) (l : List VcpuHart) (x : VcpuHart) (h : findHart hid l = some x) : x ∈ l ∧ (x.hartId == hid) := by
  induction l <;> first | grind [findHart] | grind (splits := 20) [findHart, Option.isSome]
theorem findHart_gn (hid : Nat) (l : List VcpuHart) (h : findHart hid l = none) : ∀ x ∈ l, ¬(x.hartId == hid) := by
  induction l <;> first | grind [findHart] | grind (splits := 20) [findHart, Option.isSome]
theorem noDupHarts_n_hh (l : List VcpuHart) : (noDupHarts l) ↔ (l.map (·.hartId)).Nodup := by
  induction l with
  | nil => simp [noDupHarts]
  | cons a0 t ih => simp only [noDupHarts, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupHarts_ap_id (a : VcpuHart) (l : List VcpuHart) (h : noDupHarts l) (h2 : ∀ x ∈ l, x.hartId ≠ a.hartId) : noDupHarts (l ++ [a]) := by
  rw [noDupHarts_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateHart_hartId_s_hh (hid : Nat) (f : VcpuHart → VcpuHart) (l : List VcpuHart) (hf_f : ∀ x, (f x).hartId = x.hartId) : ((updateHart hid f l).map (·.hartId)).Sublist (l.map (·.hartId)) := by
  induction l with
  | nil => simp [updateHart]
  | cons a0 t ih =>
    simp only [updateHart, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupHarts_updateHart_id (hid : Nat) (f : VcpuHart → VcpuHart) (l : List VcpuHart) (hf_f : ∀ x, (f x).hartId = x.hartId) (h : noDupHarts l) : noDupHarts (updateHart hid f l) := by
  rw [noDupHarts_n_hh] at h ⊢; exact h.sublist (updateHart_hartId_s_hh hid f l hf_f)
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
theorem noDupHarts_VcpuHart_hartId_uq_hh (l : List VcpuHart) (hn : noDupHarts l) (x y : VcpuHart) (hx : x ∈ l) (hy : y ∈ l) (e : x.hartId = y.hartId) : x = y := by
  rw [noDupHarts_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateHart_yw (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (x : VcpuHart) (h : x ∈ updateHart hid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.hartId = hid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateHart] at h
  | cons a0 t ih => simp only [updateHart] at h; grind
theorem updateHart_yz_hh (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (h : ∀ y ∈ l, y.hartId ≠ hid0) : updateHart hid0 f0 l = l := by
  induction l with
  | nil => simp [updateHart]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateHart, *]
theorem updateHart_hartId_yk_hh (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (hf : ∀ y, (f0 y).hartId = y.hartId) (hn : (l.map (·.hartId)).Nodup) (x : VcpuHart) (h : x ∈ updateHart hid0 f0 l) : (x ∈ l ∧ x.hartId ≠ hid0) ∨ ∃ y ∈ l, y.hartId = hid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateHart] at h
  | cons a0 t ih => have hz := updateHart_yz_hh hid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateHart] at h; grind
theorem updateHart_findHart_fs (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (hf : ∀ y, (f0 y).hartId = y.hartId) : findHart hid0 (updateHart hid0 f0 l) = (findHart hid0 l).map f0 := by
  induction l with
  | nil => simp [updateHart, findHart]
  | cons a0 t ih => by_cases c : a0.hartId = hid0 <;> simp [updateHart, findHart, c, hf, ih]
theorem updateHart_findHart_fo (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (j : Nat) (hf : ∀ y, (f0 y).hartId = y.hartId) (hj : j ≠ hid0) : findHart j (updateHart hid0 f0 l) = findHart j l := by
  induction l with
  | nil => simp [updateHart, findHart]
  | cons a0 t ih => by_cases c : a0.hartId = hid0 <;> by_cases c2 : a0.hartId = j <;> first | (simp [updateHart, findHart, c, c2, hf, ih]; done) | (simp [updateHart, findHart, c, c2, hf, ih] <;> simp_all; done) | grind [updateHart, findHart]
theorem updateHart_noDupHarts_yi_hh (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (y : VcpuHart) (hn : noDupHarts l) (h : y ∈ l) : (y ∈ updateHart hid0 f0 l ∧ y.hartId ≠ hid0) ∨ (f0 y ∈ updateHart hid0 f0 l ∧ y.hartId = hid0) := by
  rw [noDupHarts_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateHart_yz_hh hid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.hartId = hid0
      · exact Or.inr ⟨by simp [updateHart, c], c⟩
      · exact Or.inl ⟨by simp [updateHart, c], c⟩
    · by_cases c : a0.hartId = hid0
      · have e : y.hartId ≠ hid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateHart, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateHart, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateHart, c, q.1], q.2⟩
grind_pattern updateHart_noDupHarts_yi_hh => updateHart hid0 f0 l, y ∈ l
theorem updateHart_noDupHarts_ye_hh (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (e x : VcpuHart) (hf : ∀ y, (f0 y).hartId = y.hartId) (hn : noDupHarts l) (hm : e ∈ l) (hk : e.hartId = hid0) (h : x ∈ updateHart hid0 f0 l) : (x ∈ l ∧ x.hartId ≠ hid0) ∨ x = f0 e := by
  have q := hn; rw [noDupHarts_n_hh] at q
  rcases updateHart_hartId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupHarts_VcpuHart_hartId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateHart_noDupHarts_ye_hh => x ∈ updateHart hid0 f0 l, e ∈ l
theorem updateHart_noDupHarts_yk (hid0 : Nat) (f0 : VcpuHart → VcpuHart) (l : List VcpuHart) (hf : ∀ y, (f0 y).hartId = y.hartId) (hn : noDupHarts l) (x : VcpuHart) (h : x ∈ updateHart hid0 f0 l) : (x ∈ l ∧ x.hartId ≠ hid0) ∨ ∃ y ∈ l, y.hartId = hid0 ∧ x = f0 y := by
  rw [noDupHarts_n_hh] at hn; exact updateHart_hartId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findHart_pk_hh (hid0 : Nat) (l : List VcpuHart) (e : VcpuHart) (h : findHart hid0 l = some e) : e ∈ l ∧ (e.hartId == hid0) := by
  induction l generalizing e with
  | nil => simp [findHart] at h
  | cons a0 t ih => first | grind [findHart] | (simp only [findHart] at h; (repeat' split at h) <;> grind)
grind_pattern findHart_pk_hh => findHart hid0 l, some e
theorem findHart_pk (hid0 : Nat) (l : List VcpuHart) (e : VcpuHart) (h : findHart hid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findHart] at h
  | cons a0 t ih => first | grind [findHart] | (simp only [findHart] at h; (repeat' split at h) <;> grind)
--auto
theorem foz (j k : Nat) (f : VcpuHart → VcpuHart) (hf : ∀ x, (f x).hartId = x.hartId) (l : List VcpuHart) (h : j ≠ k) : findHart j (updateHart k f l) = findHart j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updateHart]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.hartId == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findHart, hf, if_neg z]
                   · simp only [findHart, ih]
theorem fqz (k : Nat) (f : VcpuHart → VcpuHart) (hf : ∀ x, (f x).hartId = x.hartId) (l : List VcpuHart) (e : VcpuHart) (h : findHart k l = some e) : findHart k (updateHart k f l) = some (f e) := by
  induction l with
  | nil => simp [findHart] at h
  | cons a t ih => simp only [findHart] at h; simp only [updateHart]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findHart, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findHart, if_neg c]; exact ih h
--nohint foz
--nohint fqz


set_option maxHeartbeats 0 in
theorem step_ok (s : KvmSbiState) (op : SbiOp) (h : ValidKvmSbi s) : ValidKvmSbi (stepKvmSbi s op) := by
  simp only [ValidKvmSbi] at h
  cases op <;> (try simp only [stepKvmSbi]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKvmSbi]); (repeat' apply And.intro)))
  · grind []
  · grind [noDupHarts, noDupHarts_ap_id]
  · grind []
  · grind []
  · grind [noDupHarts, noDupHarts_ap_id]
  · grind []
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, noDupHarts_ap_id, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, noDupHarts_ap_id, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [findHart, updateHart, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [findHart, updateHart, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [findHart, updateHart, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [findHart, updateHart, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, findHart_pk]
  · grind [findHart, findHart_mem, findHart_none, findHart_isNone, findHart_gs, findHart_gn, findHart_pk]
  · grind [findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [findHart, updateHart, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, findHart_pk]
theorem run_ok (ops : List SbiOp) : ∀ s, ValidKvmSbi s → ValidKvmSbi (runKvmSbi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidKvmSbi (initKvmSbi ) := by
  first | (simp [ValidKvmSbi, initKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done) | grind [ValidKvmSbi, initKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk] | (simp [ValidKvmSbi, initKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; omega)
theorem reach_ok  (ops : List SbiOp) : ValidKvmSbi (runKvmSbi (initKvmSbi ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runKvmSbi (initKvmSbi ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKvmSbi, initKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done) | grind [ValidKvmSbi, initKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk] | (simp [ValidKvmSbi, initKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; omega))
  · (simp_all [findHart, updateHart, noDupHarts, initKvmSbi, stepKvmSbi, runKvmSbi, ValidKvmSbi, kvmSbiWitnessTrace, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done)
  · (simp_all [findHart, updateHart, noDupHarts, initKvmSbi, stepKvmSbi, runKvmSbi, ValidKvmSbi, kvmSbiWitnessTrace, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done)
  · (simp_all [findHart, updateHart, noDupHarts, initKvmSbi, stepKvmSbi, runKvmSbi, ValidKvmSbi, kvmSbiWitnessTrace, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done)
  · (simp_all [findHart, updateHart, noDupHarts, initKvmSbi, stepKvmSbi, runKvmSbi, ValidKvmSbi, kvmSbiWitnessTrace, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done)
  · (simp_all [findHart, updateHart, noDupHarts, initKvmSbi, stepKvmSbi, runKvmSbi, ValidKvmSbi, kvmSbiWitnessTrace, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done)
  · (simp_all [findHart, updateHart, noDupHarts, initKvmSbi, stepKvmSbi, runKvmSbi, ValidKvmSbi, kvmSbiWitnessTrace, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]; done)
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · rename_i s k v ad h h1 h2 h3 h4
    have a := fqz k (fun x => { x with state := .startPending, startAddr := ad }) (by intro _; rfl) _ _ h2
    have b := fqz k (fun x => { x with state := .started }) (by intro _; rfl) _ _ a
    have c := fqz k (fun x => { x with state := .suspended }) (by intro _; rfl) _ _ b
    have z : ¬ ad = 0 := by omega
    refine ⟨({ hartId := v.hartId, state := .suspended, startAddr := ad } : VcpuHart), ?_, rfl⟩
    have e1 : (stepKvmSbi s (.hsmHartStart k ad)).harts = updateHart k (fun x => { x with state := .startPending, startAddr := ad }) s.harts ∧ (stepKvmSbi s (.hsmHartStart k ad)).enabledExts = s.enabledExts := by
      simp only [stepKvmSbi, h1, h2, h3]; simp [z]
    generalize stepKvmSbi s (.hsmHartStart k ad) = s1 at e1 ⊢
    rw [← e1.1] at a b c
    have e2 : (stepKvmSbi s1 (.hsmCompleteStart k)).harts = updateHart k (fun x => { x with state := .started }) s1.harts ∧ (stepKvmSbi s1 (.hsmCompleteStart k)).enabledExts = s1.enabledExts := by
      simp only [stepKvmSbi, a]; simp
    generalize stepKvmSbi s1 (.hsmCompleteStart k) = s2 at e2 ⊢
    rw [← e2.1] at b c
    have h1 : s2.enabledExts.contains SbiExt.hsm = true := by rw [e2.2, e1.2]; exact h1
    simp only [stepKvmSbi, h1, b]; simp; exact c
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · grind [ValidKvmSbi, stepKvmSbi, findHart, updateHart, noDupHarts, findHart_mem, findHart_none, findHart_isNone, updateHart_mem, updateHart_same, updateHart_other, updateHart_length, findHart_gs, findHart_gn, noDupHarts_ap_id, noDupHarts_updateHart_id, updateHart_yw, updateHart_findHart_fs, updateHart_findHart_fo, updateHart_noDupHarts_yk, findHart_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
