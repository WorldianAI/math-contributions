/-
  AutoPrize (autoprize.org), problem linux-rcu-srcutree-flip-parity-gp
  Accepted 2026-12-31, proof id 60071, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem bumpCpuLock_len_le (cpu slot : Nat) (l : List CpuCounters) : (bumpCpuLock cpu slot l).length ≤ l.length := by
  induction l <;> first | grind [bumpCpuLock] | grind (splits := 20) [bumpCpuLock, Option.isSome]
theorem bumpCpuLock_len_eq (cpu slot : Nat) (l : List CpuCounters) : (bumpCpuLock cpu slot l).length = l.length := by
  induction l <;> first | grind [bumpCpuLock] | grind (splits := 20) [bumpCpuLock, Option.isSome]
theorem bumpCpuUnlock_len_le (cpu slot : Nat) (l : List CpuCounters) : (bumpCpuUnlock cpu slot l).length ≤ l.length := by
  induction l <;> first | grind [bumpCpuUnlock] | grind (splits := 20) [bumpCpuUnlock, Option.isSome]
theorem bumpCpuUnlock_len_eq (cpu slot : Nat) (l : List CpuCounters) : (bumpCpuUnlock cpu slot l).length = l.length := by
  induction l <;> first | grind [bumpCpuUnlock] | grind (splits := 20) [bumpCpuUnlock, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem sumLock_app_add (slot : Nat) (l m : List CpuCounters) : sumLock slot (l ++ m) = sumLock slot l + sumLock slot m := by
  induction l <;> first | grind [sumLock] | grind (splits := 20) [sumLock, Option.isSome]
theorem sumUnlock_app_add (slot : Nat) (l m : List CpuCounters) : sumUnlock slot (l ++ m) = sumUnlock slot l + sumUnlock slot m := by
  induction l <;> first | grind [sumUnlock] | grind (splits := 20) [sumUnlock, Option.isSome]
theorem countSlot_app_add (slot : Nat) (l m : List SrcuReader) : countSlot slot (l ++ m) = countSlot slot l + countSlot slot m := by
  induction l <;> first | grind [countSlot] | grind (splits := 20) [countSlot, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_cpu_ap_id (a : CpuCounters) (l : List CpuCounters) (h : NoDupNat (l.map (·.cpu))) (h2 : ∀ x ∈ l, x.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem bumpCpuLock_cpu_s_hh (cpu slot : Nat) (l : List CpuCounters) : ((bumpCpuLock cpu slot l).map (·.cpu)).Sublist (l.map (·.cpu)) := by
  induction l with
  | nil => simp [bumpCpuLock]
  | cons a0 t ih =>
    simp only [bumpCpuLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpu_bumpCpuLock_id (cpu slot : Nat) (l : List CpuCounters) (h : NoDupNat (l.map (·.cpu))) : NoDupNat ((bumpCpuLock cpu slot l).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (bumpCpuLock_cpu_s_hh cpu slot l)
theorem bumpCpuUnlock_cpu_s_hh (cpu slot : Nat) (l : List CpuCounters) : ((bumpCpuUnlock cpu slot l).map (·.cpu)).Sublist (l.map (·.cpu)) := by
  induction l with
  | nil => simp [bumpCpuUnlock]
  | cons a0 t ih =>
    simp only [bumpCpuUnlock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_cpu_bumpCpuUnlock_id (cpu slot : Nat) (l : List CpuCounters) (h : NoDupNat (l.map (·.cpu))) : NoDupNat ((bumpCpuUnlock cpu slot l).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (bumpCpuUnlock_cpu_s_hh cpu slot l)
theorem NoDupNat_rid_ap_id (a : SrcuReader) (l : List SrcuReader) (h : NoDupNat (l.map (·.rid))) (h2 : ∀ x ∈ l, x.rid ≠ a.rid) : NoDupNat ((l ++ [a]).map (·.rid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_CpuCounters_cpu_uq_hh (l : List CpuCounters) (hn : NoDupNat (l.map (·.cpu))) (x y : CpuCounters) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpu = y.cpu) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CpuCounters_cpu_ax_hh (l : List CpuCounters) (a : CpuCounters) (hn : NoDupNat (l.map (·.cpu))) (h : ∀ y ∈ l, y.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_SrcuReader_rid_uq_hh (l : List SrcuReader) (hn : NoDupNat (l.map (·.rid))) (x y : SrcuReader) (hx : x ∈ l) (hy : y ∈ l) (e : x.rid = y.rid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SrcuReader_rid_ax_hh (l : List SrcuReader) (a : SrcuReader) (hn : NoDupNat (l.map (·.rid))) (h : ∀ y ∈ l, y.rid ≠ a.rid) : NoDupNat ((l ++ [a]).map (·.rid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_SrcuReader_cpu_uq_hh (l : List SrcuReader) (hn : NoDupNat (l.map (·.cpu))) (x y : SrcuReader) (hx : x ∈ l) (hy : y ∈ l) (e : x.cpu = y.cpu) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SrcuReader_cpu_ax_hh (l : List SrcuReader) (a : SrcuReader) (hn : NoDupNat (l.map (·.cpu))) (h : ∀ y ∈ l, y.cpu ≠ a.cpu) : NoDupNat ((l ++ [a]).map (·.cpu)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem bumpCpuLock_yw (cpu0 slot0 : Nat) (l : List CpuCounters) (x : CpuCounters) (h : x ∈ bumpCpuLock cpu0 slot0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) y := by
  induction l with
  | nil => simp [bumpCpuLock] at h
  | cons a0 t ih => simp only [bumpCpuLock] at h; grind
theorem bumpCpuLock_yz_hh (cpu0 slot0 : Nat) (l : List CpuCounters) (h : ∀ y ∈ l, y.cpu ≠ cpu0) : bumpCpuLock cpu0 slot0 l = l := by
  induction l with
  | nil => simp [bumpCpuLock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [bumpCpuLock, *]
theorem bumpCpuLock_cpu_yk_hh (cpu0 slot0 : Nat) (l : List CpuCounters) (hf : ∀ y, ((fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) y).cpu = y.cpu) (hn : (l.map (·.cpu)).Nodup) (x : CpuCounters) (h : x ∈ bumpCpuLock cpu0 slot0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) y := by
  induction l with
  | nil => simp [bumpCpuLock] at h
  | cons a0 t ih => have hz := bumpCpuLock_yz_hh cpu0 slot0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [bumpCpuLock] at h; grind
theorem sumLock_bumpCpuLock_ym_hh (slot0 : Nat) (cpu0 slot0 : Nat) (l : List CpuCounters) (e : CpuCounters) (hn : (l.map (·.cpu)).Nodup) (hm : e ∈ l) (hk : e.cpu = cpu0) : sumLock slot0 (bumpCpuLock cpu0 slot0 l) + sumLock slot0 [e] = sumLock slot0 l + sumLock slot0 [(fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := bumpCpuLock_yz_hh cpu0 slot0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [bumpCpuLock, sumLock, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cpu = cpu0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [bumpCpuLock, sumLock, c] at *; omega
theorem sumUnlock_bumpCpuLock_ym_hh (slot0 : Nat) (cpu0 slot0 : Nat) (l : List CpuCounters) (e : CpuCounters) (hn : (l.map (·.cpu)).Nodup) (hm : e ∈ l) (hk : e.cpu = cpu0) : sumUnlock slot0 (bumpCpuLock cpu0 slot0 l) + sumUnlock slot0 [e] = sumUnlock slot0 l + sumUnlock slot0 [(fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := bumpCpuLock_yz_hh cpu0 slot0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [bumpCpuLock, sumUnlock, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cpu = cpu0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [bumpCpuLock, sumUnlock, c] at *; omega
theorem bumpCpuLock_NoDupNat_ye_hh (cpu0 slot0 : Nat) (l : List CpuCounters) (e x : CpuCounters) (hf : ∀ y, ((fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (hm : e ∈ l) (hk : e.cpu = cpu0) (h : x ∈ bumpCpuLock cpu0 slot0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases bumpCpuLock_cpu_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CpuCounters_cpu_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern bumpCpuLock_NoDupNat_ye_hh => x ∈ bumpCpuLock cpu0 slot0 l, e ∈ l
theorem bumpCpuLock_NoDupNat_yk (cpu0 slot0 : Nat) (l : List CpuCounters) (hf : ∀ y, ((fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (x : CpuCounters) (h : x ∈ bumpCpuLock cpu0 slot0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with lock0 := w1.lock0 + 1 } else { w1 with lock1 := w1.lock1 + 1 })) y := by
  rw [NoDupNat_n_hh] at hn; exact bumpCpuLock_cpu_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem bumpCpuUnlock_yw (cpu0 slot0 : Nat) (l : List CpuCounters) (x : CpuCounters) (h : x ∈ bumpCpuUnlock cpu0 slot0 l) : x ∈ l ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) y := by
  induction l with
  | nil => simp [bumpCpuUnlock] at h
  | cons a0 t ih => simp only [bumpCpuUnlock] at h; grind
theorem bumpCpuUnlock_yz_hh (cpu0 slot0 : Nat) (l : List CpuCounters) (h : ∀ y ∈ l, y.cpu ≠ cpu0) : bumpCpuUnlock cpu0 slot0 l = l := by
  induction l with
  | nil => simp [bumpCpuUnlock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [bumpCpuUnlock, *]
theorem bumpCpuUnlock_cpu_yk_hh (cpu0 slot0 : Nat) (l : List CpuCounters) (hf : ∀ y, ((fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) y).cpu = y.cpu) (hn : (l.map (·.cpu)).Nodup) (x : CpuCounters) (h : x ∈ bumpCpuUnlock cpu0 slot0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) y := by
  induction l with
  | nil => simp [bumpCpuUnlock] at h
  | cons a0 t ih => have hz := bumpCpuUnlock_yz_hh cpu0 slot0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [bumpCpuUnlock] at h; grind
theorem sumLock_bumpCpuUnlock_ym_hh (slot0 : Nat) (cpu0 slot0 : Nat) (l : List CpuCounters) (e : CpuCounters) (hn : (l.map (·.cpu)).Nodup) (hm : e ∈ l) (hk : e.cpu = cpu0) : sumLock slot0 (bumpCpuUnlock cpu0 slot0 l) + sumLock slot0 [e] = sumLock slot0 l + sumLock slot0 [(fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := bumpCpuUnlock_yz_hh cpu0 slot0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [bumpCpuUnlock, sumLock, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cpu = cpu0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [bumpCpuUnlock, sumLock, c] at *; omega
theorem sumUnlock_bumpCpuUnlock_ym_hh (slot0 : Nat) (cpu0 slot0 : Nat) (l : List CpuCounters) (e : CpuCounters) (hn : (l.map (·.cpu)).Nodup) (hm : e ∈ l) (hk : e.cpu = cpu0) : sumUnlock slot0 (bumpCpuUnlock cpu0 slot0 l) + sumUnlock slot0 [e] = sumUnlock slot0 l + sumUnlock slot0 [(fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := bumpCpuUnlock_yz_hh cpu0 slot0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [bumpCpuUnlock, sumUnlock, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cpu = cpu0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [bumpCpuUnlock, sumUnlock, c] at *; omega
theorem bumpCpuUnlock_NoDupNat_ye_hh (cpu0 slot0 : Nat) (l : List CpuCounters) (e x : CpuCounters) (hf : ∀ y, ((fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (hm : e ∈ l) (hk : e.cpu = cpu0) (h : x ∈ bumpCpuUnlock cpu0 slot0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases bumpCpuUnlock_cpu_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CpuCounters_cpu_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern bumpCpuUnlock_NoDupNat_ye_hh => x ∈ bumpCpuUnlock cpu0 slot0 l, e ∈ l
theorem bumpCpuUnlock_NoDupNat_yk (cpu0 slot0 : Nat) (l : List CpuCounters) (hf : ∀ y, ((fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) y).cpu = y.cpu) (hn : NoDupNat (l.map (·.cpu))) (x : CpuCounters) (h : x ∈ bumpCpuUnlock cpu0 slot0 l) : (x ∈ l ∧ x.cpu ≠ cpu0) ∨ ∃ y ∈ l, y.cpu = cpu0 ∧ x = (fun w1 : CpuCounters => (if slot0 == 0 then { w1 with unlock0 := w1.unlock0 + 1 } else { w1 with unlock1 := w1.unlock1 + 1 })) y := by
  rw [NoDupNat_n_hh] at hn; exact bumpCpuUnlock_cpu_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem removeReader_xs_hh (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.rid == rid0) := by
  induction l generalizing r with
  | nil => simp [removeReader] at h
  | cons a0 t ih =>
    simp only [removeReader] at h ⊢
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
theorem removeReader_xl (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeReader_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeReader_xm (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) : x ∈ l ∧ (x.rid == rid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeReader_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeReader_xu (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) (y : SrcuReader) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeReader_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeReader_xv (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) (y : SrcuReader) (hy : y ∈ l) (hc : ¬ (y.rid == rid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeReader_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem countSlot_xa_hh (slot0 : Nat) (l m : List SrcuReader) : countSlot slot0 (l ++ m) = countSlot slot0 l + countSlot slot0 m := by
  induction l with
  | nil => simp [countSlot]
  | cons a0 t ih => simp only [List.cons_append, countSlot, ih]; omega
theorem countSlot_removeReader_xt_hh (slot0 : Nat) (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) : countSlot slot0 r + countSlot slot0 [x] = countSlot slot0 l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeReader_xs_hh (h := h)
  rw [h2, h1, countSlot_xa_hh, countSlot_xa_hh, show x :: b = [x] ++ b from rfl, countSlot_xa_hh]; omega
grind_pattern countSlot_removeReader_xt_hh => countSlot slot0 r, removeReader rid0 l, some (x, r)
theorem removeReader_rid_xn_hh (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) (hn : (l.map (·.rid)).Nodup) : (r.map (·.rid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeReader_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeReader_rid_xp (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.rid))) : NoDupNat (r.map (·.rid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeReader_rid_xn_hh (h := h) (hn := hn)
theorem removeReader_cpu_xn_hh (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) (hn : (l.map (·.cpu)).Nodup) : (r.map (·.cpu)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeReader_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeReader_cpu_xp (rid0 : Nat) (l : List SrcuReader) (x : SrcuReader) (r : List SrcuReader) (h : (removeReader rid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.cpu))) : NoDupNat (r.map (·.cpu)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeReader_cpu_xn_hh (h := h) (hn := hn)
theorem sumLock_ml_hh (slot0 : Nat) (l : List CpuCounters) (e : CpuCounters) (h : e ∈ l) : sumLock slot0 [e] ≤ sumLock slot0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumLock]; omega
                    · have := ih g; simp only [sumLock] at *; omega
grind_pattern sumLock_ml_hh => sumLock slot0 l, e ∈ l
theorem sumUnlock_ml_hh (slot0 : Nat) (l : List CpuCounters) (e : CpuCounters) (h : e ∈ l) : sumUnlock slot0 [e] ≤ sumUnlock slot0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumUnlock]; omega
                    · have := ih g; simp only [sumUnlock] at *; omega
grind_pattern sumUnlock_ml_hh => sumUnlock slot0 l, e ∈ l
theorem countSlot_ml_hh (slot0 : Nat) (l : List SrcuReader) (e : SrcuReader) (h : e ∈ l) : countSlot slot0 [e] ≤ countSlot slot0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSlot]; omega
                    · have := ih g; simp only [countSlot] at *; omega
grind_pattern countSlot_ml_hh => countSlot slot0 l, e ∈ l
theorem sumUnlock_bumpCpuLock_lx_hh (slot1 : Nat) (cpu0 slot0 : Nat) (l : List CpuCounters) : sumUnlock slot1 (bumpCpuLock cpu0 slot0 l) ≤ sumUnlock slot1 l := by
  induction l with
  | nil => simp [bumpCpuLock, sumUnlock]
  | cons a0 t ih => simp only [bumpCpuLock, sumUnlock]; (repeat' split) <;> simp_all [sumUnlock] <;> omega
grind_pattern sumUnlock_bumpCpuLock_lx_hh => sumUnlock slot1 (bumpCpuLock cpu0 slot0 l)
theorem sumLock_bumpCpuUnlock_lx_hh (slot1 : Nat) (cpu0 slot0 : Nat) (l : List CpuCounters) : sumLock slot1 (bumpCpuUnlock cpu0 slot0 l) ≤ sumLock slot1 l := by
  induction l with
  | nil => simp [bumpCpuUnlock, sumLock]
  | cons a0 t ih => simp only [bumpCpuUnlock, sumLock]; (repeat' split) <;> simp_all [sumLock] <;> omega
grind_pattern sumLock_bumpCpuUnlock_lx_hh => sumLock slot1 (bumpCpuUnlock cpu0 slot0 l)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
theorem lk (k sl j : Nat) (hj : j < 2) (hs : sl < 2) (l : List CpuCounters) : (bumpCpuLock k sl l).map (fun c => c.cpu) = l.map (fun c => c.cpu) ∧ sumUnlock j (bumpCpuLock k sl l) = sumUnlock j l ∧ ((∃ c ∈ l, c.cpu = k) → sumLock j (bumpCpuLock k sl l) = sumLock j l + if sl = j then 1 else 0) := by
  induction l with
  | nil => simp [bumpCpuLock, sumUnlock]
  | cons a t ih =>
    by_cases c : a.cpu = k
    · have : j = 0 ∨ j = 1 := by omega
      have : sl = 0 ∨ sl = 1 := by omega
      rcases ‹j = 0 ∨ j = 1› with rfl | rfl <;> rcases ‹sl = 0 ∨ sl = 1› with rfl | rfl <;> simp [bumpCpuLock, sumUnlock, sumLock, c] <;> omega
    · have q : (∃ x ∈ a :: t, x.cpu = k) → ∃ x ∈ t, x.cpu = k := by rintro ⟨x, h1, h2⟩; rcases List.mem_cons.1 h1 with g | g; subst g; exact absurd h2 c; exact ⟨x, g, h2⟩
      refine ⟨by simp [bumpCpuLock, c, ih.1], by simp [bumpCpuLock, c, sumUnlock, ih.2.1], fun h => ?_⟩
      have := ih.2.2 (q h); simp [bumpCpuLock, c, sumLock, this]; omega
theorem uk (k sl j : Nat) (hj : j < 2) (hs : sl < 2) (l : List CpuCounters) : (bumpCpuUnlock k sl l).map (fun c => c.cpu) = l.map (fun c => c.cpu) ∧ sumLock j (bumpCpuUnlock k sl l) = sumLock j l ∧ ((∃ c ∈ l, c.cpu = k) → sumUnlock j (bumpCpuUnlock k sl l) = sumUnlock j l + if sl = j then 1 else 0) := by
  induction l with
  | nil => simp [bumpCpuUnlock, sumLock]
  | cons a t ih =>
    by_cases c : a.cpu = k
    · have : j = 0 ∨ j = 1 := by omega
      have : sl = 0 ∨ sl = 1 := by omega
      rcases ‹j = 0 ∨ j = 1› with rfl | rfl <;> rcases ‹sl = 0 ∨ sl = 1› with rfl | rfl <;> simp [bumpCpuUnlock, sumUnlock, sumLock, c] <;> omega
    · have q : (∃ x ∈ a :: t, x.cpu = k) → ∃ x ∈ t, x.cpu = k := by rintro ⟨x, h1, h2⟩; rcases List.mem_cons.1 h1 with g | g; subst g; exact absurd h2 c; exact ⟨x, g, h2⟩
      refine ⟨by simp [bumpCpuUnlock, c, ih.1], by simp [bumpCpuUnlock, c, sumLock, ih.2.1], fun h => ?_⟩
      have := ih.2.2 (q h); simp [bumpCpuUnlock, c, sumUnlock, this]; omega
theorem me (l m : List CpuCounters) (h : l.map (fun c => c.cpu) = m.map (fun c => c.cpu)) (i : Nat) (e : ∃ c ∈ m, c.cpu = i) : ∃ c ∈ l, c.cpu = i := by
  have : i ∈ l.map (fun c => c.cpu) := by rw [h]; exact List.mem_map.2 e
  exact List.mem_map.1 this
theorem ca (j : Nat) (l : List SrcuReader) (r : SrcuReader) : countSlot j (l ++ [r]) = countSlot j l + if r.slot = j then 1 else 0 := by
  induction l with
  | nil => simp [countSlot]
  | cons a t ih => simp only [List.cons_append, countSlot, ih]; omega
theorem c0 (j : Nat) (l : List SrcuReader) : countSlot j l = 0 ↔ ∀ r ∈ l, r.slot ≠ j := by
  induction l with
  | nil => simp [countSlot]
  | cons a t ih => simp only [countSlot, List.mem_cons, forall_eq_or_imp, ← ih]; by_cases c : a.slot = j <;> simp [c]
theorem mc (n : Nat) : (mkCpus n).length = n ∧ (mkCpus n).map (fun c => c.cpu) = List.range n ∧ ∀ j, sumLock j (mkCpus n) = 0 ∧ sumUnlock j (mkCpus n) = 0 := by
  have a : ∀ (l : List CpuCounters) (n j : Nat), sumLock j l = 0 ∧ sumUnlock j l = 0 → sumLock j (l ++ [{ cpu := n, lock0 := 0, unlock0 := 0, lock1 := 0, unlock1 := 0 }]) = 0 ∧ sumUnlock j (l ++ [{ cpu := n, lock0 := 0, unlock0 := 0, lock1 := 0, unlock1 := 0 }]) = 0 := by
    intro l n j; induction l with
    | nil => intro _; simp [sumLock, sumUnlock]
    | cons b t ih => intro h; simp only [List.cons_append, sumLock, sumUnlock] at *; have := ih ⟨by omega, by omega⟩; omega
  induction n with
  | zero => simp [mkCpus, sumLock, sumUnlock]
  | succ n ih => refine ⟨by simp [mkCpus, ih.1], by simp [mkCpus, ih.2.1, List.range_succ], fun j => ?_⟩; simp only [mkCpus]; exact a _ _ _ (ih.2.2 j)
theorem iv (n : Nat) : ValidSrcu (initSrcu n) := by
  have m := mc n; simp only [ValidSrcu, initSrcu]
  refine ⟨m.1, fun i hi => ?_, ?_, by simp [NoDupNat], by simp, by simp [countSlot, m.2.2], by simp [countSlot, m.2.2], by simp, by simp, by simp⟩
  · have : i ∈ (mkCpus n).map (fun c => c.cpu) := by rw [m.2.1]; exact List.mem_range.2 hi
    exact List.mem_map.1 this
  · rw [nn, m.2.1]; exact List.nodup_range
theorem q1 (s : SrcuState) (h : ValidSrcu s) (j : Nat) (hj : j < 2) : sumLock j s.cpus = sumUnlock j s.cpus ↔ ∀ r ∈ s.readers, r.slot ≠ j := by
  rw [← c0]; have a := h.2.2.2.2.2.1; have b := h.2.2.2.2.2.2.1
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> omega
--nohint nn
--nohint lk
--nohint uk
--nohint me
--nohint ca
--nohint c0
--nohint mc
--nohint iv
--nohint q1

set_option maxHeartbeats 0 in
theorem step_ok (s : SrcuState) (op : SrcuOp) (h : ValidSrcu s) : ValidSrcu (stepSrcu s op) := by
  have hv0 := h
  simp only [ValidSrcu] at h
  cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSrcu]); (repeat' apply And.intro)))
  · grind [memNat, bumpCpuLock, memNat_iff, memNat_f, memNat_app, bumpCpuLock_len_le, bumpCpuLock_len_eq, memNat_app_or, bumpCpuLock_yw]
  · intro i hi; exact me _ _ (lk _ _ 0 (by omega) (Nat.mod_lt _ (by omega)) _).1 i (h.2.1 i hi)
  · grind [NoDupNat, memNat, bumpCpuLock, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk]
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · have c := ‹¬(decide _ || _) = true›; simp at c
    rw [(lk _ (s.idx % 2) 0 (by omega) (Nat.mod_lt _ (by omega)) s.cpus).2.1, (lk _ (s.idx % 2) 0 (by omega) (Nat.mod_lt _ (by omega)) s.cpus).2.2 (h.2.1 _ ?_), ca]
    · have := h.2.2.2.2.2.1; simp only; omega
    · omega
  · have c := ‹¬(decide _ || _) = true›; simp at c
    rw [(lk _ (s.idx % 2) 1 (by omega) (Nat.mod_lt _ (by omega)) s.cpus).2.1, (lk _ (s.idx % 2) 1 (by omega) (Nat.mod_lt _ (by omega)) s.cpus).2.2 (h.2.1 _ ?_), ca]
    · have := h.2.2.2.2.2.2.1; simp only; omega
    · omega
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · omega
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [bumpCpuUnlock, removeReader, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, bumpCpuUnlock_yw, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv]
  · have m := (removeReader_xm _ _ _ _ ‹removeReader _ s.readers = _›).1; intro i hi; exact me _ _ (uk _ _ 0 (by omega) (h.2.2.2.2.1 _ m) _).1 i (h.2.1 i hi)
  · grind [NoDupNat, bumpCpuUnlock, removeReader, NoDupNat_append, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]
  · grind [NoDupNat, removeReader, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]
  · grind [removeReader, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv]
  · have m := (removeReader_xm _ _ _ _ ‹removeReader _ s.readers = _›).1; have t := countSlot_removeReader_xt_hh 0 _ _ _ _ ‹removeReader _ s.readers = _›; rw [(uk _ _ 0 (by omega) (h.2.2.2.2.1 _ m) s.cpus).2.1, (uk _ _ 0 (by omega) (h.2.2.2.2.1 _ m) s.cpus).2.2 (h.2.1 _ ?_)]
    · have := h.2.2.2.2.2.1; simp [countSlot] at t; omega
    · omega
  · have m := (removeReader_xm _ _ _ _ ‹removeReader _ s.readers = _›).1; have t := countSlot_removeReader_xt_hh 1 _ _ _ _ ‹removeReader _ s.readers = _›; rw [(uk _ _ 1 (by omega) (h.2.2.2.2.1 _ m) s.cpus).2.1, (uk _ _ 1 (by omega) (h.2.2.2.2.1 _ m) s.cpus).2.2 (h.2.1 _ ?_)]
    · have := h.2.2.2.2.2.2.1; simp [countSlot] at t; omega
    · omega
  · grind [removeReader, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv]
  · omega
  · grind [removeReader, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv]
  · omega
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id]
  · grind []
  · omega
  · omega
  · omega
  · omega
  · grind []
  · omega
  · grind [sumLock, sumUnlock, sumLock_app_add, sumUnlock_app_add]
  · grind [NoDupNat, sumLock, sumUnlock, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLock_app_add, sumUnlock_app_add, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id]
  · grind [NoDupNat, sumLock, sumUnlock, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLock_app_add, sumUnlock_app_add, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id]
  · grind [sumLock, sumUnlock, sumLock_app_add, sumUnlock_app_add]
  · omega
  · omega
  · omega
  · omega
  · grind [sumLock, sumUnlock, sumLock_app_add, sumUnlock_app_add]
  · omega
  · grind [sumLock, sumUnlock, sumLock_app_add, sumUnlock_app_add]
  · grind [NoDupNat, sumLock, sumUnlock, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLock_app_add, sumUnlock_app_add, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id]
  · grind [NoDupNat, sumLock, sumUnlock, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumLock_app_add, sumUnlock_app_add, NoDupNat_cpu_ap_id, NoDupNat_rid_ap_id]
  · grind [sumLock, sumUnlock, sumLock_app_add, sumUnlock_app_add]
  · omega
  · omega
  · omega
  · omega
  · grind [sumLock, sumUnlock, sumLock_app_add, sumUnlock_app_add]
theorem run_ok (ops : List SrcuOp) : ∀ s, ValidSrcu s → ValidSrcu (runSrcu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (iv _)
  · exact q1 _ (by assumption) _ (by assumption)
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]
  · grind [ValidSrcu, stepSrcu, NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSrcu]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, mkCpus, bumpCpuLock, bumpCpuUnlock, removeReader, sumLock, sumUnlock, countSlot, memNat_iff, memNat_f, memNat_app, NoDupNat_append, bumpCpuLock_len_le, bumpCpuLock_len_eq, bumpCpuUnlock_len_le, bumpCpuUnlock_len_eq, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, sumLock_app_add, sumUnlock_app_add, countSlot_app_add, NoDupNat_cpu_ap_id, NoDupNat_cpu_bumpCpuLock_id, NoDupNat_cpu_bumpCpuUnlock_id, NoDupNat_rid_ap_id, bumpCpuLock_yw, bumpCpuLock_NoDupNat_yk, bumpCpuUnlock_yw, bumpCpuUnlock_NoDupNat_yk, removeReader_xl, removeReader_xm, removeReader_xu, removeReader_xv, NoDupNat_removeReader_rid_xp, NoDupNat_removeReader_cpu_xp]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
