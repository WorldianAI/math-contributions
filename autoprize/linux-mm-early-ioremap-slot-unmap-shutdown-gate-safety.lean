/-
  AutoPrize (autoprize.org), problem linux-mm-early-ioremap-slot-unmap-shutdown-gate-safety
  Accepted 2026-12-31, proof id 60094, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEarlySlot_mem (k : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findEarlySlot k l = some e) : e ∈ l ∧ e.slotIdx = k := by
  induction l <;> first | grind [findEarlySlot] | grind (splits := 20) [findEarlySlot, Option.isSome]
theorem findEarlySlot_none (k : Nat) (l : List EarlySlot) (h : findEarlySlot k l = none) : ∀ e ∈ l, e.slotIdx ≠ k := by
  induction l <;> first | grind [findEarlySlot] | grind (splits := 20) [findEarlySlot, Option.isSome]
theorem findEarlySlot_isNone (k : Nat) (l : List EarlySlot) (h : (findEarlySlot k l).isSome = false) : findEarlySlot k l = none := by
  induction l <;> first | grind [findEarlySlot, Option.isSome] | grind (splits := 20) [findEarlySlot, Option.isSome, Option.isSome]
theorem findEarlySlot_uniq (l : List EarlySlot) (e : EarlySlot) (hn : NoDupEarlySlots l) (h : e ∈ l) : findEarlySlot e.slotIdx l = some e := by
  induction l <;> first | grind [findEarlySlot, NoDupEarlySlots] | grind (splits := 20) [findEarlySlot, NoDupEarlySlots, Option.isSome]
theorem updEarlySlot_mem (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (x : EarlySlot) (h : x ∈ updEarlySlot k fn l) : x ∈ l ∨ ∃ e, findEarlySlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findEarlySlot, updEarlySlot] | grind (splits := 20) [findEarlySlot, updEarlySlot, Option.isSome]
theorem updEarlySlot_same (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ e, (fn e).slotIdx = e.slotIdx) : findEarlySlot k (updEarlySlot k fn l) = (findEarlySlot k l).map fn := by
  induction l <;> first | grind [findEarlySlot, updEarlySlot] | grind (splits := 20) [findEarlySlot, updEarlySlot, Option.isSome]
theorem updEarlySlot_other (k j : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ e, (fn e).slotIdx = e.slotIdx) (h : j ≠ k) : findEarlySlot j (updEarlySlot k fn l) = findEarlySlot j l := by
  induction l <;> first | grind [findEarlySlot, updEarlySlot] | grind (splits := 20) [findEarlySlot, updEarlySlot, Option.isSome]
theorem updEarlySlot_memk (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (x : EarlySlot) (hf : ∀ e, (fn e).slotIdx = e.slotIdx) (hn : NoDupEarlySlots l) (h : x ∈ updEarlySlot k fn l) : (x ∈ l ∧ x.slotIdx ≠ k) ∨ ∃ e, findEarlySlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findEarlySlot, updEarlySlot, NoDupEarlySlots, updEarlySlot_mem, findEarlySlot_mem] | grind (splits := 20) [findEarlySlot, updEarlySlot, NoDupEarlySlots, updEarlySlot_mem, findEarlySlot_mem, Option.isSome]
theorem countActiveSlots_updEarlySlot (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (h : findEarlySlot k l = some e) : countActiveSlots (updEarlySlot k fn l) + ((if e.active then 1 else 0)) = countActiveSlots l + ((if (fn e).active then 1 else 0)) := by
  induction l <;> first | grind [findEarlySlot, updEarlySlot, countActiveSlots] | grind (splits := 20) [findEarlySlot, updEarlySlot, countActiveSlots, Option.isSome]
theorem sumMappedBytes_updEarlySlot (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (h : findEarlySlot k l = some e) : sumMappedBytes (updEarlySlot k fn l) + (e.mappedSize) = sumMappedBytes l + ((fn e).mappedSize) := by
  induction l <;> first | grind [findEarlySlot, updEarlySlot, sumMappedBytes] | grind (splits := 20) [findEarlySlot, updEarlySlot, sumMappedBytes, Option.isSome]
theorem countActiveSlots_findEarlySlot_le (k : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findEarlySlot k l = some e) : ((if e.active then 1 else 0)) ≤ countActiveSlots l := by
  induction l <;> first | grind [findEarlySlot, countActiveSlots] | grind (splits := 20) [findEarlySlot, countActiveSlots, Option.isSome]
theorem sumMappedBytes_findEarlySlot_le (k : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findEarlySlot k l = some e) : (e.mappedSize) ≤ sumMappedBytes l := by
  induction l <;> first | grind [findEarlySlot, sumMappedBytes] | grind (splits := 20) [findEarlySlot, sumMappedBytes, Option.isSome]
theorem updEarlySlot_length (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) : (updEarlySlot k fn l).length = l.length := by
  induction l <;> first | grind [updEarlySlot] | grind (splits := 20) [updEarlySlot, Option.isSome]
theorem NoDupEarlySlots_updEarlySlot (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ e, (fn e).slotIdx = e.slotIdx) (h : NoDupEarlySlots l) : NoDupEarlySlots (updEarlySlot k fn l) := by
  induction l <;> first | grind [updEarlySlot, NoDupEarlySlots, findEarlySlot_mem, updEarlySlot_mem] | grind (splits := 20) [updEarlySlot, NoDupEarlySlots, findEarlySlot_mem, updEarlySlot_mem, Option.isSome]
theorem countActiveSlots_append (l m : List EarlySlot) : countActiveSlots (l ++ m) = countActiveSlots l + countActiveSlots m := by
  induction l <;> first | grind [countActiveSlots] | grind (splits := 20) [countActiveSlots, Option.isSome]
theorem sumMappedBytes_append (l m : List EarlySlot) : sumMappedBytes (l ++ m) = sumMappedBytes l + sumMappedBytes m := by
  induction l <;> first | grind [sumMappedBytes] | grind (splits := 20) [sumMappedBytes, Option.isSome]
theorem NoDupEarlySlots_append (l : List EarlySlot) (a : EarlySlot) (h : NoDupEarlySlots l) (h2 : ∀ x ∈ l, x.slotIdx ≠ a.slotIdx) : NoDupEarlySlots (l ++ [a]) := by
  induction l <;> first | grind [NoDupEarlySlots] | grind (splits := 20) [NoDupEarlySlots, Option.isSome]
theorem NoDupEarlySlots_cat_slotIdx (l m : List EarlySlot) : NoDupEarlySlots (l ++ m) ↔ NoDupEarlySlots l ∧ NoDupEarlySlots m ∧ ∀ x ∈ l, ∀ y ∈ m, x.slotIdx ≠ y.slotIdx := by
  induction l <;> first | grind [NoDupEarlySlots] | grind (splits := 20) [NoDupEarlySlots, Option.isSome]
theorem findEarlySlot_gs (idx : Nat) (l : List EarlySlot) (x : EarlySlot) (h : findEarlySlot idx l = some x) : x ∈ l ∧ (x.slotIdx == idx) := by
  induction l <;> first | grind [findEarlySlot] | grind (splits := 20) [findEarlySlot, Option.isSome]
theorem findEarlySlot_gn (idx : Nat) (l : List EarlySlot) (h : findEarlySlot idx l = none) : ∀ x ∈ l, ¬(x.slotIdx == idx) := by
  induction l <;> first | grind [findEarlySlot] | grind (splits := 20) [findEarlySlot, Option.isSome]
theorem countActiveSlots_app_add  (l m : List EarlySlot) : countActiveSlots  (l ++ m) = countActiveSlots  l + countActiveSlots  m := by
  induction l <;> first | grind [countActiveSlots] | grind (splits := 20) [countActiveSlots, Option.isSome]
theorem sumMappedBytes_app_add  (l m : List EarlySlot) : sumMappedBytes  (l ++ m) = sumMappedBytes  l + sumMappedBytes  m := by
  induction l <;> first | grind [sumMappedBytes] | grind (splits := 20) [sumMappedBytes, Option.isSome]
theorem NoDupEarlySlots_n_hh (l : List EarlySlot) : (NoDupEarlySlots l) ↔ (l.map (·.slotIdx)).Nodup := by
  induction l with
  | nil => simp [NoDupEarlySlots]
  | cons a0 t ih => simp only [NoDupEarlySlots, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupEarlySlots_ap_id (a : EarlySlot) (l : List EarlySlot) (h : NoDupEarlySlots l) (h2 : ∀ x ∈ l, x.slotIdx ≠ a.slotIdx) : NoDupEarlySlots (l ++ [a]) := by
  rw [NoDupEarlySlots_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updEarlySlot_slotIdx_s_hh (idx : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf_fn : ∀ x, (fn x).slotIdx = x.slotIdx) : ((updEarlySlot idx fn l).map (·.slotIdx)).Sublist (l.map (·.slotIdx)) := by
  induction l with
  | nil => simp [updEarlySlot]
  | cons a0 t ih =>
    simp only [updEarlySlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupEarlySlots_updEarlySlot_id (idx : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf_fn : ∀ x, (fn x).slotIdx = x.slotIdx) (h : NoDupEarlySlots l) : NoDupEarlySlots (updEarlySlot idx fn l) := by
  rw [NoDupEarlySlots_n_hh] at h ⊢; exact h.sublist (updEarlySlot_slotIdx_s_hh idx fn l hf_fn)
theorem countActiveSlots_findEarlySlot_fle  (k0 : Nat) (l0 : List EarlySlot) (e0 : EarlySlot) (h : findEarlySlot k0 l0 = some e0) : (if e0.active then 1 else 0) ≤ countActiveSlots l0 := by
  induction l0 with
  | nil => simp [findEarlySlot] at h
  | cons a0 t0 ih =>
    simp only [findEarlySlot] at h; split at h
    · cases h; simp only [countActiveSlots]; omega
    · have := ih h; simp only [countActiveSlots]; omega
theorem sumMappedBytes_findEarlySlot_fle  (k0 : Nat) (l0 : List EarlySlot) (e0 : EarlySlot) (h : findEarlySlot k0 l0 = some e0) : e0.mappedSize ≤ sumMappedBytes l0 := by
  induction l0 with
  | nil => simp [findEarlySlot] at h
  | cons a0 t0 ih =>
    simp only [findEarlySlot] at h; split at h
    · cases h; simp only [sumMappedBytes]; omega
    · have := ih h; simp only [sumMappedBytes]; omega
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
theorem NoDupEarlySlots_EarlySlot_slotIdx_uq_hh (l : List EarlySlot) (hn : NoDupEarlySlots l) (x y : EarlySlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.slotIdx = y.slotIdx) : x = y := by
  rw [NoDupEarlySlots_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updEarlySlot_yw (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (x : EarlySlot) (h : x ∈ updEarlySlot idx0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.slotIdx = idx0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updEarlySlot] at h
  | cons a0 t ih => simp only [updEarlySlot] at h; grind
theorem updEarlySlot_yz_hh (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (h : ∀ y ∈ l, y.slotIdx ≠ idx0) : updEarlySlot idx0 fn0 l = l := by
  induction l with
  | nil => simp [updEarlySlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updEarlySlot, *]
theorem updEarlySlot_slotIdx_yk_hh (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ y, (fn0 y).slotIdx = y.slotIdx) (hn : (l.map (·.slotIdx)).Nodup) (x : EarlySlot) (h : x ∈ updEarlySlot idx0 fn0 l) : (x ∈ l ∧ x.slotIdx ≠ idx0) ∨ ∃ y ∈ l, y.slotIdx = idx0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updEarlySlot] at h
  | cons a0 t ih => have hz := updEarlySlot_yz_hh idx0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updEarlySlot] at h; grind
theorem countActiveSlots_updEarlySlot_ym_hh  (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : (l.map (·.slotIdx)).Nodup) (hm : e ∈ l) (hk : e.slotIdx = idx0) : countActiveSlots  (updEarlySlot idx0 fn0 l) + countActiveSlots  [e] = countActiveSlots  l + countActiveSlots  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updEarlySlot_yz_hh idx0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updEarlySlot, countActiveSlots, w, hk]; try omega
    · have := i g; have c : ¬ (a0.slotIdx = idx0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updEarlySlot, countActiveSlots, c] at *; omega
theorem countActiveSlots_updEarlySlot_NoDupEarlySlots_yp_hh  (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : NoDupEarlySlots l) (hm : e ∈ l) (hk : e.slotIdx = idx0) : countActiveSlots  (updEarlySlot idx0 fn0 l) + countActiveSlots  [e] = countActiveSlots  l + countActiveSlots  [fn0 e] := by
  rw [NoDupEarlySlots_n_hh] at hn; exact countActiveSlots_updEarlySlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countActiveSlots_updEarlySlot_NoDupEarlySlots_yp_hh => countActiveSlots  (updEarlySlot idx0 fn0 l), e ∈ l
theorem sumMappedBytes_updEarlySlot_ym_hh  (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : (l.map (·.slotIdx)).Nodup) (hm : e ∈ l) (hk : e.slotIdx = idx0) : sumMappedBytes  (updEarlySlot idx0 fn0 l) + sumMappedBytes  [e] = sumMappedBytes  l + sumMappedBytes  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updEarlySlot_yz_hh idx0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updEarlySlot, sumMappedBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.slotIdx = idx0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updEarlySlot, sumMappedBytes, c] at *; omega
theorem sumMappedBytes_updEarlySlot_NoDupEarlySlots_yp_hh  (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : NoDupEarlySlots l) (hm : e ∈ l) (hk : e.slotIdx = idx0) : sumMappedBytes  (updEarlySlot idx0 fn0 l) + sumMappedBytes  [e] = sumMappedBytes  l + sumMappedBytes  [fn0 e] := by
  rw [NoDupEarlySlots_n_hh] at hn; exact sumMappedBytes_updEarlySlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumMappedBytes_updEarlySlot_NoDupEarlySlots_yp_hh => sumMappedBytes  (updEarlySlot idx0 fn0 l), e ∈ l
theorem updEarlySlot_findEarlySlot_fs (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ y, (fn0 y).slotIdx = y.slotIdx) : findEarlySlot idx0 (updEarlySlot idx0 fn0 l) = (findEarlySlot idx0 l).map fn0 := by
  induction l with
  | nil => simp [updEarlySlot, findEarlySlot]
  | cons a0 t ih => by_cases c : a0.slotIdx = idx0 <;> simp [updEarlySlot, findEarlySlot, c, hf, ih]
theorem updEarlySlot_findEarlySlot_fo (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (j : Nat) (hf : ∀ y, (fn0 y).slotIdx = y.slotIdx) (hj : j ≠ idx0) : findEarlySlot j (updEarlySlot idx0 fn0 l) = findEarlySlot j l := by
  induction l with
  | nil => simp [updEarlySlot, findEarlySlot]
  | cons a0 t ih => by_cases c : a0.slotIdx = idx0 <;> by_cases c2 : a0.slotIdx = j <;> first | (simp [updEarlySlot, findEarlySlot, c, c2, hf, ih]; done) | (simp [updEarlySlot, findEarlySlot, c, c2, hf, ih] <;> simp_all; done) | grind [updEarlySlot, findEarlySlot]
theorem updEarlySlot_NoDupEarlySlots_yi_hh (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (y : EarlySlot) (hn : NoDupEarlySlots l) (h : y ∈ l) : (y ∈ updEarlySlot idx0 fn0 l ∧ y.slotIdx ≠ idx0) ∨ (fn0 y ∈ updEarlySlot idx0 fn0 l ∧ y.slotIdx = idx0) := by
  rw [NoDupEarlySlots_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updEarlySlot_yz_hh idx0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.slotIdx = idx0
      · exact Or.inr ⟨by simp [updEarlySlot, c], c⟩
      · exact Or.inl ⟨by simp [updEarlySlot, c], c⟩
    · by_cases c : a0.slotIdx = idx0
      · have e : y.slotIdx ≠ idx0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updEarlySlot, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updEarlySlot, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updEarlySlot, c, q.1], q.2⟩
grind_pattern updEarlySlot_NoDupEarlySlots_yi_hh => updEarlySlot idx0 fn0 l, y ∈ l
theorem updEarlySlot_NoDupEarlySlots_ye_hh (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e x : EarlySlot) (hf : ∀ y, (fn0 y).slotIdx = y.slotIdx) (hn : NoDupEarlySlots l) (hm : e ∈ l) (hk : e.slotIdx = idx0) (h : x ∈ updEarlySlot idx0 fn0 l) : (x ∈ l ∧ x.slotIdx ≠ idx0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupEarlySlots_n_hh] at q
  rcases updEarlySlot_slotIdx_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupEarlySlots_EarlySlot_slotIdx_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updEarlySlot_NoDupEarlySlots_ye_hh => x ∈ updEarlySlot idx0 fn0 l, e ∈ l
theorem updEarlySlot_NoDupEarlySlots_yk (idx0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ y, (fn0 y).slotIdx = y.slotIdx) (hn : NoDupEarlySlots l) (x : EarlySlot) (h : x ∈ updEarlySlot idx0 fn0 l) : (x ∈ l ∧ x.slotIdx ≠ idx0) ∨ ∃ y ∈ l, y.slotIdx = idx0 ∧ x = fn0 y := by
  rw [NoDupEarlySlots_n_hh] at hn; exact updEarlySlot_slotIdx_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findEarlySlot_pk_hh (idx0 : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findEarlySlot idx0 l = some e) : e ∈ l ∧ (e.slotIdx == idx0) := by
  induction l generalizing e with
  | nil => simp [findEarlySlot] at h
  | cons a0 t ih => first | grind [findEarlySlot] | (simp only [findEarlySlot] at h; (repeat' split at h) <;> grind)
grind_pattern findEarlySlot_pk_hh => findEarlySlot idx0 l, some e
theorem findEarlySlot_pk (idx0 : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findEarlySlot idx0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findEarlySlot] at h
  | cons a0 t ih => first | grind [findEarlySlot] | (simp only [findEarlySlot] at h; (repeat' split at h) <;> grind)
theorem countActiveSlots_ml_hh  (l : List EarlySlot) (e : EarlySlot) (h : e ∈ l) : countActiveSlots  [e] ≤ countActiveSlots  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countActiveSlots]; omega
                    · have := ih g; simp only [countActiveSlots] at *; omega
grind_pattern countActiveSlots_ml_hh => countActiveSlots  l, e ∈ l
theorem sumMappedBytes_ml_hh  (l : List EarlySlot) (e : EarlySlot) (h : e ∈ l) : sumMappedBytes  [e] ≤ sumMappedBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMappedBytes]; omega
                    · have := ih g; simp only [sumMappedBytes] at *; omega
grind_pattern sumMappedBytes_ml_hh => sumMappedBytes  l, e ∈ l
theorem NoDupEarlySlots_pw_hh (l : List EarlySlot) : NoDupEarlySlots l ↔ l.Pairwise (fun uu vv => uu.slotIdx ≠ vv.slotIdx) := by
  induction l with
  | nil => simp [NoDupEarlySlots]
  | cons a t ih => first | (simp only [NoDupEarlySlots, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupEarlySlots]
    | cons c u =>
      simp only [NoDupEarlySlots] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupEarlySlots_sl_hh (l m : List EarlySlot) (h : m.Sublist l) (h2 : NoDupEarlySlots l) : NoDupEarlySlots m := by
  rw [NoDupEarlySlots_pw_hh] at *; exact h2.sublist h
theorem NoDupEarlySlots_tail_sq (l : List EarlySlot) (h : NoDupEarlySlots l) : NoDupEarlySlots l.tail := NoDupEarlySlots_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupEarlySlots_dropLast_sq (l : List EarlySlot) (h : NoDupEarlySlots l) : NoDupEarlySlots l.dropLast := NoDupEarlySlots_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem ff (l : List EarlySlot) : ∀ k, findFreeEarlySlot l = some k → ∃ x ∈ l, x.slotIdx = k ∧ x.active = false := by
  induction l with
  | nil => intro k h; simp [findFreeEarlySlot] at h
  | cons a t ih => intro k h; simp only [findFreeEarlySlot] at h; split at h
                   · rename_i c; cases h; exact ⟨a, by simp, rfl, by simpa using c⟩
                   · obtain ⟨x, h1, h2⟩ := ih k h; exact ⟨x, by simp [h1], h2⟩
theorem cu (k n : Nat) (l : List EarlySlot) (hn : NoDupEarlySlots l) (hz : ∀ x ∈ l, x.active = false → x.mappedSize = 0) (h : ∃ x ∈ l, x.slotIdx = k ∧ x.active = false) : countActiveSlots (updEarlySlot k (fun x => { slotIdx := x.slotIdx, active := true, mappedSize := n }) l) = countActiveSlots l + 1 ∧ sumMappedBytes (updEarlySlot k (fun x => { slotIdx := x.slotIdx, active := true, mappedSize := n }) l) = sumMappedBytes l + n := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [NoDupEarlySlots] at hn; obtain ⟨x, h1, h2, h3⟩ := h
    by_cases c : a.slotIdx = k
    · have : x = a := by
        rcases List.mem_cons.1 h1 with g | g
        · exact g
        · exact absurd (by rw [h2, c]) (hn.1 x g)
      subst this; have z := hz x (by simp) h3; simp [updEarlySlot, countActiveSlots, sumMappedBytes, c, h3, z]; omega
    · have := ih hn.2 (fun y hy => hz y (by simp [hy])) ⟨x, by rcases List.mem_cons.1 h1 with g | g; subst g; exact absurd h2 c; exact g, h2, h3⟩
      simp [updEarlySlot, countActiveSlots, sumMappedBytes, c, this]; omega
theorem sr (k m : Nat) (l : List EarlySlot) (x : EarlySlot) (h : findEarlySlot k l = some x) (hx : x.active = true) (hb : ∀ y ∈ l, (y.active = false → y.mappedSize = 0) ∧ (y.active = true → y.mappedSize ≤ m)) : sumMappedBytes l - x.mappedSize ≤ (countActiveSlots l - 1) * m ∧ x.mappedSize ≤ sumMappedBytes l ∧ 1 ≤ countActiveSlots l := by
  have b : ∀ t : List EarlySlot, (∀ y ∈ t, (y.active = false → y.mappedSize = 0) ∧ (y.active = true → y.mappedSize ≤ m)) → sumMappedBytes t ≤ countActiveSlots t * m := by
    intro t; induction t with
    | nil => intro _; simp [sumMappedBytes]
    | cons a t ih => intro hb; have i := ih (fun y hy => hb y (by simp [hy])); have j := hb a (by simp); simp only [sumMappedBytes, countActiveSlots]
                     split
                     · rename_i c; have := j.2 c; rw [Nat.add_mul]; omega
                     · rename_i c; have := j.1 (by simpa using c); rw [this]; simpa using i
  induction l with
  | nil => simp [findEarlySlot] at h
  | cons a t ih =>
    have hb2 := fun y (hy : y ∈ t) => hb y (List.mem_cons_of_mem _ hy)
    simp only [findEarlySlot] at h; split at h
    · cases h; have := b t hb2; simp [sumMappedBytes, countActiveSlots, hx]; exact this
    · have i := ih h hb2; have j := hb a (by simp); simp only [sumMappedBytes, countActiveSlots]; split
      · rename_i c; have := j.2 c; have e : 1 + countActiveSlots t - 1 = (countActiveSlots t - 1) + 1 := by omega
        rw [e, Nat.add_mul]; omega
      · rename_i c; rw [j.1 (by simpa using c)]; simp only [Nat.zero_add]; exact i
theorem sh (ops : List EarlyIoremapOp) : ∀ s : EarlyIoremapState, s.afterPagingInit = true → (runEarlyIoremap s ops).activeCount ≤ s.activeCount := by
  induction ops with
  | nil => intro s _; exact Nat.le_refl _
  | cons o t ih =>
    intro s h; have e : (stepEarlyIoremap s o).afterPagingInit = true ∧ (stepEarlyIoremap s o).activeCount ≤ s.activeCount := by
      cases o <;> simp only [stepEarlyIoremap] <;> (repeat' split) <;> simp_all
    exact Nat.le_trans (ih _ e.1) e.2
theorem cl (l : List EarlySlot) : countActiveSlots l ≤ l.length := by
  induction l with
  | nil => simp [countActiveSlots]
  | cons a t ih => simp only [countActiveSlots, List.length_cons]; split <;> omega
theorem nf (l : List EarlySlot) (h : countActiveSlots l = l.length) : findFreeEarlySlot l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => have := cl t; simp only [countActiveSlots, List.length_cons] at h; simp only [findFreeEarlySlot]; split at h
                   · rename_i c; simp [c]; exact ih (by omega)
                   · omega
theorem nl (l : List EarlySlot) (k : Nat) (h : findFreeEarlySlot l = some k) : countActiveSlots l + 1 ≤ l.length := by
  have a := cl l; have b : countActiveSlots l ≠ l.length := fun e => by rw [nf l e] at h; cases h
  omega
theorem fu (s : EarlyIoremapState) (n : Nat) (v : ValidEarlyIoremap s) (e : s.activeCount = s.maxSlots) : findFreeEarlySlot s.slots = none := nf _ (by rw [← v.2.2.2.1, v.1, e])
--nohint cl
--nohint nf
--nohint nl
--nohint fu
--nohint ff
--nohint cu
--nohint sr
--nohint sh

set_option maxHeartbeats 0 in
theorem step_ok (s : EarlyIoremapState) (op : EarlyIoremapOp) (h : ValidEarlyIoremap s) : ValidEarlyIoremap (stepEarlyIoremap s op) := by
  have hv0 := h
  simp only [ValidEarlyIoremap] at h
  cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEarlyIoremap]); (repeat' apply And.intro)))
  · grind [findFreeEarlySlot, updEarlySlot, updEarlySlot_length, updEarlySlot_yw]
  · grind [findFreeEarlySlot, updEarlySlot, NoDupEarlySlots, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, updEarlySlot_yw, updEarlySlot_NoDupEarlySlots_yk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]
  · grind [findFreeEarlySlot, updEarlySlot, updEarlySlot_length, updEarlySlot_yw]
  · rw [(cu _ _ _ h.2.1 (fun x hx => (h.2.2.1 x hx).2.1) (ff _ _ (by assumption))).1, h.2.2.2.1]
  · have q := nl _ _ (by assumption); rw [h.2.2.2.1, ← h.1]; exact q
  · rw [(cu _ _ _ h.2.1 (fun x hx => (h.2.2.1 x hx).2.1) (ff _ _ (by assumption))).2, h.2.2.2.2.2.1]
  · grind [findFreeEarlySlot]
  · omega
  · grind [findEarlySlot, updEarlySlot, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_length, findEarlySlot_gs, findEarlySlot_gn, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, findEarlySlot_pk]
  · grind [findEarlySlot, updEarlySlot, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]
  · grind [findEarlySlot, updEarlySlot, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_length, findEarlySlot_gs, findEarlySlot_gn, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, findEarlySlot_pk]
  · grind [findEarlySlot, updEarlySlot, countActiveSlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, countActiveSlots_updEarlySlot, countActiveSlots_findEarlySlot_le, updEarlySlot_length, countActiveSlots_append, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, countActiveSlots_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, findEarlySlot_pk]
  · omega
  · grind [findEarlySlot, updEarlySlot, sumMappedBytes, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, sumMappedBytes_updEarlySlot, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, sumMappedBytes_append, findEarlySlot_gs, findEarlySlot_gn, sumMappedBytes_app_add, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, findEarlySlot_pk]
  · rw [h.2.2.2.2.2.1, h.2.2.2.1]; exact (sr _ _ _ _ (by assumption) (by simp_all) (fun y hy => ⟨(h.2.2.1 y hy).2.1, fun c => ((h.2.2.1 y hy).2.2 c).2⟩)).1
  · grind [findEarlySlot, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, findEarlySlot_pk]
theorem run_ok (ops : List EarlyIoremapOp) : ∀ s, ValidEarlyIoremap s → ValidEarlyIoremap (runEarlyIoremap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEarlyIoremap (initEarlyIoremap ) := by
  first | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done) | grind [ValidEarlyIoremap, initEarlyIoremap, mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq] | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; omega)
theorem reach_ok  (ops : List EarlyIoremapOp) : ValidEarlyIoremap (runEarlyIoremap (initEarlyIoremap ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEarlyIoremap (initEarlyIoremap ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done) | grind [ValidEarlyIoremap, initEarlyIoremap, mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq] | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; omega))
  · (simp_all [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupEarlySlots, ValidEarlyIoremap, earlyIoremapWitnessTrace, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done)
  · (simp_all [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupEarlySlots, ValidEarlyIoremap, earlyIoremapWitnessTrace, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done)
  · (simp_all [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupEarlySlots, ValidEarlyIoremap, earlyIoremapWitnessTrace, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done)
  · (simp_all [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupEarlySlots, ValidEarlyIoremap, earlyIoremapWitnessTrace, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done)
  · have q := fu _ 0 (by assumption) (by assumption); have a := ‹_ = false›; have b := ‹0 < _›; have c := ‹_ ≤ EarlyIoremapState.slotMaxBytes _›
    simp only [stepEarlyIoremap, a]; rw [if_neg (by simp), if_neg (by simp; omega), q]
  · have q := fu _ 0 (by assumption) (by assumption); have a := ‹_ = false›; have b := ‹0 < _›; have c := ‹_ ≤ EarlyIoremapState.slotMaxBytes _›
    simp only [stepEarlyIoremap, a]; rw [if_neg (by simp), if_neg (by simp; omega), q]
  · (simp_all [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupEarlySlots, ValidEarlyIoremap, earlyIoremapWitnessTrace, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done)
  · (simp_all [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupEarlySlots, ValidEarlyIoremap, earlyIoremapWitnessTrace, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runEarlyIoremap]; done)
       | cons op t ih =>
         simp only [runEarlyIoremap] at *
         apply ih <;> (cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidEarlyIoremap, Option.isSome, mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]))
  · exact sh _ _ (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitEarlySlots, findFreeEarlySlot, findEarlySlot, updEarlySlot, countActiveSlots, sumMappedBytes, NoDupEarlySlots, findEarlySlot_mem, findEarlySlot_none, findEarlySlot_isNone, findEarlySlot_uniq, updEarlySlot_mem, updEarlySlot_same, updEarlySlot_other, updEarlySlot_memk, countActiveSlots_updEarlySlot, sumMappedBytes_updEarlySlot, countActiveSlots_findEarlySlot_le, sumMappedBytes_findEarlySlot_le, updEarlySlot_length, NoDupEarlySlots_updEarlySlot, countActiveSlots_append, sumMappedBytes_append, NoDupEarlySlots_append, NoDupEarlySlots_cat_slotIdx, findEarlySlot_gs, findEarlySlot_gn, countActiveSlots_app_add, sumMappedBytes_app_add, NoDupEarlySlots_ap_id, NoDupEarlySlots_updEarlySlot_id, countActiveSlots_findEarlySlot_fle, sumMappedBytes_findEarlySlot_fle, updEarlySlot_yw, updEarlySlot_findEarlySlot_fs, updEarlySlot_findEarlySlot_fo, updEarlySlot_NoDupEarlySlots_yk, findEarlySlot_pk, NoDupEarlySlots_tail_sq, NoDupEarlySlots_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
