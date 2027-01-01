/-
  AutoPrize (autoprize.org), problem linux-mm-early-ioremap-slot-paging-init-leak-safety
  Accepted 2026-12-31, proof id 60141, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSlot_mem (k : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findSlot k l = some e) : e ∈ l ∧ e.slotId = k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_none (k : Nat) (l : List EarlySlot) (h : findSlot k l = none) : ∀ e ∈ l, e.slotId ≠ k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_isNone (k : Nat) (l : List EarlySlot) (h : (findSlot k l).isSome = false) : findSlot k l = none := by
  induction l <;> first | grind [findSlot, Option.isSome] | grind (splits := 20) [findSlot, Option.isSome, Option.isSome]
theorem findSlot_uniq (l : List EarlySlot) (e : EarlySlot) (hn : NoDupSlotIds l) (h : e ∈ l) : findSlot e.slotId l = some e := by
  induction l <;> first | grind [findSlot, NoDupSlotIds] | grind (splits := 20) [findSlot, NoDupSlotIds, Option.isSome]
theorem updSlot_mem (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (x : EarlySlot) (h : x ∈ updSlot k fn l) : x ∈ l ∨ ∃ e, findSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlot, updSlot] | grind (splits := 20) [findSlot, updSlot, Option.isSome]
theorem updSlot_same (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ e, (fn e).slotId = e.slotId) : findSlot k (updSlot k fn l) = (findSlot k l).map fn := by
  induction l <;> first | grind [findSlot, updSlot] | grind (splits := 20) [findSlot, updSlot, Option.isSome]
theorem updSlot_other (k j : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ e, (fn e).slotId = e.slotId) (h : j ≠ k) : findSlot j (updSlot k fn l) = findSlot j l := by
  induction l <;> first | grind [findSlot, updSlot] | grind (splits := 20) [findSlot, updSlot, Option.isSome]
theorem updSlot_memk (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (x : EarlySlot) (hf : ∀ e, (fn e).slotId = e.slotId) (hn : NoDupSlotIds l) (h : x ∈ updSlot k fn l) : (x ∈ l ∧ x.slotId ≠ k) ∨ ∃ e, findSlot k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSlot, updSlot, NoDupSlotIds, updSlot_mem, findSlot_mem] | grind (splits := 20) [findSlot, updSlot, NoDupSlotIds, updSlot_mem, findSlot_mem, Option.isSome]
theorem countMapped_updSlot (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (h : findSlot k l = some e) : countMapped (updSlot k fn l) + ((if e.mapped then 1 else 0)) = countMapped l + ((if (fn e).mapped then 1 else 0)) := by
  induction l <;> first | grind [findSlot, updSlot, countMapped] | grind (splits := 20) [findSlot, updSlot, countMapped, Option.isSome]
theorem sumMappedPages_updSlot (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (h : findSlot k l = some e) : sumMappedPages (updSlot k fn l) + ((if e.mapped then e.nrPages else 0)) = sumMappedPages l + ((if (fn e).mapped then (fn e).nrPages else 0)) := by
  induction l <;> first | grind [findSlot, updSlot, sumMappedPages] | grind (splits := 20) [findSlot, updSlot, sumMappedPages, Option.isSome]
theorem countMapped_findSlot_le (k : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findSlot k l = some e) : ((if e.mapped then 1 else 0)) ≤ countMapped l := by
  induction l <;> first | grind [findSlot, countMapped] | grind (splits := 20) [findSlot, countMapped, Option.isSome]
theorem sumMappedPages_findSlot_le (k : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findSlot k l = some e) : ((if e.mapped then e.nrPages else 0)) ≤ sumMappedPages l := by
  induction l <;> first | grind [findSlot, sumMappedPages] | grind (splits := 20) [findSlot, sumMappedPages, Option.isSome]
theorem updSlot_length (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) : (updSlot k fn l).length = l.length := by
  induction l <;> first | grind [updSlot] | grind (splits := 20) [updSlot, Option.isSome]
theorem NoDupSlotIds_updSlot (k : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ e, (fn e).slotId = e.slotId) (h : NoDupSlotIds l) : NoDupSlotIds (updSlot k fn l) := by
  induction l <;> first | grind [updSlot, NoDupSlotIds, findSlot_mem, updSlot_mem] | grind (splits := 20) [updSlot, NoDupSlotIds, findSlot_mem, updSlot_mem, Option.isSome]
theorem countMapped_append (l m : List EarlySlot) : countMapped (l ++ m) = countMapped l + countMapped m := by
  induction l <;> first | grind [countMapped] | grind (splits := 20) [countMapped, Option.isSome]
theorem sumMappedPages_append (l m : List EarlySlot) : sumMappedPages (l ++ m) = sumMappedPages l + sumMappedPages m := by
  induction l <;> first | grind [sumMappedPages] | grind (splits := 20) [sumMappedPages, Option.isSome]
theorem NoDupSlotIds_append (l : List EarlySlot) (a : EarlySlot) (h : NoDupSlotIds l) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : NoDupSlotIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupSlotIds] | grind (splits := 20) [NoDupSlotIds, Option.isSome]
theorem NoDupSlotIds_cat_slotId (l m : List EarlySlot) : NoDupSlotIds (l ++ m) ↔ NoDupSlotIds l ∧ NoDupSlotIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.slotId ≠ y.slotId := by
  induction l <;> first | grind [NoDupSlotIds] | grind (splits := 20) [NoDupSlotIds, Option.isSome]
theorem findSlot_gs (sid : Nat) (l : List EarlySlot) (x : EarlySlot) (h : findSlot sid l = some x) : x ∈ l ∧ (x.slotId == sid) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_gn (sid : Nat) (l : List EarlySlot) (h : findSlot sid l = none) : ∀ x ∈ l, ¬(x.slotId == sid) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem countMapped_app_add  (l m : List EarlySlot) : countMapped  (l ++ m) = countMapped  l + countMapped  m := by
  induction l <;> first | grind [countMapped] | grind (splits := 20) [countMapped, Option.isSome]
theorem sumMappedPages_app_add  (l m : List EarlySlot) : sumMappedPages  (l ++ m) = sumMappedPages  l + sumMappedPages  m := by
  induction l <;> first | grind [sumMappedPages] | grind (splits := 20) [sumMappedPages, Option.isSome]
theorem NoDupSlotIds_n_hh (l : List EarlySlot) : (NoDupSlotIds l) ↔ (l.map (·.slotId)).Nodup := by
  induction l with
  | nil => simp [NoDupSlotIds]
  | cons a0 t ih => simp only [NoDupSlotIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupSlotIds_ap_id (a : EarlySlot) (l : List EarlySlot) (h : NoDupSlotIds l) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : NoDupSlotIds (l ++ [a]) := by
  rw [NoDupSlotIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updSlot_slotId_s_hh (sid : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf_fn : ∀ x, (fn x).slotId = x.slotId) : ((updSlot sid fn l).map (·.slotId)).Sublist (l.map (·.slotId)) := by
  induction l with
  | nil => simp [updSlot]
  | cons a0 t ih =>
    simp only [updSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupSlotIds_updSlot_id (sid : Nat) (fn : EarlySlot → EarlySlot) (l : List EarlySlot) (hf_fn : ∀ x, (fn x).slotId = x.slotId) (h : NoDupSlotIds l) : NoDupSlotIds (updSlot sid fn l) := by
  rw [NoDupSlotIds_n_hh] at h ⊢; exact h.sublist (updSlot_slotId_s_hh sid fn l hf_fn)
theorem countMapped_findSlot_fle  (k0 : Nat) (l0 : List EarlySlot) (e0 : EarlySlot) (h : findSlot k0 l0 = some e0) : (if e0.mapped then 1 else 0) ≤ countMapped l0 := by
  induction l0 with
  | nil => simp [findSlot] at h
  | cons a0 t0 ih =>
    simp only [findSlot] at h; split at h
    · cases h; simp only [countMapped]; omega
    · have := ih h; simp only [countMapped]; omega
theorem sumMappedPages_findSlot_fle  (k0 : Nat) (l0 : List EarlySlot) (e0 : EarlySlot) (h : findSlot k0 l0 = some e0) : (if e0.mapped then e0.nrPages else 0) ≤ sumMappedPages l0 := by
  induction l0 with
  | nil => simp [findSlot] at h
  | cons a0 t0 ih =>
    simp only [findSlot] at h; split at h
    · cases h; simp only [sumMappedPages]; omega
    · have := ih h; simp only [sumMappedPages]; omega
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
theorem NoDupSlotIds_EarlySlot_slotId_uq_hh (l : List EarlySlot) (hn : NoDupSlotIds l) (x y : EarlySlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.slotId = y.slotId) : x = y := by
  rw [NoDupSlotIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updSlot_yw (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (x : EarlySlot) (h : x ∈ updSlot sid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSlot] at h
  | cons a0 t ih => simp only [updSlot] at h; grind
theorem updSlot_yz_hh (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (h : ∀ y ∈ l, y.slotId ≠ sid0) : updSlot sid0 fn0 l = l := by
  induction l with
  | nil => simp [updSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updSlot, *]
theorem updSlot_slotId_yk_hh (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : (l.map (·.slotId)).Nodup) (x : EarlySlot) (h : x ∈ updSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSlot] at h
  | cons a0 t ih => have hz := updSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updSlot] at h; grind
theorem countMapped_updSlot_ym_hh  (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : (l.map (·.slotId)).Nodup) (hm : e ∈ l) (hk : e.slotId = sid0) : countMapped  (updSlot sid0 fn0 l) + countMapped  [e] = countMapped  l + countMapped  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSlot, countMapped, w, hk]; try omega
    · have := i g; have c : ¬ (a0.slotId = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSlot, countMapped, c] at *; omega
theorem countMapped_updSlot_NoDupSlotIds_yp_hh  (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : NoDupSlotIds l) (hm : e ∈ l) (hk : e.slotId = sid0) : countMapped  (updSlot sid0 fn0 l) + countMapped  [e] = countMapped  l + countMapped  [fn0 e] := by
  rw [NoDupSlotIds_n_hh] at hn; exact countMapped_updSlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countMapped_updSlot_NoDupSlotIds_yp_hh => countMapped  (updSlot sid0 fn0 l), e ∈ l
theorem sumMappedPages_updSlot_ym_hh  (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : (l.map (·.slotId)).Nodup) (hm : e ∈ l) (hk : e.slotId = sid0) : sumMappedPages  (updSlot sid0 fn0 l) + sumMappedPages  [e] = sumMappedPages  l + sumMappedPages  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSlot, sumMappedPages, w, hk]; try omega
    · have := i g; have c : ¬ (a0.slotId = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSlot, sumMappedPages, c] at *; omega
theorem sumMappedPages_updSlot_NoDupSlotIds_yp_hh  (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e : EarlySlot) (hn : NoDupSlotIds l) (hm : e ∈ l) (hk : e.slotId = sid0) : sumMappedPages  (updSlot sid0 fn0 l) + sumMappedPages  [e] = sumMappedPages  l + sumMappedPages  [fn0 e] := by
  rw [NoDupSlotIds_n_hh] at hn; exact sumMappedPages_updSlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumMappedPages_updSlot_NoDupSlotIds_yp_hh => sumMappedPages  (updSlot sid0 fn0 l), e ∈ l
theorem updSlot_findSlot_fs (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) : findSlot sid0 (updSlot sid0 fn0 l) = (findSlot sid0 l).map fn0 := by
  induction l with
  | nil => simp [updSlot, findSlot]
  | cons a0 t ih => by_cases c : a0.slotId = sid0 <;> simp [updSlot, findSlot, c, hf, ih]
theorem updSlot_findSlot_fo (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (j : Nat) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hj : j ≠ sid0) : findSlot j (updSlot sid0 fn0 l) = findSlot j l := by
  induction l with
  | nil => simp [updSlot, findSlot]
  | cons a0 t ih => by_cases c : a0.slotId = sid0 <;> by_cases c2 : a0.slotId = j <;> first | (simp [updSlot, findSlot, c, c2, hf, ih]; done) | (simp [updSlot, findSlot, c, c2, hf, ih] <;> simp_all; done) | grind [updSlot, findSlot]
theorem updSlot_NoDupSlotIds_yi_hh (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (y : EarlySlot) (hn : NoDupSlotIds l) (h : y ∈ l) : (y ∈ updSlot sid0 fn0 l ∧ y.slotId ≠ sid0) ∨ (fn0 y ∈ updSlot sid0 fn0 l ∧ y.slotId = sid0) := by
  rw [NoDupSlotIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.slotId = sid0
      · exact Or.inr ⟨by simp [updSlot, c], c⟩
      · exact Or.inl ⟨by simp [updSlot, c], c⟩
    · by_cases c : a0.slotId = sid0
      · have e : y.slotId ≠ sid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updSlot, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updSlot, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updSlot, c, q.1], q.2⟩
grind_pattern updSlot_NoDupSlotIds_yi_hh => updSlot sid0 fn0 l, y ∈ l
theorem updSlot_NoDupSlotIds_ye_hh (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (e x : EarlySlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : NoDupSlotIds l) (hm : e ∈ l) (hk : e.slotId = sid0) (h : x ∈ updSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupSlotIds_n_hh] at q
  rcases updSlot_slotId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupSlotIds_EarlySlot_slotId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updSlot_NoDupSlotIds_ye_hh => x ∈ updSlot sid0 fn0 l, e ∈ l
theorem updSlot_NoDupSlotIds_yk (sid0 : Nat) (fn0 : EarlySlot → EarlySlot) (l : List EarlySlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : NoDupSlotIds l) (x : EarlySlot) (h : x ∈ updSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  rw [NoDupSlotIds_n_hh] at hn; exact updSlot_slotId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSlot_pk_hh (sid0 : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findSlot sid0 l = some e) : e ∈ l ∧ (e.slotId == sid0) := by
  induction l generalizing e with
  | nil => simp [findSlot] at h
  | cons a0 t ih => first | grind [findSlot] | (simp only [findSlot] at h; (repeat' split at h) <;> grind)
grind_pattern findSlot_pk_hh => findSlot sid0 l, some e
theorem findSlot_pk (sid0 : Nat) (l : List EarlySlot) (e : EarlySlot) (h : findSlot sid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSlot] at h
  | cons a0 t ih => first | grind [findSlot] | (simp only [findSlot] at h; (repeat' split at h) <;> grind)
theorem countMapped_ml_hh  (l : List EarlySlot) (e : EarlySlot) (h : e ∈ l) : countMapped  [e] ≤ countMapped  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countMapped]; omega
                    · have := ih g; simp only [countMapped] at *; omega
grind_pattern countMapped_ml_hh => countMapped  l, e ∈ l
theorem sumMappedPages_ml_hh  (l : List EarlySlot) (e : EarlySlot) (h : e ∈ l) : sumMappedPages  [e] ≤ sumMappedPages  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMappedPages]; omega
                    · have := ih g; simp only [sumMappedPages] at *; omega
grind_pattern sumMappedPages_ml_hh => sumMappedPages  l, e ∈ l
theorem NoDupSlotIds_pw_hh (l : List EarlySlot) : NoDupSlotIds l ↔ l.Pairwise (fun uu vv => uu.slotId ≠ vv.slotId) := by
  induction l with
  | nil => simp [NoDupSlotIds]
  | cons a t ih => first | (simp only [NoDupSlotIds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupSlotIds]
    | cons c u =>
      simp only [NoDupSlotIds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupSlotIds_sl_hh (l m : List EarlySlot) (h : m.Sublist l) (h2 : NoDupSlotIds l) : NoDupSlotIds m := by
  rw [NoDupSlotIds_pw_hh] at *; exact h2.sublist h
theorem NoDupSlotIds_tail_sq (l : List EarlySlot) (h : NoDupSlotIds l) : NoDupSlotIds l.tail := NoDupSlotIds_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupSlotIds_dropLast_sq (l : List EarlySlot) (h : NoDupSlotIds l) : NoDupSlotIds l.dropLast := NoDupSlotIds_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem ff (l : List EarlySlot) : ∀ k, findFreeSlot l = some k → ∃ x ∈ l, x.slotId = k ∧ x.mapped = false := by
  induction l with
  | nil => intro k h; simp [findFreeSlot] at h
  | cons a t ih => intro k h; simp only [findFreeSlot] at h; split at h
                   · rename_i c; cases h; exact ⟨a, by simp, rfl, by simpa using c⟩
                   · obtain ⟨x, h1, h2⟩ := ih k h; exact ⟨x, by simp [h1], h2⟩
theorem ni (l : List EarlySlot) : NoDupSlotIds l ↔ (l.map (fun x => x.slotId)).Nodup := by
  induction l with
  | nil => simp [NoDupSlotIds]
  | cons a t ih => simp only [NoDupSlotIds, List.map_cons, List.nodup_cons, ih]; try simp; try (intro _; constructor <;> intro q x hx e <;> exact q x hx e.symm)
theorem cu (k n : Nat) (l : List EarlySlot) (hn : (l.map (fun x => x.slotId)).Nodup) (h : ∃ x ∈ l, x.slotId = k ∧ x.mapped = false) : countMapped (updSlot k (fun x => { slotId := x.slotId, nrPages := n, mapped := true }) l) = countMapped l + 1 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; obtain ⟨x, h1, h2, h3⟩ := h
    by_cases c : a.slotId = k
    · have : x = a := by
        rcases List.mem_cons.1 h1 with g | g
        · exact g
        · exact absurd (List.mem_map.2 ⟨x, g, by rw [h2, c]⟩) hn.1
      subst this; simp [updSlot, countMapped, c, h3]; omega
    · have := ih hn.2 ⟨x, by rcases List.mem_cons.1 h1 with g | g; subst g; exact absurd h2 c; exact g, h2, h3⟩
      simp [updSlot, countMapped, c, this]; omega
theorem cl (l : List EarlySlot) : countMapped l ≤ l.length := by
  induction l with
  | nil => simp [countMapped]
  | cons a t ih => simp only [countMapped, List.length_cons]; split <;> omega
theorem ul (k : Nat) (f : EarlySlot → EarlySlot) (l : List EarlySlot) : (updSlot k f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updSlot]; split <;> simp [ih]
theorem sr (k m : Nat) (l : List EarlySlot) (x : EarlySlot) (h : findSlot k l = some x) (hx : x.mapped = true) (hb : ∀ y ∈ l, y.mapped = true → y.nrPages ≤ m) : sumMappedPages l - x.nrPages ≤ (countMapped l - 1) * m ∧ x.nrPages ≤ sumMappedPages l ∧ 1 ≤ countMapped l := by
  have b : ∀ t : List EarlySlot, (∀ y ∈ t, y.mapped = true → y.nrPages ≤ m) → sumMappedPages t ≤ countMapped t * m := by
    intro t; induction t with
    | nil => intro _; simp [sumMappedPages]
    | cons a t ih => intro hb; have i := ih (fun y hy => hb y (by simp [hy])); have j := hb a (by simp); simp only [sumMappedPages, countMapped]
                     split
                     · rename_i c; have := j c; rw [Nat.add_mul]; omega
                     · simpa using i
  induction l with
  | nil => simp [findSlot] at h
  | cons a t ih =>
    have hb2 : ∀ y ∈ t, y.mapped = true → y.nrPages ≤ m := fun y hy => hb y (by simp [hy])
    simp only [findSlot] at h; split at h
    · cases h; have := b t hb2; simp [sumMappedPages, countMapped, hx]; exact this
    · have i := ih h hb2; have j := hb a (by simp); simp only [sumMappedPages, countMapped]; split
      · rename_i c; have := j c; have e : 1 + countMapped t - 1 = (countMapped t - 1) + 1 := by omega
        rw [e, Nat.add_mul]; omega
      · simp only [Nat.zero_add]; exact i
theorem su (k n : Nat) (l : List EarlySlot) (hn : (l.map (fun x => x.slotId)).Nodup) (h : ∃ x ∈ l, x.slotId = k ∧ x.mapped = false) : sumMappedPages (updSlot k (fun x => { slotId := x.slotId, nrPages := n, mapped := true }) l) = sumMappedPages l + n := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; obtain ⟨x, h1, h2, h3⟩ := h
    by_cases c : a.slotId = k
    · have : x = a := by
        rcases List.mem_cons.1 h1 with g | g
        · exact g
        · exact absurd (List.mem_map.2 ⟨x, g, by rw [h2, c]⟩) hn.1
      subst this; simp [updSlot, sumMappedPages, c, h3]; omega
    · have := ih hn.2 ⟨x, by rcases List.mem_cons.1 h1 with g | g; subst g; exact absurd h2 c; exact g, h2, h3⟩
      simp [updSlot, sumMappedPages, c, this]; omega
theorem fnn (l : List EarlySlot) (h : countMapped l = l.length) : findFreeSlot l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => have := cl t; simp only [countMapped, List.length_cons] at h; simp only [findFreeSlot]; split at h
                   · rename_i c; simp only [c]; exact ih (by omega)
                   · omega
--nohint su
--nohint fnn
--nohint ff
--nohint ni
--nohint cu
--nohint cl
--nohint ul
--nohint sr

set_option maxHeartbeats 0 in
theorem step_ok (s : EarlyIoremapState) (op : EarlyIoremapOp) (h : ValidEarlyIoremap s) : ValidEarlyIoremap (stepEarlyIoremap s op) := by
  simp only [ValidEarlyIoremap] at h
  cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEarlyIoremap]); (repeat' apply And.intro)))
  · grind [findFreeSlot, updSlot, updSlot_length, updSlot_yw]
  · grind [findFreeSlot, updSlot, NoDupSlotIds, updSlot_length, NoDupSlotIds_updSlot, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, updSlot_yw, updSlot_NoDupSlotIds_yk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]
  · grind [findFreeSlot, updSlot, updSlot_length, updSlot_yw]
  · rw [cu _ _ _ ((ni _).1 h.2.1) (ff _ _ (by assumption)), h.2.2.2.1]
  · rw [su _ _ _ ((ni _).1 h.2.1) (ff _ _ (by assumption)), h.2.2.2.2.1]
  · rename_i k _; have q := cu k 0 _ ((ni _).1 h.2.1) (ff _ _ (by assumption)); have r := cl (updSlot k (fun x => { slotId := x.slotId, nrPages := 0, mapped := true }) s.slots); rw [q, ul, h.1, ← h.2.2.2.1] at r; exact r
  · grind [findFreeSlot]
  · omega
  · grind [findSlot, updSlot, findSlot_mem, findSlot_none, findSlot_isNone, updSlot_mem, updSlot_same, updSlot_other, updSlot_length, findSlot_gs, findSlot_gn, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updSlot, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, updSlot_length, NoDupSlotIds_updSlot, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]
  · grind [findSlot, updSlot, findSlot_mem, findSlot_none, findSlot_isNone, updSlot_mem, updSlot_same, updSlot_other, updSlot_length, findSlot_gs, findSlot_gn, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updSlot, countMapped, findSlot_mem, findSlot_none, findSlot_isNone, updSlot_mem, updSlot_same, updSlot_other, countMapped_updSlot, countMapped_findSlot_le, updSlot_length, countMapped_append, findSlot_gs, findSlot_gn, countMapped_app_add, countMapped_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, findSlot_pk]
  · grind [findSlot, updSlot, sumMappedPages, findSlot_mem, findSlot_none, findSlot_isNone, updSlot_mem, updSlot_same, updSlot_other, sumMappedPages_updSlot, sumMappedPages_findSlot_le, updSlot_length, sumMappedPages_append, findSlot_gs, findSlot_gn, sumMappedPages_app_add, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, findSlot_pk]
  · omega
  · rw [h.2.2.2.2.1, h.2.2.2.1]; exact (sr _ _ _ _ (by assumption) (by simp_all) (fun y hy c => ((h.2.2.1 y hy).2.1 c).2)).1
  · grind [findSlot, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, findSlot_gs, findSlot_gn, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_findSlot_fs, updSlot_findSlot_fo, findSlot_pk]
theorem run_ok (ops : List EarlyIoremapOp) : ∀ s, ValidEarlyIoremap s → ValidEarlyIoremap (runEarlyIoremap s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidEarlyIoremap (initEarlyIoremap ) := by
  first | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; done) | grind [ValidEarlyIoremap, initEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq] | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; omega)
theorem reach_ok  (ops : List EarlyIoremapOp) : ValidEarlyIoremap (runEarlyIoremap (initEarlyIoremap ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runEarlyIoremap (initEarlyIoremap ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; done) | grind [ValidEarlyIoremap, initEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq] | (simp [ValidEarlyIoremap, initEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; omega))
  · (simp_all [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupSlotIds, ValidEarlyIoremap, earlyIoremapWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; done)
  · (simp_all [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupSlotIds, ValidEarlyIoremap, earlyIoremapWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; done)
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runEarlyIoremap]; done)
       | cons op t ih =>
         simp only [runEarlyIoremap] at *
         apply ih <;> (cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidEarlyIoremap, Option.isSome, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · rename_i s n v a b c d
    have e := fnn s.slots (by rw [← v.2.2.2.1, d, v.1]); have p : (n == 0 || decide (s.maxPagesPerSlot < n)) = false := by simp; omega
    simp only [stepEarlyIoremap, a, p, e]; rfl
  · rename_i s n v a b c d
    have e := fnn s.slots (by rw [← v.2.2.2.1, d, v.1]); have p : (n == 0 || decide (s.maxPagesPerSlot < n)) = false := by simp; omega
    simp only [stepEarlyIoremap, a, p, e]; rfl
  · (simp_all [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupSlotIds, ValidEarlyIoremap, earlyIoremapWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; done)
  · (simp_all [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, initEarlyIoremap, stepEarlyIoremap, runEarlyIoremap, NoDupSlotIds, ValidEarlyIoremap, earlyIoremapWitnessTrace, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]; done)
  · grind [ValidEarlyIoremap, stepEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]
  · grind [ValidEarlyIoremap, stepEarlyIoremap, mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepEarlyIoremap]) <;> (repeat' split) <;> first | rfl | grind [mkInitSlots, findFreeSlot, findSlot, updSlot, countMapped, sumMappedPages, NoDupSlotIds, findSlot_mem, findSlot_none, findSlot_isNone, findSlot_uniq, updSlot_mem, updSlot_same, updSlot_other, updSlot_memk, countMapped_updSlot, sumMappedPages_updSlot, countMapped_findSlot_le, sumMappedPages_findSlot_le, updSlot_length, NoDupSlotIds_updSlot, countMapped_append, sumMappedPages_append, NoDupSlotIds_append, NoDupSlotIds_cat_slotId, findSlot_gs, findSlot_gn, countMapped_app_add, sumMappedPages_app_add, NoDupSlotIds_ap_id, NoDupSlotIds_updSlot_id, countMapped_findSlot_fle, sumMappedPages_findSlot_fle, updSlot_yw, updSlot_findSlot_fs, updSlot_findSlot_fo, updSlot_NoDupSlotIds_yk, findSlot_pk, NoDupSlotIds_tail_sq, NoDupSlotIds_dropLast_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
