/-
  AutoPrize (autoprize.org), problem linux-mm-page-writeback-bg-dirty-hysteresis-bdi-ratelimit
  Accepted 2026-12-31, proof id 61223, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBdi_mem (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : e ∈ l ∧ e.bdiId = k := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem findBdi_none (k : Nat) (l : List BdiWb) (h : findBdi k l = none) : ∀ e ∈ l, e.bdiId ≠ k := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem findBdi_isNone (k : Nat) (l : List BdiWb) (h : (findBdi k l).isSome = false) : findBdi k l = none := by
  induction l <;> first | grind [findBdi, Option.isSome] | grind (splits := 20) [findBdi, Option.isSome, Option.isSome]
theorem sumBdiDirty_findBdi_le (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : (e.dirtyPages) ≤ sumBdiDirty l := by
  induction l <;> first | grind [findBdi, sumBdiDirty] | grind (splits := 20) [findBdi, sumBdiDirty, Option.isSome]
theorem sumBdiWb_findBdi_le (k : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi k l = some e) : (e.writebackPages) ≤ sumBdiWb l := by
  induction l <;> first | grind [findBdi, sumBdiWb] | grind (splits := 20) [findBdi, sumBdiWb, Option.isSome]
theorem sumBdiDirty_append (l m : List BdiWb) : sumBdiDirty (l ++ m) = sumBdiDirty l + sumBdiDirty m := by
  induction l <;> first | grind [sumBdiDirty] | grind (splits := 20) [sumBdiDirty, Option.isSome]
theorem sumBdiWb_append (l m : List BdiWb) : sumBdiWb (l ++ m) = sumBdiWb l + sumBdiWb m := by
  induction l <;> first | grind [sumBdiWb] | grind (splits := 20) [sumBdiWb, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateBdi_len_le (bid : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) : (updateBdi bid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateBdi] | grind (splits := 20) [updateBdi, Option.isSome]
theorem updateBdi_len_eq (bid : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) : (updateBdi bid fn l).length = l.length := by
  induction l <;> first | grind [updateBdi] | grind (splits := 20) [updateBdi, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findBdi_gs (bid : Nat) (l : List BdiWb) (x : BdiWb) (h : findBdi bid l = some x) : x ∈ l ∧ (x.bdiId == bid) := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem findBdi_gn (bid : Nat) (l : List BdiWb) (h : findBdi bid l = none) : ∀ x ∈ l, ¬(x.bdiId == bid) := by
  induction l <;> first | grind [findBdi] | grind (splits := 20) [findBdi, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumBdiDirty_app_add  (l m : List BdiWb) : sumBdiDirty  (l ++ m) = sumBdiDirty  l + sumBdiDirty  m := by
  induction l <;> first | grind [sumBdiDirty] | grind (splits := 20) [sumBdiDirty, Option.isSome]
theorem sumBdiWb_app_add  (l m : List BdiWb) : sumBdiWb  (l ++ m) = sumBdiWb  l + sumBdiWb  m := by
  induction l <;> first | grind [sumBdiWb] | grind (splits := 20) [sumBdiWb, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_bdiId_ap_id (a : BdiWb) (l : List BdiWb) (h : NoDupNat (l.map (·.bdiId))) (h2 : ∀ x ∈ l, x.bdiId ≠ a.bdiId) : NoDupNat ((l ++ [a]).map (·.bdiId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateBdi_bdiId_s_hh (bid : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (hf_fn : ∀ x, (fn x).bdiId = x.bdiId) : ((updateBdi bid fn l).map (·.bdiId)).Sublist (l.map (·.bdiId)) := by
  induction l with
  | nil => simp [updateBdi]
  | cons a0 t ih =>
    simp only [updateBdi, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_bdiId_updateBdi_id (bid : Nat) (fn : BdiWb → BdiWb) (l : List BdiWb) (hf_fn : ∀ x, (fn x).bdiId = x.bdiId) (h : NoDupNat (l.map (·.bdiId))) : NoDupNat ((updateBdi bid fn l).map (·.bdiId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateBdi_bdiId_s_hh bid fn l hf_fn)
theorem sumBdiDirty_findBdi_fle  (k0 : Nat) (l0 : List BdiWb) (e0 : BdiWb) (h : findBdi k0 l0 = some e0) : e0.dirtyPages ≤ sumBdiDirty l0 := by
  induction l0 with
  | nil => simp [findBdi] at h
  | cons a0 t0 ih =>
    simp only [findBdi] at h; split at h
    · cases h; simp only [sumBdiDirty]; omega
    · have := ih h; simp only [sumBdiDirty]; omega
theorem sumBdiWb_findBdi_fle  (k0 : Nat) (l0 : List BdiWb) (e0 : BdiWb) (h : findBdi k0 l0 = some e0) : e0.writebackPages ≤ sumBdiWb l0 := by
  induction l0 with
  | nil => simp [findBdi] at h
  | cons a0 t0 ih =>
    simp only [findBdi] at h; split at h
    · cases h; simp only [sumBdiWb]; omega
    · have := ih h; simp only [sumBdiWb]; omega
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
theorem NoDupNat_BdiWb_bdiId_uq_hh (l : List BdiWb) (hn : NoDupNat (l.map (·.bdiId))) (x y : BdiWb) (hx : x ∈ l) (hy : y ∈ l) (e : x.bdiId = y.bdiId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BdiWb_bdiId_ax_hh (l : List BdiWb) (a : BdiWb) (hn : NoDupNat (l.map (·.bdiId))) (h : ∀ y ∈ l, y.bdiId ≠ a.bdiId) : NoDupNat ((l ++ [a]).map (·.bdiId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateBdi_yw (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (x : BdiWb) (h : x ∈ updateBdi bid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.bdiId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBdi] at h
  | cons a0 t ih => simp only [updateBdi] at h; grind
theorem updateBdi_yz_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (h : ∀ y ∈ l, y.bdiId ≠ bid0) : updateBdi bid0 fn0 l = l := by
  induction l with
  | nil => simp [updateBdi]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateBdi, *]
theorem updateBdi_bdiId_yk_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hn : (l.map (·.bdiId)).Nodup) (x : BdiWb) (h : x ∈ updateBdi bid0 fn0 l) : (x ∈ l ∧ x.bdiId ≠ bid0) ∨ ∃ y ∈ l, y.bdiId = bid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBdi] at h
  | cons a0 t ih => have hz := updateBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateBdi] at h; grind
theorem sumBdiDirty_updateBdi_ym_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : (l.map (·.bdiId)).Nodup) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumBdiDirty  (updateBdi bid0 fn0 l) + sumBdiDirty  [e] = sumBdiDirty  l + sumBdiDirty  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateBdi, sumBdiDirty, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bdiId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateBdi, sumBdiDirty, c] at *; omega
theorem sumBdiDirty_updateBdi_NoDupNat_yp_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : NoDupNat (l.map (·.bdiId))) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumBdiDirty  (updateBdi bid0 fn0 l) + sumBdiDirty  [e] = sumBdiDirty  l + sumBdiDirty  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumBdiDirty_updateBdi_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumBdiDirty_updateBdi_NoDupNat_yp_hh => sumBdiDirty  (updateBdi bid0 fn0 l), e ∈ l
theorem sumBdiWb_updateBdi_ym_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : (l.map (·.bdiId)).Nodup) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumBdiWb  (updateBdi bid0 fn0 l) + sumBdiWb  [e] = sumBdiWb  l + sumBdiWb  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateBdi, sumBdiWb, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bdiId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateBdi, sumBdiWb, c] at *; omega
theorem sumBdiWb_updateBdi_NoDupNat_yp_hh  (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e : BdiWb) (hn : NoDupNat (l.map (·.bdiId))) (hm : e ∈ l) (hk : e.bdiId = bid0) : sumBdiWb  (updateBdi bid0 fn0 l) + sumBdiWb  [e] = sumBdiWb  l + sumBdiWb  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumBdiWb_updateBdi_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumBdiWb_updateBdi_NoDupNat_yp_hh => sumBdiWb  (updateBdi bid0 fn0 l), e ∈ l
theorem updateBdi_findBdi_fs (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) : findBdi bid0 (updateBdi bid0 fn0 l) = (findBdi bid0 l).map fn0 := by
  induction l with
  | nil => simp [updateBdi, findBdi]
  | cons a0 t ih => by_cases c : a0.bdiId = bid0 <;> simp [updateBdi, findBdi, c, hf, ih]
theorem updateBdi_findBdi_fo (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (j : Nat) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hj : j ≠ bid0) : findBdi j (updateBdi bid0 fn0 l) = findBdi j l := by
  induction l with
  | nil => simp [updateBdi, findBdi]
  | cons a0 t ih => by_cases c : a0.bdiId = bid0 <;> by_cases c2 : a0.bdiId = j <;> first | (simp [updateBdi, findBdi, c, c2, hf, ih]; done) | (simp [updateBdi, findBdi, c, c2, hf, ih] <;> simp_all; done) | grind [updateBdi, findBdi]
theorem updateBdi_NoDupNat_yi_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (y : BdiWb) (hn : NoDupNat (l.map (·.bdiId))) (h : y ∈ l) : (y ∈ updateBdi bid0 fn0 l ∧ y.bdiId ≠ bid0) ∨ (fn0 y ∈ updateBdi bid0 fn0 l ∧ y.bdiId = bid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateBdi_yz_hh bid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.bdiId = bid0
      · exact Or.inr ⟨by simp [updateBdi, c], c⟩
      · exact Or.inl ⟨by simp [updateBdi, c], c⟩
    · by_cases c : a0.bdiId = bid0
      · have e : y.bdiId ≠ bid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateBdi, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateBdi, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateBdi, c, q.1], q.2⟩
grind_pattern updateBdi_NoDupNat_yi_hh => updateBdi bid0 fn0 l, y ∈ l
theorem updateBdi_NoDupNat_ye_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (e x : BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hn : NoDupNat (l.map (·.bdiId))) (hm : e ∈ l) (hk : e.bdiId = bid0) (h : x ∈ updateBdi bid0 fn0 l) : (x ∈ l ∧ x.bdiId ≠ bid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateBdi_bdiId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_BdiWb_bdiId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateBdi_NoDupNat_ye_hh => x ∈ updateBdi bid0 fn0 l, e ∈ l
theorem updateBdi_NoDupNat_yk (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (hf : ∀ y, (fn0 y).bdiId = y.bdiId) (hn : NoDupNat (l.map (·.bdiId))) (x : BdiWb) (h : x ∈ updateBdi bid0 fn0 l) : (x ∈ l ∧ x.bdiId ≠ bid0) ∨ ∃ y ∈ l, y.bdiId = bid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateBdi_bdiId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findBdi_pk_hh (bid0 : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi bid0 l = some e) : e ∈ l ∧ (e.bdiId == bid0) := by
  induction l generalizing e with
  | nil => simp [findBdi] at h
  | cons a0 t ih => first | grind [findBdi] | (simp only [findBdi] at h; (repeat' split at h) <;> grind)
grind_pattern findBdi_pk_hh => findBdi bid0 l, some e
theorem findBdi_pk (bid0 : Nat) (l : List BdiWb) (e : BdiWb) (h : findBdi bid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBdi] at h
  | cons a0 t ih => first | grind [findBdi] | (simp only [findBdi] at h; (repeat' split at h) <;> grind)
theorem sumBdiDirty_ml_hh  (l : List BdiWb) (e : BdiWb) (h : e ∈ l) : sumBdiDirty  [e] ≤ sumBdiDirty  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBdiDirty]; omega
                    · have := ih g; simp only [sumBdiDirty] at *; omega
grind_pattern sumBdiDirty_ml_hh => sumBdiDirty  l, e ∈ l
theorem sumBdiWb_ml_hh  (l : List BdiWb) (e : BdiWb) (h : e ∈ l) : sumBdiWb  [e] ≤ sumBdiWb  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumBdiWb]; omega
                    · have := ih g; simp only [sumBdiWb] at *; omega
grind_pattern sumBdiWb_ml_hh => sumBdiWb  l, e ∈ l
theorem updateBdi_mp_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) : updateBdi bid0 fn0 l = l.map (fun y => (if y.bdiId == bid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateBdi, List.map_cons, ih]
theorem updateBdi_mp_e_hh (bid0 : Nat) (fn0 : BdiWb → BdiWb) (l : List BdiWb) (x : BdiWb) (h : x ∈ updateBdi bid0 fn0 l) : ∃ y ∈ l, x = (if y.bdiId == bid0 then fn0 y else y) := by
  rw [updateBdi_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateBdi_mp_e_hh => x ∈ updateBdi bid0 fn0 l
--auto
theorem ini (a b d : Nat) (l : List (Nat × Nat × Nat × Nat × Nat)) (h1 : 0 < b) (h2 : b < d) (h3 : d ≤ a) (h4 : NoDupNat (l.map (·.1))) (h5 : ∀ x ∈ l, x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 100 ∧ 1 ≤ x.2.2.2.1 ∧ 1 ≤ x.2.2.2.2) : ValidWb (initWb a b d l) := by
  refine ⟨h1, h2, h3, rfl, by simp only [initWb]; omega, by simp only [initWb]; omega, ?_, ?_, ?_, fun x m => ?_⟩
  · have : (initWb a b d l).bdis.map (·.bdiId) = l.map (·.1) := by simp only [initWb]; rw [List.map_map]; exact List.map_congr_left fun x _ => rfl
    rw [this]; exact h4
  · simp only [initWb]; clear h4 h5; induction l with
    | nil => rfl
    | cons x t ih => simp only [List.map_cons, sumBdiDirty, ← ih]
  · simp only [initWb]; clear h4 h5; induction l with
    | nil => rfl
    | cons x t ih => simp only [List.map_cons, sumBdiWb, ← ih]
  · obtain ⟨y, m, q⟩ := List.mem_map.1 m; have w := h5 y m; rw [← q]; exact ⟨w.2.2.1, w.2.2.2, w.2.2.2, Nat.le_refl _, w.1, w.2.1⟩
--nohint ini


set_option maxHeartbeats 0 in
theorem step_ok (s : WritebackState) (op : WbOp) (h : ValidWb s) : ValidWb (stepWb s op) := by
  simp only [ValidWb] at h
  cases op <;> (try simp only [stepWb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWb]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupNat, findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiDirty, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiDirty_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiDirty_app_add, sumBdiDirty_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiWb_findBdi_le, sumBdiWb_append, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, sumBdiWb_app_add, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
  · grind [findBdi, updateBdi, findBdi_mem, findBdi_none, findBdi_isNone, updateBdi_len_le, updateBdi_len_eq, findBdi_gs, findBdi_gn, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, findBdi_pk]
theorem run_ok (ops : List WbOp) : ∀ s, ValidWb s → ValidWb (runWb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b c d e; exact run_ok _ _ (ini _ _ _ _ a b c d e)
  · (simp_all [NoDupNat, findBdi, updateBdi, sumBdiDirty, sumBdiWb, initWb, stepWb, runWb, ValidWb, wbWitness, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiWb_findBdi_le, sumBdiDirty_append, sumBdiWb_append, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBdiDirty_app_add, sumBdiWb_app_add, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, sumBdiDirty_findBdi_fle, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]; done)
  · (simp_all [NoDupNat, findBdi, updateBdi, sumBdiDirty, sumBdiWb, initWb, stepWb, runWb, ValidWb, wbWitness, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiWb_findBdi_le, sumBdiDirty_append, sumBdiWb_append, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBdiDirty_app_add, sumBdiWb_app_add, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, sumBdiDirty_findBdi_fle, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]; done)
  · grind [ValidWb, stepWb, NoDupNat, findBdi, updateBdi, sumBdiDirty, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiWb_findBdi_le, sumBdiDirty_append, sumBdiWb_append, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBdiDirty_app_add, sumBdiWb_app_add, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, sumBdiDirty_findBdi_fle, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [ValidWb, stepWb, NoDupNat, findBdi, updateBdi, sumBdiDirty, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiWb_findBdi_le, sumBdiDirty_append, sumBdiWb_append, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBdiDirty_app_add, sumBdiWb_app_add, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, sumBdiDirty_findBdi_fle, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · grind [ValidWb, stepWb, NoDupNat, findBdi, updateBdi, sumBdiDirty, sumBdiWb, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiWb_findBdi_le, sumBdiDirty_append, sumBdiWb_append, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBdiDirty_app_add, sumBdiWb_app_add, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, sumBdiDirty_findBdi_fle, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]
  · (simp_all [NoDupNat, findBdi, updateBdi, sumBdiDirty, sumBdiWb, initWb, stepWb, runWb, ValidWb, wbWitness, findBdi_mem, findBdi_none, findBdi_isNone, sumBdiDirty_findBdi_le, sumBdiWb_findBdi_le, sumBdiDirty_append, sumBdiWb_append, NoDupNat_append, updateBdi_len_le, updateBdi_len_eq, NoDupNat_app, NoDupNat_cat, findBdi_gs, findBdi_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumBdiDirty_app_add, sumBdiWb_app_add, NoDupNat_bdiId_ap_id, NoDupNat_bdiId_updateBdi_id, sumBdiDirty_findBdi_fle, sumBdiWb_findBdi_fle, updateBdi_yw, updateBdi_findBdi_fs, updateBdi_findBdi_fo, updateBdi_NoDupNat_yk, findBdi_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
