/-
  AutoPrize (autoprize.org), problem linux-irq-domain-hwirq-virq-bijection
  Accepted 2026-12-31, proof id 60117, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findByHwirq_mem (k : Nat) (l : List IrqMap) (e : IrqMap) (h : findByHwirq k l = some e) : e ∈ l ∧ e.hwirq = k := by
  induction l <;> first | grind [findByHwirq] | grind (splits := 20) [findByHwirq, Option.isSome]
theorem findByHwirq_none (k : Nat) (l : List IrqMap) (h : findByHwirq k l = none) : ∀ e ∈ l, e.hwirq ≠ k := by
  induction l <;> first | grind [findByHwirq] | grind (splits := 20) [findByHwirq, Option.isSome]
theorem findByHwirq_isNone (k : Nat) (l : List IrqMap) (h : (findByHwirq k l).isSome = false) : findByHwirq k l = none := by
  induction l <;> first | grind [findByHwirq, Option.isSome] | grind (splits := 20) [findByHwirq, Option.isSome, Option.isSome]
theorem countActivated_findByHwirq_le (k : Nat) (l : List IrqMap) (e : IrqMap) (h : findByHwirq k l = some e) : ((if e.activated then 1 else 0)) ≤ countActivated l := by
  induction l <;> first | grind [findByHwirq, countActivated] | grind (splits := 20) [findByHwirq, countActivated, Option.isSome]
theorem findByVirq_mem (k : Nat) (l : List IrqMap) (e : IrqMap) (h : findByVirq k l = some e) : e ∈ l ∧ e.virq = k := by
  induction l <;> first | grind [findByVirq] | grind (splits := 20) [findByVirq, Option.isSome]
theorem findByVirq_none (k : Nat) (l : List IrqMap) (h : findByVirq k l = none) : ∀ e ∈ l, e.virq ≠ k := by
  induction l <;> first | grind [findByVirq] | grind (splits := 20) [findByVirq, Option.isSome]
theorem findByVirq_isNone (k : Nat) (l : List IrqMap) (h : (findByVirq k l).isSome = false) : findByVirq k l = none := by
  induction l <;> first | grind [findByVirq, Option.isSome] | grind (splits := 20) [findByVirq, Option.isSome, Option.isSome]
theorem countActivated_findByVirq_le (k : Nat) (l : List IrqMap) (e : IrqMap) (h : findByVirq k l = some e) : ((if e.activated then 1 else 0)) ≤ countActivated l := by
  induction l <;> first | grind [findByVirq, countActivated] | grind (splits := 20) [findByVirq, countActivated, Option.isSome]
theorem countActivated_append (l m : List IrqMap) : countActivated (l ++ m) = countActivated l + countActivated m := by
  induction l <;> first | grind [countActivated] | grind (splits := 20) [countActivated, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateByVirq_len_le (v : Nat) (fn : IrqMap → IrqMap) (l : List IrqMap) : (updateByVirq v fn l).length ≤ l.length := by
  induction l <;> first | grind [updateByVirq] | grind (splits := 20) [updateByVirq, Option.isSome]
theorem updateByVirq_len_eq (v : Nat) (fn : IrqMap → IrqMap) (l : List IrqMap) : (updateByVirq v fn l).length = l.length := by
  induction l <;> first | grind [updateByVirq] | grind (splits := 20) [updateByVirq, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findByVirq_gs (v : Nat) (l : List IrqMap) (x : IrqMap) (h : findByVirq v l = some x) : x ∈ l ∧ (x.virq == v) := by
  induction l <;> first | grind [findByVirq] | grind (splits := 20) [findByVirq, Option.isSome]
theorem findByVirq_gn (v : Nat) (l : List IrqMap) (h : findByVirq v l = none) : ∀ x ∈ l, ¬(x.virq == v) := by
  induction l <;> first | grind [findByVirq] | grind (splits := 20) [findByVirq, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countActivated_app_add  (l m : List IrqMap) : countActivated  (l ++ m) = countActivated  l + countActivated  m := by
  induction l <;> first | grind [countActivated] | grind (splits := 20) [countActivated, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_hwirq_ap_id (a : IrqMap) (l : List IrqMap) (h : NoDupNat (l.map (·.hwirq))) (h2 : ∀ x ∈ l, x.hwirq ≠ a.hwirq) : NoDupNat ((l ++ [a]).map (·.hwirq)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateByVirq_hwirq_s_hh (v : Nat) (fn : IrqMap → IrqMap) (l : List IrqMap) (hf_fn : ∀ x, (fn x).hwirq = x.hwirq) : ((updateByVirq v fn l).map (·.hwirq)).Sublist (l.map (·.hwirq)) := by
  induction l with
  | nil => simp [updateByVirq]
  | cons a0 t ih =>
    simp only [updateByVirq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_hwirq_updateByVirq_id (v : Nat) (fn : IrqMap → IrqMap) (l : List IrqMap) (hf_fn : ∀ x, (fn x).hwirq = x.hwirq) (h : NoDupNat (l.map (·.hwirq))) : NoDupNat ((updateByVirq v fn l).map (·.hwirq)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateByVirq_hwirq_s_hh v fn l hf_fn)
theorem NoDupNat_virq_ap_id (a : IrqMap) (l : List IrqMap) (h : NoDupNat (l.map (·.virq))) (h2 : ∀ x ∈ l, x.virq ≠ a.virq) : NoDupNat ((l ++ [a]).map (·.virq)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateByVirq_virq_s_hh (v : Nat) (fn : IrqMap → IrqMap) (l : List IrqMap) (hf_fn : ∀ x, (fn x).virq = x.virq) : ((updateByVirq v fn l).map (·.virq)).Sublist (l.map (·.virq)) := by
  induction l with
  | nil => simp [updateByVirq]
  | cons a0 t ih =>
    simp only [updateByVirq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_virq_updateByVirq_id (v : Nat) (fn : IrqMap → IrqMap) (l : List IrqMap) (hf_fn : ∀ x, (fn x).virq = x.virq) (h : NoDupNat (l.map (·.virq))) : NoDupNat ((updateByVirq v fn l).map (·.virq)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateByVirq_virq_s_hh v fn l hf_fn)
theorem countActivated_findByHwirq_fle  (k0 : Nat) (l0 : List IrqMap) (e0 : IrqMap) (h : findByHwirq k0 l0 = some e0) : (if e0.activated then 1 else 0) ≤ countActivated l0 := by
  induction l0 with
  | nil => simp [findByHwirq] at h
  | cons a0 t0 ih =>
    simp only [findByHwirq] at h; split at h
    · cases h; simp only [countActivated]; omega
    · have := ih h; simp only [countActivated]; omega
theorem countActivated_findByVirq_fle  (k0 : Nat) (l0 : List IrqMap) (e0 : IrqMap) (h : findByVirq k0 l0 = some e0) : (if e0.activated then 1 else 0) ≤ countActivated l0 := by
  induction l0 with
  | nil => simp [findByVirq] at h
  | cons a0 t0 ih =>
    simp only [findByVirq] at h; split at h
    · cases h; simp only [countActivated]; omega
    · have := ih h; simp only [countActivated]; omega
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
theorem NoDupNat_IrqMap_hwirq_uq_hh (l : List IrqMap) (hn : NoDupNat (l.map (·.hwirq))) (x y : IrqMap) (hx : x ∈ l) (hy : y ∈ l) (e : x.hwirq = y.hwirq) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_IrqMap_hwirq_ax_hh (l : List IrqMap) (a : IrqMap) (hn : NoDupNat (l.map (·.hwirq))) (h : ∀ y ∈ l, y.hwirq ≠ a.hwirq) : NoDupNat ((l ++ [a]).map (·.hwirq)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_IrqMap_virq_uq_hh (l : List IrqMap) (hn : NoDupNat (l.map (·.virq))) (x y : IrqMap) (hx : x ∈ l) (hy : y ∈ l) (e : x.virq = y.virq) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_IrqMap_virq_ax_hh (l : List IrqMap) (a : IrqMap) (hn : NoDupNat (l.map (·.virq))) (h : ∀ y ∈ l, y.virq ≠ a.virq) : NoDupNat ((l ++ [a]).map (·.virq)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateByVirq_yw (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (x : IrqMap) (h : x ∈ updateByVirq v0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.virq = v0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateByVirq] at h
  | cons a0 t ih => simp only [updateByVirq] at h; grind
theorem updateByVirq_yz_hh (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (h : ∀ y ∈ l, y.virq ≠ v0) : updateByVirq v0 fn0 l = l := by
  induction l with
  | nil => simp [updateByVirq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateByVirq, *]
theorem updateByVirq_virq_yk_hh (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (hf : ∀ y, (fn0 y).virq = y.virq) (hn : (l.map (·.virq)).Nodup) (x : IrqMap) (h : x ∈ updateByVirq v0 fn0 l) : (x ∈ l ∧ x.virq ≠ v0) ∨ ∃ y ∈ l, y.virq = v0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateByVirq] at h
  | cons a0 t ih => have hz := updateByVirq_yz_hh v0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateByVirq] at h; grind
theorem countActivated_updateByVirq_ym_hh  (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (e : IrqMap) (hn : (l.map (·.virq)).Nodup) (hm : e ∈ l) (hk : e.virq = v0) : countActivated  (updateByVirq v0 fn0 l) + countActivated  [e] = countActivated  l + countActivated  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateByVirq_yz_hh v0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateByVirq, countActivated, w, hk]; try omega
    · have := i g; have c : ¬ (a0.virq = v0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateByVirq, countActivated, c] at *; omega
theorem countActivated_updateByVirq_NoDupNat_yp_hh  (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (e : IrqMap) (hn : NoDupNat (l.map (·.virq))) (hm : e ∈ l) (hk : e.virq = v0) : countActivated  (updateByVirq v0 fn0 l) + countActivated  [e] = countActivated  l + countActivated  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countActivated_updateByVirq_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countActivated_updateByVirq_NoDupNat_yp_hh => countActivated  (updateByVirq v0 fn0 l), e ∈ l
theorem updateByVirq_findByVirq_fs (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (hf : ∀ y, (fn0 y).virq = y.virq) : findByVirq v0 (updateByVirq v0 fn0 l) = (findByVirq v0 l).map fn0 := by
  induction l with
  | nil => simp [updateByVirq, findByVirq]
  | cons a0 t ih => by_cases c : a0.virq = v0 <;> simp [updateByVirq, findByVirq, c, hf, ih]
theorem updateByVirq_findByVirq_fo (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (j : Nat) (hf : ∀ y, (fn0 y).virq = y.virq) (hj : j ≠ v0) : findByVirq j (updateByVirq v0 fn0 l) = findByVirq j l := by
  induction l with
  | nil => simp [updateByVirq, findByVirq]
  | cons a0 t ih => by_cases c : a0.virq = v0 <;> by_cases c2 : a0.virq = j <;> first | (simp [updateByVirq, findByVirq, c, c2, hf, ih]; done) | (simp [updateByVirq, findByVirq, c, c2, hf, ih] <;> simp_all; done) | grind [updateByVirq, findByVirq]
theorem updateByVirq_NoDupNat_yi_hh (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (y : IrqMap) (hn : NoDupNat (l.map (·.virq))) (h : y ∈ l) : (y ∈ updateByVirq v0 fn0 l ∧ y.virq ≠ v0) ∨ (fn0 y ∈ updateByVirq v0 fn0 l ∧ y.virq = v0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateByVirq_yz_hh v0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.virq = v0
      · exact Or.inr ⟨by simp [updateByVirq, c], c⟩
      · exact Or.inl ⟨by simp [updateByVirq, c], c⟩
    · by_cases c : a0.virq = v0
      · have e : y.virq ≠ v0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateByVirq, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateByVirq, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateByVirq, c, q.1], q.2⟩
grind_pattern updateByVirq_NoDupNat_yi_hh => updateByVirq v0 fn0 l, y ∈ l
theorem updateByVirq_NoDupNat_ye_hh (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (e x : IrqMap) (hf : ∀ y, (fn0 y).virq = y.virq) (hn : NoDupNat (l.map (·.virq))) (hm : e ∈ l) (hk : e.virq = v0) (h : x ∈ updateByVirq v0 fn0 l) : (x ∈ l ∧ x.virq ≠ v0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateByVirq_virq_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_IrqMap_virq_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateByVirq_NoDupNat_ye_hh => x ∈ updateByVirq v0 fn0 l, e ∈ l
theorem updateByVirq_NoDupNat_yk (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (hf : ∀ y, (fn0 y).virq = y.virq) (hn : NoDupNat (l.map (·.virq))) (x : IrqMap) (h : x ∈ updateByVirq v0 fn0 l) : (x ∈ l ∧ x.virq ≠ v0) ∨ ∃ y ∈ l, y.virq = v0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateByVirq_virq_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem removeByVirq_xs_hh (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.virq == v0) := by
  induction l generalizing r with
  | nil => simp [removeByVirq] at h
  | cons a0 t ih =>
    simp only [removeByVirq] at h ⊢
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
theorem removeByVirq_xl (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeByVirq_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeByVirq_xm (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) : x ∈ l ∧ (x.virq == v0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeByVirq_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeByVirq_xu (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) (y : IrqMap) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeByVirq_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeByVirq_xv (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) (y : IrqMap) (hy : y ∈ l) (hc : ¬ (y.virq == v0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeByVirq_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem countActivated_xa_hh  (l m : List IrqMap) : countActivated  (l ++ m) = countActivated  l + countActivated  m := by
  induction l with
  | nil => simp [countActivated]
  | cons a0 t ih => simp only [List.cons_append, countActivated, ih]; omega
theorem countActivated_removeByVirq_xt_hh  (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) : countActivated  r + countActivated  [x] = countActivated  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeByVirq_xs_hh (h := h)
  rw [h2, h1, countActivated_xa_hh, countActivated_xa_hh, show x :: b = [x] ++ b from rfl, countActivated_xa_hh]; omega
grind_pattern countActivated_removeByVirq_xt_hh => countActivated  r, removeByVirq v0 l, some (x, r)
theorem removeByVirq_hwirq_xn_hh (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) (hn : (l.map (·.hwirq)).Nodup) : (r.map (·.hwirq)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeByVirq_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeByVirq_hwirq_xp (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) (hn : NoDupNat (l.map (·.hwirq))) : NoDupNat (r.map (·.hwirq)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeByVirq_hwirq_xn_hh (h := h) (hn := hn)
theorem removeByVirq_virq_xn_hh (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) (hn : (l.map (·.virq)).Nodup) : (r.map (·.virq)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeByVirq_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeByVirq_virq_xp (v0 : Nat) (l : List IrqMap) (x : IrqMap) (r : List IrqMap) (h : (removeByVirq v0 l) = some (x, r)) (hn : NoDupNat (l.map (·.virq))) : NoDupNat (r.map (·.virq)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeByVirq_virq_xn_hh (h := h) (hn := hn)
theorem findByHwirq_pk_hh (h0 : Nat) (l : List IrqMap) (e : IrqMap) (h : findByHwirq h0 l = some e) : e ∈ l ∧ (e.hwirq == h0) := by
  induction l generalizing e with
  | nil => simp [findByHwirq] at h
  | cons a0 t ih => first | grind [findByHwirq] | (simp only [findByHwirq] at h; (repeat' split at h) <;> grind)
grind_pattern findByHwirq_pk_hh => findByHwirq h0 l, some e
theorem findByHwirq_pk (h0 : Nat) (l : List IrqMap) (e : IrqMap) (h : findByHwirq h0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findByHwirq] at h
  | cons a0 t ih => first | grind [findByHwirq] | (simp only [findByHwirq] at h; (repeat' split at h) <;> grind)
theorem findByVirq_pk_hh (v0 : Nat) (l : List IrqMap) (e : IrqMap) (h : findByVirq v0 l = some e) : e ∈ l ∧ (e.virq == v0) := by
  induction l generalizing e with
  | nil => simp [findByVirq] at h
  | cons a0 t ih => first | grind [findByVirq] | (simp only [findByVirq] at h; (repeat' split at h) <;> grind)
grind_pattern findByVirq_pk_hh => findByVirq v0 l, some e
theorem findByVirq_pk (v0 : Nat) (l : List IrqMap) (e : IrqMap) (h : findByVirq v0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findByVirq] at h
  | cons a0 t ih => first | grind [findByVirq] | (simp only [findByVirq] at h; (repeat' split at h) <;> grind)
theorem countActivated_ml_hh  (l : List IrqMap) (e : IrqMap) (h : e ∈ l) : countActivated  [e] ≤ countActivated  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countActivated]; omega
                    · have := ih g; simp only [countActivated] at *; omega
grind_pattern countActivated_ml_hh => countActivated  l, e ∈ l
theorem updateByVirq_mp_hh (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) : updateByVirq v0 fn0 l = l.map (fun y => (if y.virq == v0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateByVirq, List.map_cons, ih]
theorem updateByVirq_mp_e_hh (v0 : Nat) (fn0 : IrqMap → IrqMap) (l : List IrqMap) (x : IrqMap) (h : x ∈ updateByVirq v0 fn0 l) : ∃ y ∈ l, x = (if y.virq == v0 then fn0 y else y) := by
  rw [updateByVirq_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateByVirq_mp_e_hh => x ∈ updateByVirq v0 fn0 l
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
--nohint nn
theorem fh (l : List IrqMap) (hn : (l.map (fun m => m.hwirq)).Nodup) (m : IrqMap) (h : m ∈ l) : findByHwirq m.hwirq l = some m := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; rcases List.mem_cons.1 h with g | g
    · subst g; simp [findByHwirq]
    · have c : ¬ a.hwirq = m.hwirq := fun e => hn.1 (by rw [e]; exact List.mem_map_of_mem (f := fun m => m.hwirq) g)
      simp [findByHwirq, c]; exact ih hn.2 g
theorem fv (l : List IrqMap) (hn : (l.map (fun m => m.virq)).Nodup) (m : IrqMap) (h : m ∈ l) : findByVirq m.virq l = some m := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; rcases List.mem_cons.1 h with g | g
    · subst g; simp [findByVirq]
    · have c : ¬ a.virq = m.virq := fun e => hn.1 (by rw [e]; exact List.mem_map_of_mem (f := fun m => m.virq) g)
      simp [findByVirq, c]; exact ih hn.2 g
theorem f0 (k : Nat) (l : List IrqMap) (h : ∀ m ∈ l, m.virq ≠ k) : findByVirq k l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => have := h a (by simp); simp [findByVirq, this]; exact ih (fun m hm => h m (by simp [hm]))
theorem rf (k : Nat) (l : List IrqMap) (m : IrqMap) (h : findByVirq k l = some m) : ∃ r, removeByVirq k l = some (m, r) := by
  induction l with
  | nil => simp [findByVirq] at h
  | cons a t ih => simp only [findByVirq] at h; simp only [removeByVirq]; split at h
                   · cases h; rename_i c; simp [c]
                   · rename_i c; obtain ⟨r, e⟩ := ih h; simp [c, e]
theorem dd (s : DomainState) (k : Nat) (m : IrqMap) (h : findByVirq k s.mappings = some m) (a : m.activated = true) : stepDomain s (DomainOp.disposeMapping k) = { s with rejectTotal := s.rejectTotal + 1 } := by
  obtain ⟨r, e⟩ := rf _ _ _ h; simp [stepDomain, e, a]
--nohint fh
--nohint fv
--nohint f0
--nohint rf
--nohint dd


set_option maxHeartbeats 0 in
theorem step_ok (s : DomainState) (op : DomainOp) (h : ValidDomain s) : ValidDomain (stepDomain s op) := by
  simp only [ValidDomain] at h
  cases op <;> (try simp only [stepDomain]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDomain]); (repeat' apply And.intro)))
  · grind [NoDupNat, findByHwirq, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_virq_ap_id, findByHwirq_pk]
  · grind [NoDupNat, findByHwirq, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_virq_ap_id, findByHwirq_pk]
  · omega
  · grind [findByHwirq, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, findByHwirq_pk]
  · grind [findByHwirq, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, findByHwirq_pk]
  · grind [findByHwirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, countActivated_append, countActivated_app_add, countActivated_findByHwirq_fle, findByHwirq_pk]
  · grind [NoDupNat, findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, findByVirq_pk]
  · grind [NoDupNat, findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, findByVirq_pk]
  · omega
  · grind [findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, updateByVirq_len_le, updateByVirq_len_eq, findByVirq_gs, findByVirq_gn, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, findByVirq_pk]
  · grind [findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, updateByVirq_len_le, updateByVirq_len_eq, findByVirq_gs, findByVirq_gn, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, findByVirq_pk]
  · grind [findByVirq, updateByVirq, countActivated, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, updateByVirq_len_le, updateByVirq_len_eq, findByVirq_gs, findByVirq_gn, countActivated_app_add, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, findByVirq_pk]
  · grind [NoDupNat, findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, findByVirq_pk]
  · grind [NoDupNat, findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, findByVirq_pk]
  · omega
  · grind [findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, updateByVirq_len_le, updateByVirq_len_eq, findByVirq_gs, findByVirq_gn, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, findByVirq_pk]
  · grind [findByVirq, updateByVirq, findByVirq_mem, findByVirq_none, findByVirq_isNone, updateByVirq_len_le, updateByVirq_len_eq, findByVirq_gs, findByVirq_gn, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, findByVirq_pk]
  · grind [findByVirq, updateByVirq, countActivated, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, updateByVirq_len_le, updateByVirq_len_eq, findByVirq_gs, findByVirq_gn, countActivated_app_add, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, findByVirq_pk]
  · grind [NoDupNat, removeByVirq, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_virq_ap_id, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp]
  · grind [NoDupNat, removeByVirq, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_hwirq_ap_id, NoDupNat_virq_ap_id, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp]
  · omega
  · grind [removeByVirq, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv]
  · grind [removeByVirq, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv]
  · grind [removeByVirq, countActivated, countActivated_append, countActivated_app_add, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv]
theorem run_ok (ops : List DomainOp) : ∀ s, ValidDomain s → ValidDomain (runDomain s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDomain (initDomain ) := by
  first | (simp [ValidDomain, initDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]; done) | grind [ValidDomain, initDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk] | (simp [ValidDomain, initDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]; omega)
theorem reach_ok  (ops : List DomainOp) : ValidDomain (runDomain (initDomain ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDomain (initDomain ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDomain, initDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]; done) | grind [ValidDomain, initDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk] | (simp [ValidDomain, initDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]; omega))
  · exact fh _ ((nn _).1 (‹ValidDomain _›).1) _ (by assumption)
  · exact fv _ ((nn _).1 (‹ValidDomain _›).2.1) _ (by assumption)
  · exact f0 _ _ (fun m hm => by have := ((reach_ok _).2.2.2.1 m hm).2.1; omega)
  · grind [ValidDomain, stepDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]
  · grind [ValidDomain, stepDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]
  · grind [ValidDomain, stepDomain, NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]
  · rw [dd _ _ _ (by assumption) (by assumption)]
  · rw [dd _ _ _ (by assumption) (by assumption)]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDomain]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDomain]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDomain]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDomain]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDomain]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDomain]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findByHwirq, findByVirq, updateByVirq, removeByVirq, countActivated, findByHwirq_mem, findByHwirq_none, findByHwirq_isNone, countActivated_findByHwirq_le, findByVirq_mem, findByVirq_none, findByVirq_isNone, countActivated_findByVirq_le, countActivated_append, NoDupNat_append, updateByVirq_len_le, updateByVirq_len_eq, NoDupNat_app, NoDupNat_cat, findByVirq_gs, findByVirq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countActivated_app_add, NoDupNat_hwirq_ap_id, NoDupNat_hwirq_updateByVirq_id, NoDupNat_virq_ap_id, NoDupNat_virq_updateByVirq_id, countActivated_findByHwirq_fle, countActivated_findByVirq_fle, updateByVirq_yw, updateByVirq_findByVirq_fs, updateByVirq_findByVirq_fo, updateByVirq_NoDupNat_yk, removeByVirq_xl, removeByVirq_xm, removeByVirq_xu, removeByVirq_xv, NoDupNat_removeByVirq_hwirq_xp, NoDupNat_removeByVirq_virq_xp, findByHwirq_pk, findByVirq_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
