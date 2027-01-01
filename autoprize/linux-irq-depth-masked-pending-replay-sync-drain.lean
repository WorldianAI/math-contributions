/-
  AutoPrize (autoprize.org), problem linux-irq-depth-masked-pending-replay-sync-drain
  Accepted 2026-12-31, proof id 60106, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findIrq_mem (k : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq k l = some e) : e ∈ l ∧ e.irq = k := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_none (k : Nat) (l : List IrqDesc) (h : findIrq k l = none) : ∀ e ∈ l, e.irq ≠ k := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_isNone (k : Nat) (l : List IrqDesc) (h : (findIrq k l).isSome = false) : findIrq k l = none := by
  induction l <;> first | grind [findIrq, Option.isSome] | grind (splits := 20) [findIrq, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateIrq_len_le (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) : (updateIrq irq fn l).length ≤ l.length := by
  induction l <;> first | grind [updateIrq] | grind (splits := 20) [updateIrq, Option.isSome]
theorem updateIrq_len_eq (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) : (updateIrq irq fn l).length = l.length := by
  induction l <;> first | grind [updateIrq] | grind (splits := 20) [updateIrq, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findIrq_gs (irq : Nat) (l : List IrqDesc) (x : IrqDesc) (h : findIrq irq l = some x) : x ∈ l ∧ (x.irq == irq) := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_gn (irq : Nat) (l : List IrqDesc) (h : findIrq irq l = none) : ∀ x ∈ l, ¬(x.irq == irq) := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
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
theorem NoDupNat_irq_ap_id (a : IrqDesc) (l : List IrqDesc) (h : NoDupNat (l.map (·.irq))) (h2 : ∀ x ∈ l, x.irq ≠ a.irq) : NoDupNat ((l ++ [a]).map (·.irq)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateIrq_irq_s_hh (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) (hf_fn : ∀ x, (fn x).irq = x.irq) : ((updateIrq irq fn l).map (·.irq)).Sublist (l.map (·.irq)) := by
  induction l with
  | nil => simp [updateIrq]
  | cons a0 t ih =>
    simp only [updateIrq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_irq_updateIrq_id (irq : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) (hf_fn : ∀ x, (fn x).irq = x.irq) (h : NoDupNat (l.map (·.irq))) : NoDupNat ((updateIrq irq fn l).map (·.irq)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateIrq_irq_s_hh irq fn l hf_fn)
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
theorem NoDupNat_IrqDesc_irq_uq_hh (l : List IrqDesc) (hn : NoDupNat (l.map (·.irq))) (x y : IrqDesc) (hx : x ∈ l) (hy : y ∈ l) (e : x.irq = y.irq) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_IrqDesc_irq_ax_hh (l : List IrqDesc) (a : IrqDesc) (hn : NoDupNat (l.map (·.irq))) (h : ∀ y ∈ l, y.irq ≠ a.irq) : NoDupNat ((l ++ [a]).map (·.irq)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateIrq_yw (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (x : IrqDesc) (h : x ∈ updateIrq irq0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.irq = irq0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateIrq] at h
  | cons a0 t ih => simp only [updateIrq] at h; grind
theorem updateIrq_yz_hh (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (h : ∀ y ∈ l, y.irq ≠ irq0) : updateIrq irq0 fn0 l = l := by
  induction l with
  | nil => simp [updateIrq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateIrq, *]
theorem updateIrq_irq_yk_hh (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ y, (fn0 y).irq = y.irq) (hn : (l.map (·.irq)).Nodup) (x : IrqDesc) (h : x ∈ updateIrq irq0 fn0 l) : (x ∈ l ∧ x.irq ≠ irq0) ∨ ∃ y ∈ l, y.irq = irq0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateIrq] at h
  | cons a0 t ih => have hz := updateIrq_yz_hh irq0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateIrq] at h; grind
theorem updateIrq_findIrq_fs (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ y, (fn0 y).irq = y.irq) : findIrq irq0 (updateIrq irq0 fn0 l) = (findIrq irq0 l).map fn0 := by
  induction l with
  | nil => simp [updateIrq, findIrq]
  | cons a0 t ih => by_cases c : a0.irq = irq0 <;> simp [updateIrq, findIrq, c, hf, ih]
theorem updateIrq_findIrq_fo (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (j : Nat) (hf : ∀ y, (fn0 y).irq = y.irq) (hj : j ≠ irq0) : findIrq j (updateIrq irq0 fn0 l) = findIrq j l := by
  induction l with
  | nil => simp [updateIrq, findIrq]
  | cons a0 t ih => by_cases c : a0.irq = irq0 <;> by_cases c2 : a0.irq = j <;> first | (simp [updateIrq, findIrq, c, c2, hf, ih]; done) | (simp [updateIrq, findIrq, c, c2, hf, ih] <;> simp_all; done) | grind [updateIrq, findIrq]
theorem updateIrq_NoDupNat_yi_hh (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (y : IrqDesc) (hn : NoDupNat (l.map (·.irq))) (h : y ∈ l) : (y ∈ updateIrq irq0 fn0 l ∧ y.irq ≠ irq0) ∨ (fn0 y ∈ updateIrq irq0 fn0 l ∧ y.irq = irq0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateIrq_yz_hh irq0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.irq = irq0
      · exact Or.inr ⟨by simp [updateIrq, c], c⟩
      · exact Or.inl ⟨by simp [updateIrq, c], c⟩
    · by_cases c : a0.irq = irq0
      · have e : y.irq ≠ irq0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateIrq, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateIrq, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateIrq, c, q.1], q.2⟩
grind_pattern updateIrq_NoDupNat_yi_hh => updateIrq irq0 fn0 l, y ∈ l
theorem updateIrq_NoDupNat_ye_hh (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (e x : IrqDesc) (hf : ∀ y, (fn0 y).irq = y.irq) (hn : NoDupNat (l.map (·.irq))) (hm : e ∈ l) (hk : e.irq = irq0) (h : x ∈ updateIrq irq0 fn0 l) : (x ∈ l ∧ x.irq ≠ irq0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateIrq_irq_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_IrqDesc_irq_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateIrq_NoDupNat_ye_hh => x ∈ updateIrq irq0 fn0 l, e ∈ l
theorem updateIrq_NoDupNat_yk (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ y, (fn0 y).irq = y.irq) (hn : NoDupNat (l.map (·.irq))) (x : IrqDesc) (h : x ∈ updateIrq irq0 fn0 l) : (x ∈ l ∧ x.irq ≠ irq0) ∨ ∃ y ∈ l, y.irq = irq0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateIrq_irq_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findIrq_pk_hh (irq0 : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq irq0 l = some e) : e ∈ l ∧ (e.irq == irq0) := by
  induction l generalizing e with
  | nil => simp [findIrq] at h
  | cons a0 t ih => first | grind [findIrq] | (simp only [findIrq] at h; (repeat' split at h) <;> grind)
grind_pattern findIrq_pk_hh => findIrq irq0 l, some e
theorem findIrq_pk (irq0 : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq irq0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findIrq] at h
  | cons a0 t ih => first | grind [findIrq] | (simp only [findIrq] at h; (repeat' split at h) <;> grind)
theorem updateIrq_mp_hh (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) : updateIrq irq0 fn0 l = l.map (fun y => (if y.irq == irq0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateIrq, List.map_cons, ih]
theorem updateIrq_mp_e_hh (irq0 : Nat) (fn0 : IrqDesc → IrqDesc) (l : List IrqDesc) (x : IrqDesc) (h : x ∈ updateIrq irq0 fn0 l) : ∃ y ∈ l, x = (if y.irq == irq0 then fn0 y else y) := by
  rw [updateIrq_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateIrq_mp_e_hh => x ∈ updateIrq irq0 fn0 l
--auto
theorem u2 (k : Nat) (f g : IrqDesc → IrqDesc) (hf : ∀ y, (f y).irq = y.irq) (l : List IrqDesc) (h : ∀ y ∈ l, y.irq = k → g (f y) = y) : updateIrq k g (updateIrq k f l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have i := ih (fun y hy => h y (by simp [hy])); have j := h a (by simp)
    by_cases c : a.irq = k <;> simp [updateIrq, c, hf, i]
    exact j c
theorem dz (k : Nat) (s : IrqState) (d : IrqDesc) (hv : ValidIrq s) (h : findIrq k s.descs = some d) (h1 : d.depth = 0) (h2 : d.pending = false) : stepIrq (stepIrq s (IrqOp.disableIrq k)) (IrqOp.enableIrq k) = s := by
  have hm := findIrq_mem _ _ _ h
  have hu : ∀ y ∈ s.descs, y.irq = k → y = d := fun y hy e => NoDupNat_IrqDesc_irq_uq_hh s.descs hv.1 y d hy hm.1 (e.trans hm.2.symm)
  have hd := hv.2.1 d hm.1
  simp only [stepIrq, h]
  rw [updateIrq_findIrq_fs _ _ _ (by intro _; rfl), h]; simp only [Option.map_some]
  refine congrArg (fun z => ({ s with descs := z } : IrqState)) (u2 k _ _ (by intro y; rfl) s.descs ?_)
  intro y hy e; have := hu y hy e; subst this; obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := y; simp_all
--nohint u2
--nohint dz

set_option maxHeartbeats 0 in
theorem step_ok (s : IrqState) (op : IrqOp) (h : ValidIrq s) : ValidIrq (stepIrq s op) := by
  have hv0 := h
  simp only [ValidIrq] at h
  cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIrq]); (repeat' apply And.intro)))
  · grind [NoDupNat, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, findIrq_pk]
  · grind [findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · grind [findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · grind [findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_len_le, updateIrq_len_eq, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_len_le, updateIrq_len_eq, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_len_le, updateIrq_len_eq, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]
  · intro x hx; rcases updateIrq_yw (h := hx) with g | ⟨y, y1, y2, y3⟩
    · exact h.2.1 x g
    · have := h.2.1 y y1; subst y3; (try dsimp only); (repeat' split) <;> simp_all <;> omega
  · intro x hx; rcases updateIrq_yw (h := hx) with g | ⟨y, y1, y2, y3⟩
    · exact h.2.2.1 x g
    · have := h.2.2.1 y y1; have := h.2.1 y y1; subst y3; (try dsimp only); (repeat' split) <;> simp_all <;> omega
  · intro x hx; rcases updateIrq_yw (h := hx) with g | ⟨y, y1, y2, y3⟩
    · exact h.2.2.2 x g
    · have w := h.2.2.2 y y1; subst y3; (try dsimp only); (repeat' split) <;> first | exact w | (dsimp only; omega)
  · grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]
  · intro x hx; rcases updateIrq_yw (h := hx) with g | ⟨y, y1, y2, y3⟩
    · exact h.2.1 x g
    · have := h.2.1 y y1; subst y3; (try dsimp only); (repeat' split) <;> simp_all <;> omega
  · intro x hx; rcases updateIrq_yw (h := hx) with g | ⟨y, y1, y2, y3⟩
    · exact h.2.2.1 x g
    · have := h.2.2.1 y y1; have := h.2.1 y y1; subst y3; (try dsimp only); (repeat' split) <;> simp_all <;> omega
  · intro x hx; rcases updateIrq_yw (h := hx) with g | ⟨y, y1, y2, y3⟩
    · exact h.2.2.2 x g
    · have w := h.2.2.2 y y1; subst y3; (try dsimp only); (repeat' split) <;> first | exact w | (dsimp only; omega)
  · grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_len_le, updateIrq_len_eq, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_len_le, updateIrq_len_eq, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_len_le, updateIrq_len_eq, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
theorem run_ok (ops : List IrqOp) : ∀ s, ValidIrq s → ValidIrq (runIrq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIrq (initIrq ) := by
  first | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]; done) | grind [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk] | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]; omega)
theorem reach_ok  (ops : List IrqOp) : ValidIrq (runIrq (initIrq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIrq (initIrq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]; done) | grind [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk] | (simp [ValidIrq, initIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]; omega))
  · grind [ValidIrq, stepIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]
  · exact dz _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  · grind [ValidIrq, stepIrq, NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrq]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, NoDupNat_append, updateIrq_len_le, updateIrq_len_eq, NoDupNat_app, NoDupNat_cat, findIrq_gs, findIrq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_irq_ap_id, NoDupNat_irq_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_NoDupNat_yk, findIrq_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
