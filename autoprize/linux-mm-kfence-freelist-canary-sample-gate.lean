/-
  AutoPrize (autoprize.org), problem linux-mm-kfence-freelist-canary-sample-gate
  Accepted 2026-12-31, proof id 61192, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSlot_mem (k : Nat) (l : List KfenceSlot) (e : KfenceSlot) (h : findSlot k l = some e) : e ∈ l ∧ e.slotId = k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_none (k : Nat) (l : List KfenceSlot) (h : findSlot k l = none) : ∀ e ∈ l, e.slotId ≠ k := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_isNone (k : Nat) (l : List KfenceSlot) (h : (findSlot k l).isSome = false) : findSlot k l = none := by
  induction l <;> first | grind [findSlot, Option.isSome] | grind (splits := 20) [findSlot, Option.isSome, Option.isSome]
theorem countAllocated_findSlot_le (k : Nat) (l : List KfenceSlot) (e : KfenceSlot) (h : findSlot k l = some e) : ((if e.state == .allocated then 1 else 0)) ≤ countAllocated l := by
  induction l <;> first | grind [findSlot, countAllocated] | grind (splits := 20) [findSlot, countAllocated, Option.isSome]
theorem countAllocated_append (l m : List KfenceSlot) : countAllocated (l ++ m) = countAllocated l + countAllocated m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateSlot_len_le (sid : Nat) (fn : KfenceSlot → KfenceSlot) (l : List KfenceSlot) : (updateSlot sid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateSlot] | grind (splits := 20) [updateSlot, Option.isSome]
theorem updateSlot_len_eq (sid : Nat) (fn : KfenceSlot → KfenceSlot) (l : List KfenceSlot) : (updateSlot sid fn l).length = l.length := by
  induction l <;> first | grind [updateSlot] | grind (splits := 20) [updateSlot, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findSlot_gs (sid : Nat) (l : List KfenceSlot) (x : KfenceSlot) (h : findSlot sid l = some x) : x ∈ l ∧ (x.slotId == sid) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem findSlot_gn (sid : Nat) (l : List KfenceSlot) (h : findSlot sid l = none) : ∀ x ∈ l, ¬(x.slotId == sid) := by
  induction l <;> first | grind [findSlot] | grind (splits := 20) [findSlot, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countAllocated_app_add  (l m : List KfenceSlot) : countAllocated  (l ++ m) = countAllocated  l + countAllocated  m := by
  induction l <;> first | grind [countAllocated] | grind (splits := 20) [countAllocated, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_slotId_ap_id (a : KfenceSlot) (l : List KfenceSlot) (h : NoDupNat (l.map (·.slotId))) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : NoDupNat ((l ++ [a]).map (·.slotId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSlot_slotId_s_hh (sid : Nat) (fn : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (hf_fn : ∀ x, (fn x).slotId = x.slotId) : ((updateSlot sid fn l).map (·.slotId)).Sublist (l.map (·.slotId)) := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih =>
    simp only [updateSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_slotId_updateSlot_id (sid : Nat) (fn : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (hf_fn : ∀ x, (fn x).slotId = x.slotId) (h : NoDupNat (l.map (·.slotId))) : NoDupNat ((updateSlot sid fn l).map (·.slotId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateSlot_slotId_s_hh sid fn l hf_fn)
theorem countAllocated_findSlot_fle  (k0 : Nat) (l0 : List KfenceSlot) (e0 : KfenceSlot) (h : findSlot k0 l0 = some e0) : (if e0.state == .allocated then 1 else 0) ≤ countAllocated l0 := by
  induction l0 with
  | nil => simp [findSlot] at h
  | cons a0 t0 ih =>
    simp only [findSlot] at h; split at h
    · cases h; simp only [countAllocated]; omega
    · have := ih h; simp only [countAllocated]; omega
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
theorem NoDupNat_KfenceSlot_slotId_uq_hh (l : List KfenceSlot) (hn : NoDupNat (l.map (·.slotId))) (x y : KfenceSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.slotId = y.slotId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_KfenceSlot_slotId_ax_hh (l : List KfenceSlot) (a : KfenceSlot) (hn : NoDupNat (l.map (·.slotId))) (h : ∀ y ∈ l, y.slotId ≠ a.slotId) : NoDupNat ((l ++ [a]).map (·.slotId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateSlot_yw (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (x : KfenceSlot) (h : x ∈ updateSlot sid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSlot] at h
  | cons a0 t ih => simp only [updateSlot] at h; grind
theorem updateSlot_yz_hh (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (h : ∀ y ∈ l, y.slotId ≠ sid0) : updateSlot sid0 fn0 l = l := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateSlot, *]
theorem updateSlot_slotId_yk_hh (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : (l.map (·.slotId)).Nodup) (x : KfenceSlot) (h : x ∈ updateSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSlot] at h
  | cons a0 t ih => have hz := updateSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateSlot] at h; grind
theorem countAllocated_updateSlot_ym_hh  (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (e : KfenceSlot) (hn : (l.map (·.slotId)).Nodup) (hm : e ∈ l) (hk : e.slotId = sid0) : countAllocated  (updateSlot sid0 fn0 l) + countAllocated  [e] = countAllocated  l + countAllocated  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateSlot, countAllocated, w, hk]; try omega
    · have := i g; have c : ¬ (a0.slotId = sid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateSlot, countAllocated, c] at *; omega
theorem countAllocated_updateSlot_NoDupNat_yp_hh  (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (e : KfenceSlot) (hn : NoDupNat (l.map (·.slotId))) (hm : e ∈ l) (hk : e.slotId = sid0) : countAllocated  (updateSlot sid0 fn0 l) + countAllocated  [e] = countAllocated  l + countAllocated  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countAllocated_updateSlot_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countAllocated_updateSlot_NoDupNat_yp_hh => countAllocated  (updateSlot sid0 fn0 l), e ∈ l
theorem updateSlot_findSlot_fs (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) : findSlot sid0 (updateSlot sid0 fn0 l) = (findSlot sid0 l).map fn0 := by
  induction l with
  | nil => simp [updateSlot, findSlot]
  | cons a0 t ih => by_cases c : a0.slotId = sid0 <;> simp [updateSlot, findSlot, c, hf, ih]
theorem updateSlot_findSlot_fo (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (j : Nat) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hj : j ≠ sid0) : findSlot j (updateSlot sid0 fn0 l) = findSlot j l := by
  induction l with
  | nil => simp [updateSlot, findSlot]
  | cons a0 t ih => by_cases c : a0.slotId = sid0 <;> by_cases c2 : a0.slotId = j <;> first | (simp [updateSlot, findSlot, c, c2, hf, ih]; done) | (simp [updateSlot, findSlot, c, c2, hf, ih] <;> simp_all; done) | grind [updateSlot, findSlot]
theorem updateSlot_NoDupNat_yi_hh (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (y : KfenceSlot) (hn : NoDupNat (l.map (·.slotId))) (h : y ∈ l) : (y ∈ updateSlot sid0 fn0 l ∧ y.slotId ≠ sid0) ∨ (fn0 y ∈ updateSlot sid0 fn0 l ∧ y.slotId = sid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.slotId = sid0
      · exact Or.inr ⟨by simp [updateSlot, c], c⟩
      · exact Or.inl ⟨by simp [updateSlot, c], c⟩
    · by_cases c : a0.slotId = sid0
      · have e : y.slotId ≠ sid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateSlot, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateSlot, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateSlot, c, q.1], q.2⟩
grind_pattern updateSlot_NoDupNat_yi_hh => updateSlot sid0 fn0 l, y ∈ l
theorem updateSlot_NoDupNat_ye_hh (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (e x : KfenceSlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : NoDupNat (l.map (·.slotId))) (hm : e ∈ l) (hk : e.slotId = sid0) (h : x ∈ updateSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateSlot_slotId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_KfenceSlot_slotId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateSlot_NoDupNat_ye_hh => x ∈ updateSlot sid0 fn0 l, e ∈ l
theorem updateSlot_NoDupNat_yk (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : NoDupNat (l.map (·.slotId))) (x : KfenceSlot) (h : x ∈ updateSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateSlot_slotId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSlot_pk_hh (sid0 : Nat) (l : List KfenceSlot) (e : KfenceSlot) (h : findSlot sid0 l = some e) : e ∈ l ∧ (e.slotId == sid0) := by
  induction l generalizing e with
  | nil => simp [findSlot] at h
  | cons a0 t ih => first | grind [findSlot] | (simp only [findSlot] at h; (repeat' split at h) <;> grind)
grind_pattern findSlot_pk_hh => findSlot sid0 l, some e
theorem findSlot_pk (sid0 : Nat) (l : List KfenceSlot) (e : KfenceSlot) (h : findSlot sid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSlot] at h
  | cons a0 t ih => first | grind [findSlot] | (simp only [findSlot] at h; (repeat' split at h) <;> grind)
theorem countAllocated_ml_hh  (l : List KfenceSlot) (e : KfenceSlot) (h : e ∈ l) : countAllocated  [e] ≤ countAllocated  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countAllocated]; omega
                    · have := ih g; simp only [countAllocated] at *; omega
grind_pattern countAllocated_ml_hh => countAllocated  l, e ∈ l
theorem updateSlot_mp_hh (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) : updateSlot sid0 fn0 l = l.map (fun y => (if y.slotId == sid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateSlot, List.map_cons, ih]
theorem updateSlot_mp_e_hh (sid0 : Nat) (fn0 : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (x : KfenceSlot) (h : x ∈ updateSlot sid0 fn0 l) : ∃ y ∈ l, x = (if y.slotId == sid0 then fn0 y else y) := by
  rw [updateSlot_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateSlot_mp_e_hh => x ∈ updateSlot sid0 fn0 l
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
def cn (g : KfenceSlot → Nat) : List KfenceSlot → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : KfenceSlot → Nat) (l : List KfenceSlot) (x : KfenceSlot) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (h : i ∉ l.map (·.slotId)) : updateSlot i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateSlot]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : KfenceSlot → KfenceSlot) (l : List KfenceSlot) (p : KfenceSlot) (h : findSlot i l = some p) (n : NoDupNat (l.map (·.slotId))) (hk : (f p).slotId = p.slotId) : (p ∈ l ∧ p.slotId = i) ∧ (updateSlot i f l).map (·.slotId) = l.map (·.slotId) ∧ (∀ x ∈ updateSlot i f l, x = f p ∨ (x ∈ l ∧ x.slotId ≠ i)) ∧ (∀ g : KfenceSlot → Nat, cn g (updateSlot i f l) + g p = cn g l + g (f p)) ∧ findSlot i (updateSlot i f l) = some (f p) ∧ f p ∈ updateSlot i f l ∧ ∀ y ∈ l, y.slotId ≠ i → y ∈ updateSlot i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findSlot] at h; simp only [updateSlot]; split at h
    · rename_i z; cases h; have z' : p.slotId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findSlot]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.slotId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findSlot]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List KfenceSlot) (h : NoDupNat (l.map (·.slotId))) (d : KfenceSlot) (m : d ∈ l) : findSlot d.slotId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findSlot]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem bq (a b : SlotState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def A (x : KfenceSlot) : Nat := if x.state == .allocated then 1 else 0
theorem s1 (l : List KfenceSlot) : countAllocated l = cn A l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countAllocated, cn, ih]; rfl
theorem A1 (x : KfenceSlot) (h : x.state = .allocated) : A x = 1 := by simp only [A, h]; rfl
theorem A0 (x : KfenceSlot) (h : x.state ≠ .allocated) : A x = 0 := by simp only [A, bq]; rw [if_neg (by simpa using h)]
theorem mk (s : KfencePool) (h : ValidKfence s) (i : Nat) (p : KfenceSlot) (e : findSlot i s.slots = some p) (f : KfenceSlot → KfenceSlot) (hk : (f p).slotId = p.slotId) (F : List Nat) (n : NoDupNat F) (o : ∀ x, x ≠ i → (x ∈ F ↔ x ∈ s.freelist)) (g : i ∈ F ↔ (f p).state ≠ .allocated) (c : F.length + A (f p) = s.freelist.length + A p) (go : Bool) (gh : go = true → s.gateOpen = true) (a b d k r : Nat) : ValidKfence ⟨updateSlot i f s.slots, F, s.poolSize, s.sampleInterval, s.ticksSinceGate, go, s.disabled, a, b, d, k, r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk
  have L : (updateSlot i f s.slots).length = s.slots.length := by have := congrArg List.length a2; simpa using this
  have a4 := a4 A; rw [s1] at h6
  have G : s.gateOpen = false → go = false := fun q => by cases z : go with
    | false => rfl
    | true => rw [gh z] at q; cases q
  refine ⟨by dsimp only; rw [a2]; exact h1, n, L.trans h3, fun x m => ?_, fun x m => ?_, by dsimp only; rw [s1]; omega, fun q => G (h7 q), fun q => G (h8 q), h9⟩
  · rcases a3 x m with q | q
    · rw [q, hk, a0]; exact g
    · exact (o _ q.2).trans (h4 x q.1)
  · by_cases z : x = i
    · exact ⟨_, a6, by rw [hk, a0, z], g.1 (by rw [← z]; exact m)⟩
    · obtain ⟨y, y1, y2, y3⟩ := h5 x ((o x z).1 m); exact ⟨y, a7 y y1 (by rw [y2]; exact z), y2, y3⟩
theorem ini (l : List Nat) (n : Nat) (h : NoDupNat l) : ValidKfence (initKfence l n) := by
  have M : (initKfence l n).slots.map (·.slotId) = l := by simp only [initKfence]; rw [List.map_map]; exact List.map_id l
  have Z : ∀ l : List Nat, countAllocated (l.map (fun sid => { slotId := sid, state := .unused, objSize := 0, leftCanary := 0, rightCanary := 0, expectedCanary := 0 })) = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, countAllocated, ih]; rfl
  refine ⟨by rw [M]; exact h, h, by simp [initKfence], fun x m => ?_, fun x m => ?_, congrArg (l.length + ·) (Z l), fun _ => rfl, fun _ => rfl, fun q => q⟩
  · obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨fun _ k => (by cases k), fun _ => m⟩
  · exact ⟨_, List.mem_map.2 ⟨x, m, rfl⟩, rfl, fun k => (by cases k)⟩
theorem step_ok (s : KfencePool) (o : KfenceOp) (h : ValidKfence s) : ValidKfence (stepKfence s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases o with
  | tickTimer =>
    simp only [stepKfence]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; split
      · exact ⟨h1, h2, h3, h4, h5, h6, fun q => absurd q z.1, fun q => absurd q z.2, fun q => q⟩
      · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ => by dsimp only; omega⟩
  | disablePool => exact ⟨h1, h2, h3, h4, h5, h6, fun _ => rfl, fun _ => rfl, h9⟩
  | kfenceAlloc z =>
    simp only [stepKfence]; split
    · exact h
    · split
      · exact ⟨h1, h2, h3, h4, h5, h6, fun _ => rfl, fun _ => rfl, h9⟩
      · rename_i i r E; obtain ⟨p, p1, p2, p3⟩ := h5 i (by rw [E]; simp); have e := mf _ h1 p p1; rw [p2] at e; rw [E] at h2
        exact mk s h i p e _ (by rfl) r h2.2 (fun x k => by rw [E]; simp [k]) (by exact ⟨fun k => absurd k h2.1, fun k => absurd rfl k⟩) (by rw [A0 p p3, A1 _ rfl, E]; rfl) false (fun k => (by cases k)) _ _ _ _ _
  | corruptRedzone i l v =>
    simp only [stepKfence]; split
    · exact h
    · rename_i p e; split
      · exact h
      · have m := ku i id _ p e h1 rfl
        have w := h4 p m.1.1; rw [m.1.2] at w
        cases l
        · simp only [Bool.false_eq_true, if_false]; exact mk s h i p e _ (by rfl) _ h2 (fun x _ => Iff.rfl) (by exact w) (by rfl) _ (fun k => k) _ _ _ _ _
        · simp only [if_true]; exact mk s h i p e _ (by rfl) _ h2 (fun x _ => Iff.rfl) (by exact w) (by rfl) _ (fun k => k) _ _ _ _ _
  | kfenceFree i =>
    simp only [stepKfence]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; simp only [bne, bq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at z
        have m := ku i id _ p e h1 rfl; have w := h4 p m.1.1; rw [m.1.2] at w; have w : i ∉ s.freelist := fun k => w.1 k z
        exact mk s h i p e _ (by rfl) _ (na _ _ h2 w) (fun x k => by simp [k]) (by exact ⟨fun _ k => (by cases k), fun _ => by simp⟩) (by rw [A1 p z, A0 _ (by exact fun k => (by cases k))]; simp) _ (fun k => k) _ _ _ _ _
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint mf
--nohint bq
--nohint A
--nohint s1
--nohint A1
--nohint A0
--nohint mk
--nohint ini



theorem run_ok (ops : List KfenceOp) : ∀ s, ValidKfence s → ValidKfence (runKfence s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a; exact run_ok _ _ (ini _ _ a)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
  · (simp_all [NoDupNat, canaryOf, findSlot, updateSlot, countAllocated, initKfence, stepKfence, runKfence, ValidKfence, kfenceWitness, findSlot_mem, findSlot_none, findSlot_isNone, countAllocated_findSlot_le, countAllocated_append, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findSlot_gs, findSlot_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countAllocated_app_add, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, countAllocated_findSlot_fle, updateSlot_yw, updateSlot_findSlot_fs, updateSlot_findSlot_fo, updateSlot_NoDupNat_yk, findSlot_pk]; done)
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
