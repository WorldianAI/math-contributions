/-
  AutoPrize (autoprize.org), problem linux-fs-ntfs3-frecord-attrlist-nonres-runlist-vcn-lcn-contig
  Accepted 2026-12-31, proof id 61269, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findAttr_mem (k : Nat) (l : List MftAttr) (e : MftAttr) (h : findAttr k l = some e) : e ∈ l ∧ e.attrId = k := by
  induction l <;> first | grind [findAttr] | grind (splits := 20) [findAttr, Option.isSome]
theorem findAttr_none (k : Nat) (l : List MftAttr) (h : findAttr k l = none) : ∀ e ∈ l, e.attrId ≠ k := by
  induction l <;> first | grind [findAttr] | grind (splits := 20) [findAttr, Option.isSome]
theorem findAttr_isNone (k : Nat) (l : List MftAttr) (h : (findAttr k l).isSome = false) : findAttr k l = none := by
  induction l <;> first | grind [findAttr, Option.isSome] | grind (splits := 20) [findAttr, Option.isSome, Option.isSome]
theorem sumResidentBytes_findAttr_le (k : Nat) (l : List MftAttr) (e : MftAttr) (h : findAttr k l = some e) : ((match e.form with | .resident n => n | .nonResident _ _ => 0)) ≤ sumResidentBytes l := by
  induction l <;> first | grind [findAttr, sumResidentBytes] | grind (splits := 20) [findAttr, sumResidentBytes, Option.isSome]
theorem sumResidentBytes_append (l m : List MftAttr) : sumResidentBytes (l ++ m) = sumResidentBytes l + sumResidentBytes m := by
  induction l <;> first | grind [sumResidentBytes] | grind (splits := 20) [sumResidentBytes, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateAttr_len_le (aid : Nat) (fn : MftAttr → MftAttr) (l : List MftAttr) : (updateAttr aid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateAttr] | grind (splits := 20) [updateAttr, Option.isSome]
theorem updateAttr_len_eq (aid : Nat) (fn : MftAttr → MftAttr) (l : List MftAttr) : (updateAttr aid fn l).length = l.length := by
  induction l <;> first | grind [updateAttr] | grind (splits := 20) [updateAttr, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findAttr_gs (aid : Nat) (l : List MftAttr) (x : MftAttr) (h : findAttr aid l = some x) : x ∈ l ∧ (x.attrId == aid) := by
  induction l <;> first | grind [findAttr] | grind (splits := 20) [findAttr, Option.isSome]
theorem findAttr_gn (aid : Nat) (l : List MftAttr) (h : findAttr aid l = none) : ∀ x ∈ l, ¬(x.attrId == aid) := by
  induction l <;> first | grind [findAttr] | grind (splits := 20) [findAttr, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumResidentBytes_app_add  (l m : List MftAttr) : sumResidentBytes  (l ++ m) = sumResidentBytes  l + sumResidentBytes  m := by
  induction l <;> first | grind [sumResidentBytes] | grind (splits := 20) [sumResidentBytes, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_attrId_ap_id (a : MftAttr) (l : List MftAttr) (h : NoDupNat (l.map (·.attrId))) (h2 : ∀ x ∈ l, x.attrId ≠ a.attrId) : NoDupNat ((l ++ [a]).map (·.attrId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateAttr_attrId_s_hh (aid : Nat) (fn : MftAttr → MftAttr) (l : List MftAttr) (hf_fn : ∀ x, (fn x).attrId = x.attrId) : ((updateAttr aid fn l).map (·.attrId)).Sublist (l.map (·.attrId)) := by
  induction l with
  | nil => simp [updateAttr]
  | cons a0 t ih =>
    simp only [updateAttr, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_attrId_updateAttr_id (aid : Nat) (fn : MftAttr → MftAttr) (l : List MftAttr) (hf_fn : ∀ x, (fn x).attrId = x.attrId) (h : NoDupNat (l.map (·.attrId))) : NoDupNat ((updateAttr aid fn l).map (·.attrId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateAttr_attrId_s_hh aid fn l hf_fn)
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
theorem NoDupNat_MftAttr_attrId_uq_hh (l : List MftAttr) (hn : NoDupNat (l.map (·.attrId))) (x y : MftAttr) (hx : x ∈ l) (hy : y ∈ l) (e : x.attrId = y.attrId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MftAttr_attrId_ax_hh (l : List MftAttr) (a : MftAttr) (hn : NoDupNat (l.map (·.attrId))) (h : ∀ y ∈ l, y.attrId ≠ a.attrId) : NoDupNat ((l ++ [a]).map (·.attrId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateAttr_yw (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (x : MftAttr) (h : x ∈ updateAttr aid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.attrId = aid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateAttr] at h
  | cons a0 t ih => simp only [updateAttr] at h; grind
theorem updateAttr_yz_hh (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (h : ∀ y ∈ l, y.attrId ≠ aid0) : updateAttr aid0 fn0 l = l := by
  induction l with
  | nil => simp [updateAttr]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateAttr, *]
theorem updateAttr_attrId_yk_hh (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (hf : ∀ y, (fn0 y).attrId = y.attrId) (hn : (l.map (·.attrId)).Nodup) (x : MftAttr) (h : x ∈ updateAttr aid0 fn0 l) : (x ∈ l ∧ x.attrId ≠ aid0) ∨ ∃ y ∈ l, y.attrId = aid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateAttr] at h
  | cons a0 t ih => have hz := updateAttr_yz_hh aid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateAttr] at h; grind
theorem sumResidentBytes_updateAttr_ym_hh  (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (e : MftAttr) (hn : (l.map (·.attrId)).Nodup) (hm : e ∈ l) (hk : e.attrId = aid0) : sumResidentBytes  (updateAttr aid0 fn0 l) + sumResidentBytes  [e] = sumResidentBytes  l + sumResidentBytes  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateAttr_yz_hh aid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateAttr, sumResidentBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.attrId = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateAttr, sumResidentBytes, c] at *; omega
theorem sumResidentBytes_updateAttr_NoDupNat_yp_hh  (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (e : MftAttr) (hn : NoDupNat (l.map (·.attrId))) (hm : e ∈ l) (hk : e.attrId = aid0) : sumResidentBytes  (updateAttr aid0 fn0 l) + sumResidentBytes  [e] = sumResidentBytes  l + sumResidentBytes  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumResidentBytes_updateAttr_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumResidentBytes_updateAttr_NoDupNat_yp_hh => sumResidentBytes  (updateAttr aid0 fn0 l), e ∈ l
theorem updateAttr_findAttr_fs (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (hf : ∀ y, (fn0 y).attrId = y.attrId) : findAttr aid0 (updateAttr aid0 fn0 l) = (findAttr aid0 l).map fn0 := by
  induction l with
  | nil => simp [updateAttr, findAttr]
  | cons a0 t ih => by_cases c : a0.attrId = aid0 <;> simp [updateAttr, findAttr, c, hf, ih]
theorem updateAttr_findAttr_fo (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (j : Nat) (hf : ∀ y, (fn0 y).attrId = y.attrId) (hj : j ≠ aid0) : findAttr j (updateAttr aid0 fn0 l) = findAttr j l := by
  induction l with
  | nil => simp [updateAttr, findAttr]
  | cons a0 t ih => by_cases c : a0.attrId = aid0 <;> by_cases c2 : a0.attrId = j <;> first | (simp [updateAttr, findAttr, c, c2, hf, ih]; done) | (simp [updateAttr, findAttr, c, c2, hf, ih] <;> simp_all; done) | grind [updateAttr, findAttr]
theorem updateAttr_NoDupNat_yi_hh (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (y : MftAttr) (hn : NoDupNat (l.map (·.attrId))) (h : y ∈ l) : (y ∈ updateAttr aid0 fn0 l ∧ y.attrId ≠ aid0) ∨ (fn0 y ∈ updateAttr aid0 fn0 l ∧ y.attrId = aid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateAttr_yz_hh aid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.attrId = aid0
      · exact Or.inr ⟨by simp [updateAttr, c], c⟩
      · exact Or.inl ⟨by simp [updateAttr, c], c⟩
    · by_cases c : a0.attrId = aid0
      · have e : y.attrId ≠ aid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateAttr, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateAttr, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateAttr, c, q.1], q.2⟩
grind_pattern updateAttr_NoDupNat_yi_hh => updateAttr aid0 fn0 l, y ∈ l
theorem updateAttr_NoDupNat_ye_hh (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (e x : MftAttr) (hf : ∀ y, (fn0 y).attrId = y.attrId) (hn : NoDupNat (l.map (·.attrId))) (hm : e ∈ l) (hk : e.attrId = aid0) (h : x ∈ updateAttr aid0 fn0 l) : (x ∈ l ∧ x.attrId ≠ aid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateAttr_attrId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_MftAttr_attrId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateAttr_NoDupNat_ye_hh => x ∈ updateAttr aid0 fn0 l, e ∈ l
theorem updateAttr_NoDupNat_yk (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (hf : ∀ y, (fn0 y).attrId = y.attrId) (hn : NoDupNat (l.map (·.attrId))) (x : MftAttr) (h : x ∈ updateAttr aid0 fn0 l) : (x ∈ l ∧ x.attrId ≠ aid0) ∨ ∃ y ∈ l, y.attrId = aid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateAttr_attrId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findAttr_pk_hh (aid0 : Nat) (l : List MftAttr) (e : MftAttr) (h : findAttr aid0 l = some e) : e ∈ l ∧ (e.attrId == aid0) := by
  induction l generalizing e with
  | nil => simp [findAttr] at h
  | cons a0 t ih => first | grind [findAttr] | (simp only [findAttr] at h; (repeat' split at h) <;> grind)
grind_pattern findAttr_pk_hh => findAttr aid0 l, some e
theorem findAttr_pk (aid0 : Nat) (l : List MftAttr) (e : MftAttr) (h : findAttr aid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findAttr] at h
  | cons a0 t ih => first | grind [findAttr] | (simp only [findAttr] at h; (repeat' split at h) <;> grind)
theorem sumResidentBytes_ml_hh  (l : List MftAttr) (e : MftAttr) (h : e ∈ l) : sumResidentBytes  [e] ≤ sumResidentBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumResidentBytes]; omega
                    · have := ih g; simp only [sumResidentBytes] at *; omega
grind_pattern sumResidentBytes_ml_hh => sumResidentBytes  l, e ∈ l
theorem updateAttr_mp_hh (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) : updateAttr aid0 fn0 l = l.map (fun y => (if y.attrId == aid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateAttr, List.map_cons, ih]
theorem updateAttr_mp_e_hh (aid0 : Nat) (fn0 : MftAttr → MftAttr) (l : List MftAttr) (x : MftAttr) (h : x ∈ updateAttr aid0 fn0 l) : ∃ y ∈ l, x = (if y.attrId == aid0 then fn0 y else y) := by
  rw [updateAttr_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateAttr_mp_e_hh => x ∈ updateAttr aid0 fn0 l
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
def cn (g : MftAttr → Nat) : List MftAttr → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : MftAttr → Nat) (l : List MftAttr) (x : MftAttr) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : MftAttr → MftAttr) (l : List MftAttr) (h : i ∉ l.map (·.attrId)) : updateAttr i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateAttr]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : MftAttr → MftAttr) (l : List MftAttr) (p : MftAttr) (h : findAttr i l = some p) (n : NoDupNat (l.map (·.attrId))) (hk : (f p).attrId = p.attrId) : (p ∈ l ∧ p.attrId = i) ∧ (updateAttr i f l).map (·.attrId) = l.map (·.attrId) ∧ (∀ x ∈ updateAttr i f l, x = f p ∨ (x ∈ l ∧ x.attrId ≠ i)) ∧ (∀ g : MftAttr → Nat, cn g (updateAttr i f l) + g p = cn g l + g (f p)) ∧ findAttr i (updateAttr i f l) = some (f p) ∧ f p ∈ updateAttr i f l ∧ ∀ y ∈ l, y.attrId ≠ i → y ∈ updateAttr i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findAttr] at h; simp only [updateAttr]; split at h
    · rename_i z; cases h; have z' : p.attrId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findAttr]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.attrId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findAttr]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List MftAttr) (h : findAttr i l = none) : ∀ r ∈ l, r.attrId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findAttr] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List MftAttr) (h : findAttr i l = none) : i ∉ l.map (·.attrId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List MftAttr) (h : NoDupNat (l.map (·.attrId))) (d : MftAttr) (m : d ∈ l) : findAttr d.attrId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findAttr]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def SB (a : MftAttr) : Nat := match a.form with | .resident n => n | .nonResident _ _ => 0
theorem s1 (l : List MftAttr) : sumResidentBytes l = cn SB l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [sumResidentBytes, cn, ih]; unfold SB; cases a.form <;> rfl
def FR (rs : List RunEntry) : List (Nat × Nat) := rs.filterMap (fun r => r.lcn.map (fun l => (l, r.clen)))
def RA (a : MftAttr) : List (Nat × Nat) := match a.form with | .resident _ => [] | .nonResident _ rs => FR rs
def DJ (p q : Nat × Nat) : Prop := p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1
theorem dc (a : MftAttr) (l : List MftAttr) : allAllocRuns (a :: l) = RA a ++ allAllocRuns l := rfl
theorem pd (l : List (Nat × Nat)) : PairwiseDisjointLcn l ↔ l.Pairwise DJ := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a t ih => rw [List.pairwise_cons]; exact and_congr Iff.rfl ih
theorem pp (a b : List (Nat × Nat)) (h : a.Perm b) (g : b.Pairwise DJ) : a.Pairwise DJ := (h.pairwise_iff (fun h => Or.symm h)).2 g
theorem rs (i : Nat) (f : MftAttr → MftAttr) (l : List MftAttr) (p : MftAttr) (h : findAttr i l = some p) (n : NoDupNat (l.map (·.attrId))) : ∃ R, (allAllocRuns l).Perm (RA p ++ R) ∧ (allAllocRuns (updateAttr i f l)).Perm (RA (f p) ++ R) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findAttr] at h; split at h
    · rename_i z; cases h; refine ⟨allAllocRuns t, List.Perm.refl _, ?_⟩; simp only [updateAttr]; rw [if_pos z, uo i f t (by rw [← (by simpa using z : p.attrId = i)]; exact n.1)]; exact List.Perm.refl _
    · rename_i z; obtain ⟨R, r1, r2⟩ := ih h n.2; simp only [updateAttr]; rw [if_neg z, dc, dc]
      have T : ∀ x y z : List (Nat × Nat), (x ++ (y ++ z)).Perm (y ++ (x ++ z)) := fun x y z => by rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _
      exact ⟨RA a ++ R, (r1.append_left _).trans (T _ _ _), (r2.append_left _).trans (T _ _ _)⟩
def AV (c : Nat) (a : MftAttr) : Prop := match a.form with | .resident n => n = a.dataSize | .nonResident k rs => a.dataSize ≤ k * c ∧ VcnContiguous 0 k rs
theorem vp (rs : List RunEntry) (a b : Nat) (h : VcnContiguous a b rs) : ∀ q ∈ FR rs, 0 < q.2 := by
  induction rs generalizing a with
  | nil => intro q m; cases m
  | cons r t ih => intro q m; obtain ⟨x, m, e⟩ := List.mem_filterMap.1 m; rcases List.mem_cons.1 m with m | m
                   · rw [m] at e; cases z : r.lcn with
                     | none => rw [z] at e; cases e
                     | some l => rw [z] at e; cases e; exact h.2.1
                   · exact ih _ h.2.2 q (List.mem_filterMap.2 ⟨x, m, e⟩)
theorem ps (c : Nat) (l : List MftAttr) (h : ∀ a ∈ l, AV c a) : ∀ q ∈ allAllocRuns l, 0 < q.2 := by
  induction l with
  | nil => intro q m; cases m
  | cons a t ih => intro q m; rw [dc] at m; rcases List.mem_append.1 m with m | m
                   · have := h a (by simp); unfold AV at this; unfold RA at m; split at m
                     · cases m
                     · rename_i e; rw [e] at this; exact vp _ _ _ this.2 q m
                   · exact ih (fun a m => h a (List.mem_cons_of_mem _ m)) q m
theorem vc (n : RunEntry) (rs : List RunEntry) (a : Nat) (h : VcnContiguous a n.vcn rs) (z : 0 < n.clen) : VcnContiguous a (n.vcn + n.clen) (appendRunCoalesce n rs) := by
  induction rs generalizing a with
  | nil => exact ⟨h.symm, z, rfl⟩
  | cons r t ih =>
    obtain ⟨g1, g2, g3⟩ := h; cases t with
    | nil =>
      have g3 : r.vcn + r.clen = n.vcn := g3
      have M : VcnContiguous a (n.vcn + n.clen) [{ r with clen := r.clen + n.clen }] := ⟨g1, by (try dsimp only); omega, by show r.vcn + (r.clen + n.clen) = _; omega⟩
      have M2 : VcnContiguous a (n.vcn + n.clen) [r, n] := ⟨g1, g2, g3.symm, z, rfl⟩
      simp only [appendRunCoalesce]; split
      · split
        · exact M
        · exact M2
      · exact M
      · exact M2
    | cons r2 t2 => exact ⟨g1, g2, ih _ g3⟩
theorem fr (r : RunEntry) (t : List RunEntry) : FR (r :: t) = (match r.lcn with | none => [] | some l => [(l, r.clen)]) ++ FR t := by
  unfold FR; rw [List.filterMap_cons]; cases r.lcn <;> rfl
theorem ac (n : RunEntry) (rs : List RunEntry) (T : List (Nat × Nat)) (h : (FR rs ++ T).Pairwise DJ) (po : ∀ q ∈ FR rs ++ T, 0 < q.2) (c : ∀ l, n.lcn = some l → ∀ q ∈ FR rs ++ T, DJ (l, n.clen) q) : (FR (appendRunCoalesce n rs) ++ T).Pairwise DJ := by
  induction rs generalizing T with
  | nil => simp only [appendRunCoalesce]; rw [fr]; cases z : n.lcn with
           | none => exact h
           | some l => exact List.pairwise_cons.2 ⟨c l z, h⟩
  | cons r t ih =>
    cases t with
    | nil =>
      simp only [appendRunCoalesce]; cases z1 : r.lcn with
      | none =>
        cases z2 : n.lcn with
        | none => rw [fr] at h ⊢; (try dsimp only); rw [z1] at h; exact h
        | some l =>
          (try dsimp only); rw [fr, z1, fr, z2]; rw [fr, z1] at h c; exact List.pairwise_cons.2 ⟨c l z2, h⟩
      | some k =>
        rw [fr, z1] at h c po; have h' := List.pairwise_cons.1 h; cases z2 : n.lcn with
        | none => (try dsimp only); rw [fr, z1, fr, z2]; exact h
        | some l =>
          (try dsimp only); split
          · rename_i e; have e : k + r.clen = l := by simpa using e
            rw [fr]; (try dsimp only); (try rw [z1]); refine List.pairwise_cons.2 ⟨fun q m => ?_, h'.2⟩
            have x1 := h'.1 q m; have x2 := c l z2 q (List.mem_cons_of_mem _ m); have x3 := po q (List.mem_cons_of_mem _ m); unfold DJ at *; (try dsimp only at *); omega
          · rw [fr, z1, fr, z2]; have x := c l z2; refine List.pairwise_cons.2 ⟨fun q m => ?_, List.pairwise_cons.2 ⟨fun q m => x q (List.mem_cons_of_mem _ m), h'.2⟩⟩
            rcases List.mem_cons.1 m with m | m
            · rw [m]; exact Or.symm (x _ List.mem_cons_self)
            · exact h'.1 q m
    | cons r2 t2 =>
      have E : appendRunCoalesce n (r :: r2 :: t2) = r :: appendRunCoalesce n (r2 :: t2) := rfl
      rw [E, fr]; rw [fr] at h c po; cases z : r.lcn with
      | none => rw [z] at h c po; exact ih T h po c
      | some k =>
        rw [z] at h c po; have p : ∀ X : List (Nat × Nat), ((k, r.clen) :: (X ++ T)).Perm (X ++ (k, r.clen) :: T) := fun X => List.perm_middle.symm
        exact pp _ _ (p _) (ih ((k, r.clen) :: T) (pp _ _ (p _).symm h) (fun q m => po q ((p _).mem_iff.2 m)) fun l e q m => c l e q ((p _).mem_iff.2 m))
theorem up (s : NtfsState) (h : ValidNtfs s) (i : Nat) (p : MftAttr) (e : findAttr i s.attrs = some p) (f : MftAttr → MftAttr) (hk : (f p).attrId = p.attrId) (v : AV s.clusterSize (f p)) (U : Nat) (hU : SB p ≤ s.usedMftBytes → U + SB p = s.usedMftBytes + SB (f p)) (hc : U ≤ s.mftCap)
    (g : ∀ R, (∀ q ∈ RA p ++ R, q ∈ allAllocRuns s.attrs) → (∀ q ∈ RA p ++ R, 0 < q.2) → (RA p ++ R).Pairwise DJ → (RA (f p) ++ R).Pairwise DJ) (a b : Nat) : ValidNtfs ⟨s.mftCap, s.clusterSize, updateAttr i f s.attrs, U, a, b⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, -⟩ := ku i f _ p e h3 hk
  have cl : SB p ≤ cn SB s.attrs := by
    have m := a1; revert m; generalize s.attrs = l; intro m; induction l with
    | nil => cases m
    | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                     · rw [m]; omega
                     · have := ih m; omega
  have h7 : ∀ a ∈ s.attrs, AV s.clusterSize a := h7; have x := a4 SB; rw [s1] at h4; have hU := hU (by omega)
  obtain ⟨R, r1, r2⟩ := rs i f _ p e h3; have P := ps _ _ h7
  refine ⟨h1, h2, by rw [a2]; exact h3, by rw [s1]; (try dsimp only); omega, hc, (pd _).2 (pp _ _ r2 (g R (fun q m => r1.mem_iff.2 m) (fun q m => P q (r1.mem_iff.2 m)) (pp _ _ r1.symm ((pd _).1 h6)))), fun x m => ?_⟩
  rcases a3 x m with q | q
  · rw [q]; exact v
  · exact h7 x q.1
theorem lc (l c : Nat) (as : List MftAttr) (h : lcnConflicts l c as = false) : ∀ q ∈ allAllocRuns as, DJ (l, c) q := fun q m => by
  have : ¬ lcnOverlaps l c q.1 q.2 = true := fun k => by rw [lcnConflicts, List.any_eq_true.2 ⟨q, m, k⟩] at h; cases h
  simp only [lcnOverlaps, Bool.and_eq_true, decide_eq_true_eq] at this; unfold DJ; (try dsimp only); omega
theorem ceil (d c : Nat) (h : 0 < c) : d ≤ (d + c - 1) / c * c := by
  have a := Nat.div_add_mod (d + c - 1) c; have b := Nat.mod_lt (d + c - 1) h; rw [Nat.mul_comm] at a; omega
theorem step_ok (s : NtfsState) (o : NtfsOp) (h : ValidNtfs s) : ValidNtfs (stepNtfs s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have W : ∀ i p, findAttr i s.attrs = some p → AV s.clusterSize p := fun i p e => h7 p (ku i id _ p e h3 rfl).1.1
  cases o with
  | createResident i t z =>
    simp only [stepNtfs]; split
    · exact h
    · rename_i y; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at y
      refine ⟨h1, h2, ⟨gk _ _ (oi _ (Bool.eq_false_iff.2 y.1)), h3⟩, by simp only [sumResidentBytes]; omega, by (try dsimp only); omega, h6, fun x m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]
      · exact h7 x m
  | writeResident i z =>
    simp only [stepNtfs]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i k fe; split
        · exact h
        · exact up s h i p e _ (by rfl) (by rfl) _ (fun q => by simp only [SB, fe] at q ⊢; omega) (by omega) (fun R _ _ q => by simp only [RA, fe] at q ⊢; exact q) _ _
  | makeNonResident i l =>
    simp only [stepNtfs]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i k fe; split
        · exact h
        · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z
          exact up s h i p e _ (by rfl) (by show _ ∧ _; exact ⟨ceil _ _ h2, rfl, Nat.pos_of_ne_zero z.1.2, Nat.zero_add _⟩) _ (fun q => by simp only [SB, fe] at q ⊢; omega) (by omega) (fun R M _ q => by
            simp only [RA, fe] at q M ⊢; exact List.pairwise_cons.2 ⟨fun x m => lc _ _ _ (Bool.eq_false_iff.2 z.2) x (M x m), q⟩) _ _
  | appendRun i c o =>
    simp only [stepNtfs]; split
    · exact h
    · rename_i p e; have w := W i p e; split
      · exact h
      · rename_i k rs fe; simp only [AV, fe] at w
        have G : 0 < c → (∀ l, o = some l → lcnConflicts l c s.attrs = false) → ValidNtfs { s with attrs := updateAttr i (fun x => { x with form := .nonResident (k + c) (appendRunCoalesce { vcn := k, clen := c, lcn := o } rs) }) s.attrs } := fun c0 cc =>
          up s h i p e _ (by rfl) (by show _ ∧ _; exact ⟨by rw [Nat.add_mul]; exact Nat.le_trans w.1 (Nat.le_add_right _ _), vc ⟨k, c, o⟩ rs 0 w.2 c0⟩) _ (fun q => by simp only [SB, fe]) h5 (fun R M po q => by
            simp only [RA, fe] at q M po ⊢; exact ac ⟨k, c, o⟩ rs R q po fun l x q m => lc _ _ _ (cc l x) q (M q m)) _ _
        cases o with
        | none => (try dsimp only); split
                  · exact h
                  · rename_i z; exact G (Nat.pos_of_ne_zero (by simpa using z)) fun l x => (by cases x)
        | some l => (try dsimp only); split
                    · exact h
                    · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at z; exact G (Nat.pos_of_ne_zero z.1) fun l' x => by cases x; exact Bool.eq_false_iff.2 z.2
theorem c5 (s : NtfsState) (i : Nat) (a : MftAttr) (k l : Nat) (h : ValidNtfs s) (e : findAttr i s.attrs = some a) (f : a.form = .resident k) (d : a.dataSize > 0) (c : lcnConflicts l ((a.dataSize + s.clusterSize - 1) / s.clusterSize) s.attrs = false) : ∃ b, findAttr i (stepNtfs s (.makeNonResident i l)).attrs = some b ∧ b.dataSize = a.dataSize ∧ b.form = .nonResident ((a.dataSize + s.clusterSize - 1) / s.clusterSize) [{ vcn := 0, clen := (a.dataSize + s.clusterSize - 1) / s.clusterSize, lcn := some l }] := by
  have n : (a.dataSize + s.clusterSize - 1) / s.clusterSize ≠ 0 := fun q => by have := ceil a.dataSize _ h.2.1; rw [q] at this; omega
  simp only [stepNtfs, e, f]; rw [if_neg (by simp only [c, Bool.or_eq_true, beq_iff_eq, not_or]; exact ⟨⟨by omega, n⟩, by simp⟩)]
  exact ⟨_, (ku i (fun x => { x with form := .nonResident ((a.dataSize + s.clusterSize - 1) / s.clusterSize) [{ vcn := 0, clen := (a.dataSize + s.clusterSize - 1) / s.clusterSize, lcn := some l }] }) _ a e h.2.2.1 rfl).2.2.2.2.1, rfl, rfl⟩
theorem lk (v n : Nat) (rs : List RunEntry) (a : Nat) (h : VcnContiguous a n rs) (h1 : a ≤ v) (h2 : v < n) : (lookupVcn v rs).isSome = true := by
  induction rs generalizing a with
  | nil => have h : a = n := h; omega
  | cons r t ih => obtain ⟨g1, g2, g3⟩ := h; simp only [lookupVcn]; split
                   · rfl
                   · rename_i z; simp only [Bool.and_eq_true, decide_eq_true_eq] at z; exact ih _ g3 (by omega)
theorem c8 (s : NtfsState) (a : MftAttr) (k : Nat) (rs : List RunEntry) (v : Nat) (h : ValidNtfs s) (m : a ∈ s.attrs) (f : a.form = .nonResident k rs) (l : v < k) : (lookupVcn v rs).isSome = true := by
  have w : AV s.clusterSize a := h.2.2.2.2.2.2 a m; simp only [AV, f] at w; exact lk v k rs 0 w.2 (Nat.zero_le _) l
theorem c4 (s : NtfsState) (i : Nat) (a : MftAttr) (k l : Nat) (h : ValidNtfs s) (e : findAttr i s.attrs = some a) (f : a.form = .resident k) (d : a.dataSize > 0) (c : lcnConflicts l ((a.dataSize + s.clusterSize - 1) / s.clusterSize) s.attrs = false) : (stepNtfs s (.makeNonResident i l)).usedMftBytes + a.dataSize = s.usedMftBytes := by
  have m := (ku i id _ a e h.2.2.1 rfl).1.1; have v : AV s.clusterSize a := h.2.2.2.2.2.2 a m; simp only [AV, f] at v
  have n : (a.dataSize + s.clusterSize - 1) / s.clusterSize ≠ 0 := fun q => by have := ceil a.dataSize _ h.2.1; rw [q] at this; omega
  have cl : SB a ≤ cn SB s.attrs := by
    revert m; generalize s.attrs = l; intro m; induction l with
    | nil => cases m
    | cons b t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                     · rw [m]; omega
                     · have := ih m; omega
  have u := h.2.2.2.1; rw [s1] at u; simp only [SB, f] at cl
  simp only [stepNtfs, e, f]; rw [if_neg (by simp only [c, Bool.or_eq_true, beq_iff_eq, not_or]; exact ⟨⟨by omega, n⟩, by simp⟩)]; (try dsimp only); omega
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
--nohint mf
--nohint SB
--nohint s1
--nohint FR
--nohint RA
--nohint DJ
--nohint dc
--nohint pd
--nohint pp
--nohint rs
--nohint AV
--nohint vp
--nohint ps
--nohint vc
--nohint fr
--nohint ac
--nohint up
--nohint lc
--nohint ceil
--nohint c4



theorem run_ok (ops : List NtfsOp) : ∀ s, ValidNtfs s → ValidNtfs (runNtfs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNtfs, initNtfs, NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, VcnContiguous, PairwiseDisjointLcn, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8]; done) | grind [ValidNtfs, initNtfs, NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, VcnContiguous, PairwiseDisjointLcn, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8] | (simp [ValidNtfs, initNtfs, NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, VcnContiguous, PairwiseDisjointLcn, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8]; omega))
  · (simp_all [NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, initNtfs, stepNtfs, runNtfs, VcnContiguous, PairwiseDisjointLcn, ValidNtfs, ntfsWitness, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8]; done)
  · (simp_all [NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, initNtfs, stepNtfs, runNtfs, VcnContiguous, PairwiseDisjointLcn, ValidNtfs, ntfsWitness, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8]; done)
  · (simp_all [NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, initNtfs, stepNtfs, runNtfs, VcnContiguous, PairwiseDisjointLcn, ValidNtfs, ntfsWitness, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8]; done)
  · exact c4 _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  · exact c5 _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  · grind [ValidNtfs, stepNtfs, NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, VcnContiguous, PairwiseDisjointLcn, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8]
  · grind [ValidNtfs, stepNtfs, NoDupNat, findAttr, updateAttr, sumResidentBytes, lcnOverlaps, allAllocRuns, lcnConflicts, appendRunCoalesce, lookupVcn, VcnContiguous, PairwiseDisjointLcn, findAttr_mem, findAttr_none, findAttr_isNone, sumResidentBytes_findAttr_le, sumResidentBytes_append, NoDupNat_append, updateAttr_len_le, updateAttr_len_eq, NoDupNat_app, NoDupNat_cat, findAttr_gs, findAttr_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumResidentBytes_app_add, NoDupNat_attrId_ap_id, NoDupNat_attrId_updateAttr_id, updateAttr_yw, updateAttr_findAttr_fs, updateAttr_findAttr_fo, updateAttr_NoDupNat_yk, findAttr_pk, c5, lk, c8]
  · rename_i h m f l; exact c8 _ _ _ _ _ h m f l
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
