/-
  AutoPrize (autoprize.org), problem linux-mm-sparsemem-section-state-bit-mono-pfn-bijection
  Accepted 2026-12-31, proof id 61245, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSec_mem (k : Nat) (l : List MemSection) (e : MemSection) (h : findSec k l = some e) : e ∈ l ∧ e.secNr = k := by
  induction l <;> first | grind [findSec] | grind (splits := 20) [findSec, Option.isSome]
theorem findSec_none (k : Nat) (l : List MemSection) (h : findSec k l = none) : ∀ e ∈ l, e.secNr ≠ k := by
  induction l <;> first | grind [findSec] | grind (splits := 20) [findSec, Option.isSome]
theorem findSec_isNone (k : Nat) (l : List MemSection) (h : (findSec k l).isSome = false) : findSec k l = none := by
  induction l <;> first | grind [findSec, Option.isSome] | grind (splits := 20) [findSec, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateSec_len_le (nr : Nat) (fn : MemSection → MemSection) (l : List MemSection) : (updateSec nr fn l).length ≤ l.length := by
  induction l <;> first | grind [updateSec] | grind (splits := 20) [updateSec, Option.isSome]
theorem updateSec_len_eq (nr : Nat) (fn : MemSection → MemSection) (l : List MemSection) : (updateSec nr fn l).length = l.length := by
  induction l <;> first | grind [updateSec] | grind (splits := 20) [updateSec, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findSec_gs (nr : Nat) (l : List MemSection) (x : MemSection) (h : findSec nr l = some x) : x ∈ l ∧ (x.secNr == nr) := by
  induction l <;> first | grind [findSec] | grind (splits := 20) [findSec, Option.isSome]
theorem findSec_gn (nr : Nat) (l : List MemSection) (h : findSec nr l = none) : ∀ x ∈ l, ¬(x.secNr == nr) := by
  induction l <;> first | grind [findSec] | grind (splits := 20) [findSec, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countFlag_app_add (p : MemSection → Bool) (l m : List MemSection) : countFlag p (l ++ m) = countFlag p l + countFlag p m := by
  induction l <;> first | grind [countFlag] | grind (splits := 20) [countFlag, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_secNr_ap_id (a : MemSection) (l : List MemSection) (h : NoDupNat (l.map (·.secNr))) (h2 : ∀ x ∈ l, x.secNr ≠ a.secNr) : NoDupNat ((l ++ [a]).map (·.secNr)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSec_secNr_s_hh (nr : Nat) (fn : MemSection → MemSection) (l : List MemSection) (hf_fn : ∀ x, (fn x).secNr = x.secNr) : ((updateSec nr fn l).map (·.secNr)).Sublist (l.map (·.secNr)) := by
  induction l with
  | nil => simp [updateSec]
  | cons a0 t ih =>
    simp only [updateSec, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_secNr_updateSec_id (nr : Nat) (fn : MemSection → MemSection) (l : List MemSection) (hf_fn : ∀ x, (fn x).secNr = x.secNr) (h : NoDupNat (l.map (·.secNr))) : NoDupNat ((updateSec nr fn l).map (·.secNr)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateSec_secNr_s_hh nr fn l hf_fn)
theorem countFlag_findSec_fle (p : MemSection → Bool) (k0 : Nat) (l0 : List MemSection) (e0 : MemSection) (h : findSec k0 l0 = some e0) : (if p e0 then 1 else 0) ≤ countFlag p l0 := by
  induction l0 with
  | nil => simp [findSec] at h
  | cons a0 t0 ih =>
    simp only [findSec] at h; split at h
    · cases h; simp only [countFlag]; omega
    · have := ih h; simp only [countFlag]; omega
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
theorem NoDupNat_MemSection_secNr_uq_hh (l : List MemSection) (hn : NoDupNat (l.map (·.secNr))) (x y : MemSection) (hx : x ∈ l) (hy : y ∈ l) (e : x.secNr = y.secNr) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MemSection_secNr_ax_hh (l : List MemSection) (a : MemSection) (hn : NoDupNat (l.map (·.secNr))) (h : ∀ y ∈ l, y.secNr ≠ a.secNr) : NoDupNat ((l ++ [a]).map (·.secNr)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateSec_yw (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (x : MemSection) (h : x ∈ updateSec nr0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.secNr = nr0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSec] at h
  | cons a0 t ih => simp only [updateSec] at h; grind
theorem updateSec_yz_hh (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (h : ∀ y ∈ l, y.secNr ≠ nr0) : updateSec nr0 fn0 l = l := by
  induction l with
  | nil => simp [updateSec]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateSec, *]
theorem updateSec_secNr_yk_hh (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (hf : ∀ y, (fn0 y).secNr = y.secNr) (hn : (l.map (·.secNr)).Nodup) (x : MemSection) (h : x ∈ updateSec nr0 fn0 l) : (x ∈ l ∧ x.secNr ≠ nr0) ∨ ∃ y ∈ l, y.secNr = nr0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSec] at h
  | cons a0 t ih => have hz := updateSec_yz_hh nr0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateSec] at h; grind
theorem countFlag_updateSec_ym_hh (p0 : MemSection → Bool) (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (e : MemSection) (hn : (l.map (·.secNr)).Nodup) (hm : e ∈ l) (hk : e.secNr = nr0) : countFlag p0 (updateSec nr0 fn0 l) + countFlag p0 [e] = countFlag p0 l + countFlag p0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateSec_yz_hh nr0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateSec, countFlag, w, hk]; try omega
    · have := i g; have c : ¬ (a0.secNr = nr0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateSec, countFlag, c] at *; omega
theorem countFlag_updateSec_NoDupNat_yp_hh (p0 : MemSection → Bool) (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (e : MemSection) (hn : NoDupNat (l.map (·.secNr))) (hm : e ∈ l) (hk : e.secNr = nr0) : countFlag p0 (updateSec nr0 fn0 l) + countFlag p0 [e] = countFlag p0 l + countFlag p0 [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countFlag_updateSec_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countFlag_updateSec_NoDupNat_yp_hh => countFlag p0 (updateSec nr0 fn0 l), e ∈ l
theorem updateSec_findSec_fs (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (hf : ∀ y, (fn0 y).secNr = y.secNr) : findSec nr0 (updateSec nr0 fn0 l) = (findSec nr0 l).map fn0 := by
  induction l with
  | nil => simp [updateSec, findSec]
  | cons a0 t ih => by_cases c : a0.secNr = nr0 <;> simp [updateSec, findSec, c, hf, ih]
theorem updateSec_findSec_fo (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (j : Nat) (hf : ∀ y, (fn0 y).secNr = y.secNr) (hj : j ≠ nr0) : findSec j (updateSec nr0 fn0 l) = findSec j l := by
  induction l with
  | nil => simp [updateSec, findSec]
  | cons a0 t ih => by_cases c : a0.secNr = nr0 <;> by_cases c2 : a0.secNr = j <;> first | (simp [updateSec, findSec, c, c2, hf, ih]; done) | (simp [updateSec, findSec, c, c2, hf, ih] <;> simp_all; done) | grind [updateSec, findSec]
theorem updateSec_NoDupNat_yi_hh (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (y : MemSection) (hn : NoDupNat (l.map (·.secNr))) (h : y ∈ l) : (y ∈ updateSec nr0 fn0 l ∧ y.secNr ≠ nr0) ∨ (fn0 y ∈ updateSec nr0 fn0 l ∧ y.secNr = nr0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateSec_yz_hh nr0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.secNr = nr0
      · exact Or.inr ⟨by simp [updateSec, c], c⟩
      · exact Or.inl ⟨by simp [updateSec, c], c⟩
    · by_cases c : a0.secNr = nr0
      · have e : y.secNr ≠ nr0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateSec, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateSec, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateSec, c, q.1], q.2⟩
grind_pattern updateSec_NoDupNat_yi_hh => updateSec nr0 fn0 l, y ∈ l
theorem updateSec_NoDupNat_ye_hh (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (e x : MemSection) (hf : ∀ y, (fn0 y).secNr = y.secNr) (hn : NoDupNat (l.map (·.secNr))) (hm : e ∈ l) (hk : e.secNr = nr0) (h : x ∈ updateSec nr0 fn0 l) : (x ∈ l ∧ x.secNr ≠ nr0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateSec_secNr_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_MemSection_secNr_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateSec_NoDupNat_ye_hh => x ∈ updateSec nr0 fn0 l, e ∈ l
theorem updateSec_NoDupNat_yk (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (hf : ∀ y, (fn0 y).secNr = y.secNr) (hn : NoDupNat (l.map (·.secNr))) (x : MemSection) (h : x ∈ updateSec nr0 fn0 l) : (x ∈ l ∧ x.secNr ≠ nr0) ∨ ∃ y ∈ l, y.secNr = nr0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateSec_secNr_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSec_pk_hh (nr0 : Nat) (l : List MemSection) (e : MemSection) (h : findSec nr0 l = some e) : e ∈ l ∧ (e.secNr == nr0) := by
  induction l generalizing e with
  | nil => simp [findSec] at h
  | cons a0 t ih => first | grind [findSec] | (simp only [findSec] at h; (repeat' split at h) <;> grind)
grind_pattern findSec_pk_hh => findSec nr0 l, some e
theorem findSec_pk (nr0 : Nat) (l : List MemSection) (e : MemSection) (h : findSec nr0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSec] at h
  | cons a0 t ih => first | grind [findSec] | (simp only [findSec] at h; (repeat' split at h) <;> grind)
theorem countFlag_ml_hh (p0 : MemSection → Bool) (l : List MemSection) (e : MemSection) (h : e ∈ l) : countFlag p0 [e] ≤ countFlag p0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countFlag]; omega
                    · have := ih g; simp only [countFlag] at *; omega
grind_pattern countFlag_ml_hh => countFlag p0 l, e ∈ l
theorem updateSec_mp_hh (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) : updateSec nr0 fn0 l = l.map (fun y => (if y.secNr == nr0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateSec, List.map_cons, ih]
theorem updateSec_mp_e_hh (nr0 : Nat) (fn0 : MemSection → MemSection) (l : List MemSection) (x : MemSection) (h : x ∈ updateSec nr0 fn0 l) : ∃ y ∈ l, x = (if y.secNr == nr0 then fn0 y else y) := by
  rw [updateSec_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateSec_mp_e_hh => x ∈ updateSec nr0 fn0 l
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
def cn (g : MemSection → Nat) : List MemSection → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : MemSection → Nat) (l : List MemSection) (x : MemSection) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : MemSection → MemSection) (l : List MemSection) (h : i ∉ l.map (·.secNr)) : updateSec i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateSec]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : MemSection → MemSection) (l : List MemSection) (p : MemSection) (h : findSec i l = some p) (n : NoDupNat (l.map (·.secNr))) (hk : (f p).secNr = p.secNr) : (p ∈ l ∧ p.secNr = i) ∧ (updateSec i f l).map (·.secNr) = l.map (·.secNr) ∧ (∀ x ∈ updateSec i f l, x = f p ∨ (x ∈ l ∧ x.secNr ≠ i)) ∧ (∀ g : MemSection → Nat, cn g (updateSec i f l) + g p = cn g l + g (f p)) ∧ findSec i (updateSec i f l) = some (f p) ∧ f p ∈ updateSec i f l ∧ ∀ y ∈ l, y.secNr ≠ i → y ∈ updateSec i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findSec] at h; simp only [updateSec]; split at h
    · rename_i z; cases h; have z' : p.secNr = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findSec]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.secNr ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findSec]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List MemSection) (h : findSec i l = none) : ∀ r ∈ l, r.secNr ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findSec] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List MemSection) (h : findSec i l = none) : i ∉ l.map (·.secNr) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List MemSection) (h : NoDupNat (l.map (·.secNr))) (d : MemSection) (m : d ∈ l) : findSec d.secNr l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findSec]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def I (b : Bool) : Nat := if b then 1 else 0
theorem s1 (p : MemSection → Bool) (l : List MemSection) : countFlag p l = cn (fun x => I (p x)) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [countFlag, cn, ih, I]
def B (n : Nat) (sc : MemSection) : Prop := sc.secNr < n ∧ (sc.isOnline = true → sc.hasMemMap = true ∧ sc.present = true ∧ sc.activeSubsections > 0) ∧ (sc.isEarly = true → sc.hasMemMap = true ∧ sc.present = true) ∧ (sc.hasMemMap = true → sc.present = true ∧ sc.memMapBase > 0) ∧ sc.activeSubsections ≤ SUBSECTIONS_PER_SECTION
theorem sl (n : Nat) (l : List MemSection) (h : ∀ x ∈ l, B n x) : countFlag (·.isOnline) l ≤ countFlag (·.present) l ∧ countFlag (·.isEarly) l ≤ countFlag (·.present) l := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons a t ih =>
    obtain ⟨i1, i2⟩ := ih fun x m => h x (List.mem_cons_of_mem _ m); obtain ⟨-, b1, b2, -⟩ := h a (by simp); simp only [countFlag]
    constructor
    · by_cases q : a.isOnline = true
      · simp [q, (b1 q).2.1]; omega
      · simp [q]; omega
    · by_cases q : a.isEarly = true
      · simp [q, (b2 q).2]; omega
      · simp [q]; omega
theorem cl (g : MemSection → Nat) (l : List MemSection) (p : MemSection) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
def E (l : List MemSection) (i : Nat) : Prop := ∃ x, findSec i l = some x ∧ x.isEarly = true
def P (s t : SparseState) : Prop := ValidSparse t ∧ s.earlyCount ≤ t.earlyCount ∧ ∀ i, E s.sections i → E t.sections i
theorem up (s : SparseState) (h : ValidSparse s) (i : Nat) (p : MemSection) (e : findSec i s.sections = some p) (f : MemSection → MemSection) (hk : (f p).secNr = p.secNr) (v : B s.maxSections p → B s.maxSections (f p) ∧ (p.isEarly = true → (f p).isEarly = true)) (C O R : Nat)
    (Q : I p.present ≤ s.presentCount → I p.isOnline ≤ s.onlineCount → C + I p.present = s.presentCount + I (f p).present ∧ O + I p.isOnline = s.onlineCount + I (f p).isOnline ∧ R + I p.isEarly = s.earlyCount + I (f p).isEarly ∧ s.earlyCount ≤ R) (a : Nat) : P s ⟨s.maxSections, updateSec i f s.sections, C, O, R, a⟩ := by
  obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk; rw [s1] at h2 h3 h4
  have c1 := a4 (fun x => I x.present); have c2 := a4 (fun x => I x.isOnline); have c3 := a4 (fun x => I x.isEarly); (try dsimp only at c1 c2 c3)
  obtain ⟨o1, o2, o3, o4⟩ := Q (by rw [h2]; exact cl (fun x => I x.present) _ p a1) (by rw [h3]; exact cl (fun x => I x.isOnline) _ p a1); obtain ⟨v1, v2⟩ := v (h7 p a1)
  have N : ∀ x ∈ updateSec i f s.sections, B s.maxSections x := fun x m => (a3 x m).elim (fun q => by rw [q]; exact v1) fun q => h7 x q.1
  have t1 : C = countFlag (·.present) (updateSec i f s.sections) := by rw [s1]; omega
  have t2 : O = countFlag (·.isOnline) (updateSec i f s.sections) := by rw [s1]; omega
  have t3 : R = countFlag (·.isEarly) (updateSec i f s.sections) := by rw [s1]; omega
  have n1 : NoDupNat ((updateSec i f s.sections).map (·.secNr)) := by rw [a2]; exact h1
  refine ⟨⟨n1, t1, t2, t3, by (try dsimp only); rw [t1, t2]; exact (sl _ _ N).1, by (try dsimp only); rw [t1, t3]; exact (sl _ _ N).2, N⟩, o4, fun j ⟨x, x1, x2⟩ => ?_⟩
  by_cases z : j = i
  · rw [z] at x1 ⊢; rw [e] at x1; cases x1; exact ⟨_, a5, v2 x2⟩
  · have k := (ku j id _ x x1 h1 rfl).1; have := mf _ n1 x (a7 x k.1 (by rw [k.2]; exact z)); rw [k.2] at this; exact ⟨x, this, x2⟩
theorem sk (s : SparseState) (o : SparseOp) (h : ValidSparse s) : P s (stepSparse s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have W : ∀ i p, findSec i s.sections = some p → B s.maxSections p := fun i p e => h7 p (ku i id _ p e h1 rfl).1.1
  have T : P s s := ⟨h, Nat.le_refl _, fun _ q => q⟩
  cases o with
  | markPresent i =>
    simp only [stepSparse]; split
    · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
    · rename_i z; split
      · rename_i e; have g := gk _ _ e
        refine ⟨⟨⟨g, h1⟩, ?_, ?_, ?_, by (try dsimp only); omega, by (try dsimp only); omega, fun x m => ?_⟩, Nat.le_refl _, fun j ⟨x, x1, x2⟩ => ?_⟩
        · show s.presentCount + 1 = 1 + countFlag _ s.sections; omega
        · show s.onlineCount = 0 + countFlag _ s.sections; omega
        · show s.earlyCount = 0 + countFlag _ s.sections; omega
        · rcases List.mem_cons.1 m with m | m
          · rw [m]; exact ⟨Nat.lt_of_not_le z, fun k => (by cases k), fun k => (by cases k), fun k => (by cases k), Nat.zero_le _⟩
          · exact h7 x m
        · refine ⟨x, ?_, x2⟩; simp only [findSec]; rw [if_neg]; · exact x1
          simp only [beq_iff_eq]; intro q; rw [← q, e] at x1; cases x1
      · rename_i p e; have w := W i p e; split
        · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
        · rename_i y; have y : p.present = false := by simpa using y
          exact up s h i p e (fun x => { x with present := true }) rfl (fun w => ⟨⟨w.1, fun k => ⟨(w.2.1 k).1, rfl, (w.2.1 k).2.2⟩, fun k => ⟨(w.2.2.1 k).1, rfl⟩, fun k => ⟨rfl, (w.2.2.2.1 k).2⟩, w.2.2.2.2⟩, id⟩) _ _ _ (fun _ _ => ⟨by simp [I, y], rfl, rfl, Nat.le_refl _⟩) _
  | initMemMap i b =>
    simp only [stepSparse]; split
    · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
    · rename_i y; have y : b ≠ 0 := by simpa using y
      split
      · rename_i p e; split
        · rename_i z; simp only [Bool.and_eq_true, Bool.not_eq_true'] at z
          exact up s h i p e (fun x => { x with hasMemMap := true, memMapBase := b }) rfl (fun w => ⟨⟨w.1, fun k => ⟨rfl, (w.2.1 k).2⟩, fun k => ⟨rfl, (w.2.2.1 k).2⟩, fun _ => ⟨z.1, Nat.pos_of_ne_zero y⟩, w.2.2.2.2⟩, id⟩) _ _ _ (fun _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩) _
        · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
      · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
  | markEarly i =>
    simp only [stepSparse]; split
    · rename_i p e; have w := W i p e; split
      · rename_i z; simp only [Bool.and_eq_true, Bool.not_eq_true'] at z
        exact up s h i p e (fun x => { x with isEarly := true }) rfl (fun w => ⟨⟨w.1, w.2.1, fun _ => ⟨z.1.2, z.1.1⟩, w.2.2.2⟩, fun _ => rfl⟩) _ _ _ (fun _ _ => ⟨rfl, rfl, by simp [I, z.2], Nat.le_succ _⟩) _
      · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
    · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
  | onlineSection i =>
    simp only [stepSparse]; split
    · rename_i p e; have w := W i p e; split
      · rename_i z; simp only [Bool.and_eq_true, Bool.not_eq_true'] at z
        exact up s h i p e (fun x => { x with isOnline := true, activeSubsections := SUBSECTIONS_PER_SECTION }) rfl (fun w => ⟨⟨w.1, fun _ => ⟨z.1.2, z.1.1, show SUBSECTIONS_PER_SECTION > 0 by decide⟩, w.2.2.1, w.2.2.2.1, Nat.le_refl _⟩, id⟩) _ _ _ (fun _ _ => ⟨rfl, by simp [I, z.2], rfl, Nat.le_refl _⟩) _
      · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
    · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
  | offlineSection i =>
    simp only [stepSparse]; split
    · rename_i p e; have w := W i p e; split
      · rename_i z; simp only [Bool.and_eq_true, Bool.not_eq_true'] at z
        exact up s h i p e (fun x => { x with isOnline := false, activeSubsections := 0 }) rfl (fun w => ⟨⟨w.1, fun k => (by cases k), w.2.2.1, w.2.2.2.1, Nat.zero_le _⟩, id⟩) _ _ _ (fun _ u => ⟨rfl, by simp [I, z.1] at u ⊢; omega, rfl, Nat.le_refl _⟩) _
      · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
    · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
  | removeSection i =>
    simp only [stepSparse]; split
    · rename_i p e; have w := W i p e; split
      · rename_i z; simp only [Bool.and_eq_true, Bool.not_eq_true'] at z
        exact up s h i p e (fun x => { x with present := false, hasMemMap := false, memMapBase := 0, activeSubsections := 0 }) rfl (fun w => ⟨⟨w.1, fun k => absurd (z.1.2.symm.trans k) (by decide), fun k => absurd (z.2.symm.trans k) (by decide), fun k => (by cases k), Nat.zero_le _⟩, id⟩) _ _ _ (fun u _ => ⟨by simp [I, z.1.1] at u ⊢; omega, rfl, rfl, Nat.le_refl _⟩) _
      · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
    · exact ⟨h, Nat.le_refl _, fun _ q => q⟩
theorem step_ok (s : SparseState) (o : SparseOp) (h : ValidSparse s) : ValidSparse (stepSparse s o) := (sk s o h).1
theorem V (l : List SparseOp) (s : SparseState) (h : ValidSparse s) : P s (runSparse s l) := by
  induction l generalizing s with
  | nil => exact ⟨h, Nat.le_refl _, fun _ q => q⟩
  | cons o r ih => have a := sk s o h; have b := ih _ a.1; exact ⟨b.1, Nat.le_trans a.2.1 b.2.1, fun i q => b.2.2 i (a.2.2 i q)⟩
theorem cB (s : SparseState) (l : List SparseOp) (h : ValidSparse s) (i : Nat) (x : MemSection) (e : findSec i s.sections = some x) (g : x.isEarly = true) : ∃ y, findSec i (runSparse s l).sections = some y ∧ y.isEarly = true ∧ y.hasMemMap = true ∧ y.present = true := by
  have w := V l s h; obtain ⟨y, y1, y2⟩ := w.2.2 i ⟨x, e, g⟩
  exact ⟨y, y1, y2, (w.1.2.2.2.2.2.2 y (ku i id _ y y1 w.1.1 rfl).1.1).2.2.1 y2⟩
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
--nohint I
--nohint s1
--nohint B
--nohint sl
--nohint cl
--nohint E
--nohint P
--nohint up
--nohint sk
--nohint V
--nohint cB



theorem run_ok (ops : List SparseOp) : ∀ s, ValidSparse s → ValidSparse (runSparse s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxSections : Nat) : ValidSparse (initSparse maxSections) := by
  first | (simp [ValidSparse, initSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]; done) | grind [ValidSparse, initSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk] | (simp [ValidSparse, initSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]; omega)
theorem reach_ok (maxSections : Nat) (ops : List SparseOp) : ValidSparse (runSparse (initSparse maxSections) ops) := run_ok ops _ (init_ok maxSections)
grind_pattern reach_ok => runSparse (initSparse maxSections) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact (V _ (initSparse _) ⟨trivial, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun x m => (by cases m)⟩).1
  · rename_i h; exact (V _ _ h).2.1
  · rename_i h i x e g; exact cB _ _ h _ _ e g
  · grind [ValidSparse, stepSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]
  · grind [ValidSparse, stepSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]
  · grind [ValidSparse, stepSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]
  · (simp_all [NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, initSparse, stepSparse, runSparse, ValidSparse, sparseWitness, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]; done)
  · grind [ValidSparse, stepSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]
  · grind [ValidSparse, stepSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]
  · grind [ValidSparse, stepSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]
  · grind [ValidSparse, stepSparse, NoDupNat, PAGES_PER_SECTION, SUBSECTIONS_PER_SECTION, pfnToSectionNr, sectionNrToPfn, pfnSectionOffset, findSec, updateSec, countFlag, findSec_mem, findSec_none, findSec_isNone, NoDupNat_append, updateSec_len_le, updateSec_len_eq, NoDupNat_app, NoDupNat_cat, findSec_gs, findSec_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countFlag_app_add, NoDupNat_secNr_ap_id, NoDupNat_secNr_updateSec_id, countFlag_findSec_fle, updateSec_yw, updateSec_findSec_fs, updateSec_findSec_fo, updateSec_NoDupNat_yk, findSec_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
