/-
  AutoPrize (autoprize.org), problem linux-fs-xfs-buf-pin-refcount-stale-no-writeback
  Accepted 2026-12-31, proof id 61211, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findBuf_mem (k : Nat) (l : List XfsBuf) (e : XfsBuf) (h : findBuf k l = some e) : e ∈ l ∧ e.bno = k := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem findBuf_none (k : Nat) (l : List XfsBuf) (h : findBuf k l = none) : ∀ e ∈ l, e.bno ≠ k := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem findBuf_isNone (k : Nat) (l : List XfsBuf) (h : (findBuf k l).isSome = false) : findBuf k l = none := by
  induction l <;> first | grind [findBuf, Option.isSome] | grind (splits := 20) [findBuf, Option.isSome, Option.isSome]
theorem sumPins_findBuf_le (k : Nat) (l : List XfsBuf) (e : XfsBuf) (h : findBuf k l = some e) : (e.pinCount) ≤ sumPins l := by
  induction l <;> first | grind [findBuf, sumPins] | grind (splits := 20) [findBuf, sumPins, Option.isSome]
theorem sumHold_findBuf_le (k : Nat) (l : List XfsBuf) (e : XfsBuf) (h : findBuf k l = some e) : (e.hold) ≤ sumHold l := by
  induction l <;> first | grind [findBuf, sumHold] | grind (splits := 20) [findBuf, sumHold, Option.isSome]
theorem sumPins_append (l m : List XfsBuf) : sumPins (l ++ m) = sumPins l + sumPins m := by
  induction l <;> first | grind [sumPins] | grind (splits := 20) [sumPins, Option.isSome]
theorem sumHold_append (l m : List XfsBuf) : sumHold (l ++ m) = sumHold l + sumHold m := by
  induction l <;> first | grind [sumHold] | grind (splits := 20) [sumHold, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateBuf_len_le (bno : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) : (updateBuf bno fn l).length ≤ l.length := by
  induction l <;> first | grind [updateBuf] | grind (splits := 20) [updateBuf, Option.isSome]
theorem updateBuf_len_eq (bno : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) : (updateBuf bno fn l).length = l.length := by
  induction l <;> first | grind [updateBuf] | grind (splits := 20) [updateBuf, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findBuf_gs (bno : Nat) (l : List XfsBuf) (x : XfsBuf) (h : findBuf bno l = some x) : x ∈ l ∧ (x.bno == bno) := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem findBuf_gn (bno : Nat) (l : List XfsBuf) (h : findBuf bno l = none) : ∀ x ∈ l, ¬(x.bno == bno) := by
  induction l <;> first | grind [findBuf] | grind (splits := 20) [findBuf, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumPins_app_add  (l m : List XfsBuf) : sumPins  (l ++ m) = sumPins  l + sumPins  m := by
  induction l <;> first | grind [sumPins] | grind (splits := 20) [sumPins, Option.isSome]
theorem sumHold_app_add  (l m : List XfsBuf) : sumHold  (l ++ m) = sumHold  l + sumHold  m := by
  induction l <;> first | grind [sumHold] | grind (splits := 20) [sumHold, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_bno_ap_id (a : XfsBuf) (l : List XfsBuf) (h : NoDupNat (l.map (·.bno))) (h2 : ∀ x ∈ l, x.bno ≠ a.bno) : NoDupNat ((l ++ [a]).map (·.bno)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateBuf_bno_s_hh (bno : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (hf_fn : ∀ x, (fn x).bno = x.bno) : ((updateBuf bno fn l).map (·.bno)).Sublist (l.map (·.bno)) := by
  induction l with
  | nil => simp [updateBuf]
  | cons a0 t ih =>
    simp only [updateBuf, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_bno_updateBuf_id (bno : Nat) (fn : XfsBuf → XfsBuf) (l : List XfsBuf) (hf_fn : ∀ x, (fn x).bno = x.bno) (h : NoDupNat (l.map (·.bno))) : NoDupNat ((updateBuf bno fn l).map (·.bno)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateBuf_bno_s_hh bno fn l hf_fn)
theorem sumPins_findBuf_fle  (k0 : Nat) (l0 : List XfsBuf) (e0 : XfsBuf) (h : findBuf k0 l0 = some e0) : e0.pinCount ≤ sumPins l0 := by
  induction l0 with
  | nil => simp [findBuf] at h
  | cons a0 t0 ih =>
    simp only [findBuf] at h; split at h
    · cases h; simp only [sumPins]; omega
    · have := ih h; simp only [sumPins]; omega
theorem sumHold_findBuf_fle  (k0 : Nat) (l0 : List XfsBuf) (e0 : XfsBuf) (h : findBuf k0 l0 = some e0) : e0.hold ≤ sumHold l0 := by
  induction l0 with
  | nil => simp [findBuf] at h
  | cons a0 t0 ih =>
    simp only [findBuf] at h; split at h
    · cases h; simp only [sumHold]; omega
    · have := ih h; simp only [sumHold]; omega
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
theorem NoDupNat_XfsBuf_bno_uq_hh (l : List XfsBuf) (hn : NoDupNat (l.map (·.bno))) (x y : XfsBuf) (hx : x ∈ l) (hy : y ∈ l) (e : x.bno = y.bno) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_XfsBuf_bno_ax_hh (l : List XfsBuf) (a : XfsBuf) (hn : NoDupNat (l.map (·.bno))) (h : ∀ y ∈ l, y.bno ≠ a.bno) : NoDupNat ((l ++ [a]).map (·.bno)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateBuf_yw (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (x : XfsBuf) (h : x ∈ updateBuf bno0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.bno = bno0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBuf] at h
  | cons a0 t ih => simp only [updateBuf] at h; grind
theorem updateBuf_yz_hh (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (h : ∀ y ∈ l, y.bno ≠ bno0) : updateBuf bno0 fn0 l = l := by
  induction l with
  | nil => simp [updateBuf]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateBuf, *]
theorem updateBuf_bno_yk_hh (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (hf : ∀ y, (fn0 y).bno = y.bno) (hn : (l.map (·.bno)).Nodup) (x : XfsBuf) (h : x ∈ updateBuf bno0 fn0 l) : (x ∈ l ∧ x.bno ≠ bno0) ∨ ∃ y ∈ l, y.bno = bno0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateBuf] at h
  | cons a0 t ih => have hz := updateBuf_yz_hh bno0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateBuf] at h; grind
theorem sumPins_updateBuf_ym_hh  (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (e : XfsBuf) (hn : (l.map (·.bno)).Nodup) (hm : e ∈ l) (hk : e.bno = bno0) : sumPins  (updateBuf bno0 fn0 l) + sumPins  [e] = sumPins  l + sumPins  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateBuf_yz_hh bno0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateBuf, sumPins, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bno = bno0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateBuf, sumPins, c] at *; omega
theorem sumPins_updateBuf_NoDupNat_yp_hh  (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (e : XfsBuf) (hn : NoDupNat (l.map (·.bno))) (hm : e ∈ l) (hk : e.bno = bno0) : sumPins  (updateBuf bno0 fn0 l) + sumPins  [e] = sumPins  l + sumPins  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumPins_updateBuf_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumPins_updateBuf_NoDupNat_yp_hh => sumPins  (updateBuf bno0 fn0 l), e ∈ l
theorem sumHold_updateBuf_ym_hh  (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (e : XfsBuf) (hn : (l.map (·.bno)).Nodup) (hm : e ∈ l) (hk : e.bno = bno0) : sumHold  (updateBuf bno0 fn0 l) + sumHold  [e] = sumHold  l + sumHold  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateBuf_yz_hh bno0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateBuf, sumHold, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bno = bno0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateBuf, sumHold, c] at *; omega
theorem sumHold_updateBuf_NoDupNat_yp_hh  (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (e : XfsBuf) (hn : NoDupNat (l.map (·.bno))) (hm : e ∈ l) (hk : e.bno = bno0) : sumHold  (updateBuf bno0 fn0 l) + sumHold  [e] = sumHold  l + sumHold  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumHold_updateBuf_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumHold_updateBuf_NoDupNat_yp_hh => sumHold  (updateBuf bno0 fn0 l), e ∈ l
theorem updateBuf_findBuf_fs (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (hf : ∀ y, (fn0 y).bno = y.bno) : findBuf bno0 (updateBuf bno0 fn0 l) = (findBuf bno0 l).map fn0 := by
  induction l with
  | nil => simp [updateBuf, findBuf]
  | cons a0 t ih => by_cases c : a0.bno = bno0 <;> simp [updateBuf, findBuf, c, hf, ih]
theorem updateBuf_findBuf_fo (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (j : Nat) (hf : ∀ y, (fn0 y).bno = y.bno) (hj : j ≠ bno0) : findBuf j (updateBuf bno0 fn0 l) = findBuf j l := by
  induction l with
  | nil => simp [updateBuf, findBuf]
  | cons a0 t ih => by_cases c : a0.bno = bno0 <;> by_cases c2 : a0.bno = j <;> first | (simp [updateBuf, findBuf, c, c2, hf, ih]; done) | (simp [updateBuf, findBuf, c, c2, hf, ih] <;> simp_all; done) | grind [updateBuf, findBuf]
theorem updateBuf_NoDupNat_yi_hh (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (y : XfsBuf) (hn : NoDupNat (l.map (·.bno))) (h : y ∈ l) : (y ∈ updateBuf bno0 fn0 l ∧ y.bno ≠ bno0) ∨ (fn0 y ∈ updateBuf bno0 fn0 l ∧ y.bno = bno0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateBuf_yz_hh bno0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.bno = bno0
      · exact Or.inr ⟨by simp [updateBuf, c], c⟩
      · exact Or.inl ⟨by simp [updateBuf, c], c⟩
    · by_cases c : a0.bno = bno0
      · have e : y.bno ≠ bno0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateBuf, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateBuf, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateBuf, c, q.1], q.2⟩
grind_pattern updateBuf_NoDupNat_yi_hh => updateBuf bno0 fn0 l, y ∈ l
theorem updateBuf_NoDupNat_ye_hh (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (e x : XfsBuf) (hf : ∀ y, (fn0 y).bno = y.bno) (hn : NoDupNat (l.map (·.bno))) (hm : e ∈ l) (hk : e.bno = bno0) (h : x ∈ updateBuf bno0 fn0 l) : (x ∈ l ∧ x.bno ≠ bno0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateBuf_bno_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_XfsBuf_bno_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateBuf_NoDupNat_ye_hh => x ∈ updateBuf bno0 fn0 l, e ∈ l
theorem updateBuf_NoDupNat_yk (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (hf : ∀ y, (fn0 y).bno = y.bno) (hn : NoDupNat (l.map (·.bno))) (x : XfsBuf) (h : x ∈ updateBuf bno0 fn0 l) : (x ∈ l ∧ x.bno ≠ bno0) ∨ ∃ y ∈ l, y.bno = bno0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateBuf_bno_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findBuf_pk_hh (bno0 : Nat) (l : List XfsBuf) (e : XfsBuf) (h : findBuf bno0 l = some e) : e ∈ l ∧ (e.bno == bno0) := by
  induction l generalizing e with
  | nil => simp [findBuf] at h
  | cons a0 t ih => first | grind [findBuf] | (simp only [findBuf] at h; (repeat' split at h) <;> grind)
grind_pattern findBuf_pk_hh => findBuf bno0 l, some e
theorem findBuf_pk (bno0 : Nat) (l : List XfsBuf) (e : XfsBuf) (h : findBuf bno0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findBuf] at h
  | cons a0 t ih => first | grind [findBuf] | (simp only [findBuf] at h; (repeat' split at h) <;> grind)
theorem sumPins_ml_hh  (l : List XfsBuf) (e : XfsBuf) (h : e ∈ l) : sumPins  [e] ≤ sumPins  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumPins]; omega
                    · have := ih g; simp only [sumPins] at *; omega
grind_pattern sumPins_ml_hh => sumPins  l, e ∈ l
theorem sumHold_ml_hh  (l : List XfsBuf) (e : XfsBuf) (h : e ∈ l) : sumHold  [e] ≤ sumHold  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumHold]; omega
                    · have := ih g; simp only [sumHold] at *; omega
grind_pattern sumHold_ml_hh => sumHold  l, e ∈ l
theorem updateBuf_mp_hh (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) : updateBuf bno0 fn0 l = l.map (fun y => (if y.bno == bno0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateBuf, List.map_cons, ih]
theorem updateBuf_mp_e_hh (bno0 : Nat) (fn0 : XfsBuf → XfsBuf) (l : List XfsBuf) (x : XfsBuf) (h : x ∈ updateBuf bno0 fn0 l) : ∃ y ∈ l, x = (if y.bno == bno0 then fn0 y else y) := by
  rw [updateBuf_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateBuf_mp_e_hh => x ∈ updateBuf bno0 fn0 l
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
def cn (g : XfsBuf → Nat) : List XfsBuf → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : XfsBuf → Nat) (l : List XfsBuf) (x : XfsBuf) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : XfsBuf → XfsBuf) (l : List XfsBuf) (h : i ∉ l.map (·.bno)) : updateBuf i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateBuf]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : XfsBuf → XfsBuf) (l : List XfsBuf) (p : XfsBuf) (h : findBuf i l = some p) (n : NoDupNat (l.map (·.bno))) (hk : (f p).bno = p.bno) : (p ∈ l ∧ p.bno = i) ∧ (updateBuf i f l).map (·.bno) = l.map (·.bno) ∧ (∀ x ∈ updateBuf i f l, x = f p ∨ (x ∈ l ∧ x.bno ≠ i)) ∧ (∀ g : XfsBuf → Nat, cn g (updateBuf i f l) + g p = cn g l + g (f p)) ∧ findBuf i (updateBuf i f l) = some (f p) ∧ f p ∈ updateBuf i f l ∧ ∀ y ∈ l, y.bno ≠ i → y ∈ updateBuf i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findBuf] at h; simp only [updateBuf]; split at h
    · rename_i z; cases h; have z' : p.bno = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findBuf]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.bno ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findBuf]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem s1 (l : List XfsBuf) : sumPins l = cn (fun x => x.pinCount) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumPins, cn, ih]
theorem s2 (l : List XfsBuf) : sumHold l = cn (fun x => x.hold) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumHold, cn, ih]
theorem cl (g : XfsBuf → Nat) (l : List XfsBuf) (p : XfsBuf) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
def B (b : XfsBuf) : Prop := ((b.locked = true ∨ b.pinCount > 0 ∨ b.inWriteback = true) → b.hold > 0) ∧ (b.inWriteback = true → b.locked = true ∧ b.stale = false ∧ b.pinCount = 0) ∧ (b.stale = true → b.dirty = false ∧ b.inWriteback = false ∧ b.pinCount = 0)
theorem up (s : XfsBufCache) (h : ValidXfsCache s) (i : Nat) (p : XfsBuf) (e : findBuf i s.bufs = some p) (f : XfsBuf → XfsBuf) (hk : (f p).bno = p.bno) (v : B p → B (f p)) (T H : Nat) (E : p.pinCount ≤ s.totalPins → p.hold ≤ s.totalHold → T + p.pinCount = s.totalPins + (f p).pinCount ∧ H + p.hold = s.totalHold + (f p).hold) (a b c d : Nat) : ValidXfsCache ⟨updateBuf i f s.bufs, T, H, a, b, c, d⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk; rw [s1] at h2; rw [s2] at h3
  have c1 := a4 (fun x => x.pinCount); have c2 := a4 (fun x => x.hold); have l1 := cl (fun x => x.pinCount) _ p a1; have l2 := cl (fun x => x.hold) _ p a1; (try dsimp only at c1 c2 l1 l2)
  obtain ⟨e1, e2⟩ := E (by omega) (by omega)
  exact ⟨by (try dsimp only); rw [a2]; exact h1, by (try dsimp only); rw [s1]; omega, by (try dsimp only); rw [s2]; omega, fun x m => (a3 x m).elim (fun q => by rw [q]; exact v (h4 p a1)) fun q => h4 x q.1⟩
theorem step_ok (s : XfsBufCache) (o : XfsBufOp) (h : ValidXfsCache s) : ValidXfsCache (stepXfs s o) := by
  cases o with
  | holdBuf i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
        · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
        · simp at z; (try dsimp only); omega
    · exact h
  | lockBuf i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
        · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
        · simp at z; (try dsimp only); omega
    · exact h
  | unlockBuf i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
        · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
        · simp at z; (try dsimp only); omega
    · exact h
  | pinBuf i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
        · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
        · simp at z; (try dsimp only); omega
    · exact h
  | unpinBuf i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
        · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
        · simp at z; (try dsimp only); omega
    · exact h
  | markStale i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
        · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
        · simp at z; (try dsimp only); omega
    · exact h
  | completeWriteback i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
        · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
        · simp at z; (try dsimp only); omega
    · exact h
  | releBuf i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; split
        · exact h
        · rename_i y; refine up s h i p e _ (by (try dsimp only); split <;> rfl) (fun w => ?_) _ _ (fun u v => ?_) _ _ _ _
          · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; dsimp only at z y ⊢; split
            · rename_i k; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
            · rename_i k; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
          · simp only [beq_iff_eq] at z ⊢; split <;> dsimp only <;> omega
    · exact h
  | submitWriteback i =>
    simp only [stepXfs]; split
    · rename_i p e; split
      · exact h
      · rename_i z; split
        · exact h
        · rename_i y; split
          · exact h
          · rename_i x; refine up s h i p e _ (by rfl) (fun w => ?_) _ _ (fun u v => ⟨by rfl, by rfl⟩) _ _ _ _
            obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := p; clear e h; simp only [B] at w ⊢; cases p4 <;> cases p5 <;> cases p6 <;> cases p7 <;> first | (simp at z w ⊢ <;> omega) | (simp at w ⊢ <;> omega) | (simp at z ⊢ <;> omega) | (simp at z w ⊢; done) | (simp at z w ⊢; simp [*]; done) | (simp at z w ⊢; simp_all <;> omega)
    · exact h
theorem ini (l : List Nat) (h : NoDupNat l) : ValidXfsCache (initXfs l) := by
  have Z : ∀ l : List Nat, sumPins (initXfs l).bufs = 0 ∧ sumHold (initXfs l).bufs = l.length := fun l => by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons a t ih => exact ⟨(Nat.zero_add _).trans ih.1, (congrArg (1 + ·) ih.2).trans (Nat.add_comm _ _)⟩
  refine ⟨by simp only [initXfs]; rw [List.map_map]; exact (List.map_id l).symm ▸ h, (Z l).1.symm, (Z l).2.symm, fun b m => ?_⟩
  obtain ⟨i, m, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨fun _ => Nat.one_pos, fun k => (by cases k), fun k => (by cases k)⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint s1
--nohint s2
--nohint cl
--nohint B
--nohint up
--nohint ini



theorem run_ok (ops : List XfsBufOp) : ∀ s, ValidXfsCache s → ValidXfsCache (runXfs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a; exact run_ok _ _ (ini _ a)
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · grind [ValidXfsCache, stepXfs, NoDupNat, findBuf, updateBuf, sumPins, sumHold, findBuf_mem, findBuf_none, findBuf_isNone, sumPins_findBuf_le, sumHold_findBuf_le, sumPins_append, sumHold_append, NoDupNat_append, updateBuf_len_le, updateBuf_len_eq, NoDupNat_app, NoDupNat_cat, findBuf_gs, findBuf_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumPins_app_add, sumHold_app_add, NoDupNat_bno_ap_id, NoDupNat_bno_updateBuf_id, sumPins_findBuf_fle, sumHold_findBuf_fle, updateBuf_yw, updateBuf_findBuf_fs, updateBuf_findBuf_fo, updateBuf_NoDupNat_yk, findBuf_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
