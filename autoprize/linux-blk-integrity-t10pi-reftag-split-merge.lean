/-
  AutoPrize (autoprize.org), problem linux-blk-integrity-t10pi-reftag-split-merge
  Accepted 2026-12-31, proof id 61218, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getBio_mem (k : Nat) (l : List PiBio) (e : PiBio) (h : getBio k l = some e) : e ∈ l ∧ e.bioId = k := by
  induction l <;> first | grind [getBio] | grind (splits := 20) [getBio, Option.isSome]
theorem getBio_none (k : Nat) (l : List PiBio) (h : getBio k l = none) : ∀ e ∈ l, e.bioId ≠ k := by
  induction l <;> first | grind [getBio] | grind (splits := 20) [getBio, Option.isSome]
theorem getBio_isNone (k : Nat) (l : List PiBio) (h : (getBio k l).isSome = false) : getBio k l = none := by
  induction l <;> first | grind [getBio, Option.isSome] | grind (splits := 20) [getBio, Option.isSome, Option.isSome]
theorem updateBio_mem (k : Nat) (fn : PiBio → PiBio) (l : List PiBio) (x : PiBio) (h : x ∈ updateBio k fn l) : x ∈ l ∨ ∃ e, getBio k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getBio, updateBio] | grind (splits := 20) [getBio, updateBio, Option.isSome]
theorem updateBio_same (k : Nat) (fn : PiBio → PiBio) (l : List PiBio) (hf : ∀ e, (fn e).bioId = e.bioId) : getBio k (updateBio k fn l) = (getBio k l).map fn := by
  induction l <;> first | grind [getBio, updateBio] | grind (splits := 20) [getBio, updateBio, Option.isSome]
theorem updateBio_other (k j : Nat) (fn : PiBio → PiBio) (l : List PiBio) (hf : ∀ e, (fn e).bioId = e.bioId) (h : j ≠ k) : getBio j (updateBio k fn l) = getBio j l := by
  induction l <;> first | grind [getBio, updateBio] | grind (splits := 20) [getBio, updateBio, Option.isSome]
theorem sumSectors_updateBio (k : Nat) (fn : PiBio → PiBio) (l : List PiBio) (e : PiBio) (h : getBio k l = some e) : sumSectors (updateBio k fn l) + (e.sectorCount) = sumSectors l + ((fn e).sectorCount) := by
  induction l <;> first | grind [getBio, updateBio, sumSectors] | grind (splits := 20) [getBio, updateBio, sumSectors, Option.isSome]
theorem sumSectors_getBio_le (k : Nat) (l : List PiBio) (e : PiBio) (h : getBio k l = some e) : (e.sectorCount) ≤ sumSectors l := by
  induction l <;> first | grind [getBio, sumSectors] | grind (splits := 20) [getBio, sumSectors, Option.isSome]
theorem sumSectors_removeBio (k : Nat) (l : List PiBio) (e : PiBio) (h : getBio k l = some e) : sumSectors (removeBio k l) + (e.sectorCount) = sumSectors l := by
  induction l <;> first | grind [getBio, removeBio, sumSectors] | grind (splits := 20) [getBio, removeBio, sumSectors, Option.isSome]
theorem removeBio_len (k : Nat) (l : List PiBio) (e : PiBio) (h : getBio k l = some e) : (removeBio k l).length + 1 = l.length := by
  induction l <;> first | grind [getBio, removeBio] | grind (splits := 20) [getBio, removeBio, Option.isSome]
theorem updateBio_length (k : Nat) (fn : PiBio → PiBio) (l : List PiBio) : (updateBio k fn l).length = l.length := by
  induction l <;> first | grind [updateBio] | grind (splits := 20) [updateBio, Option.isSome]
theorem removeBio_mem (k : Nat) (l : List PiBio) (x : PiBio) (h : x ∈ removeBio k l) : x ∈ l := by
  induction l <;> first | grind [removeBio] | grind (splits := 20) [removeBio, Option.isSome]
theorem sumSectors_append (l m : List PiBio) : sumSectors (l ++ m) = sumSectors l + sumSectors m := by
  induction l <;> first | grind [sumSectors] | grind (splits := 20) [sumSectors, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getBio_gs (bid : Nat) (l : List PiBio) (x : PiBio) (h : getBio bid l = some x) : x ∈ l ∧ (x.bioId == bid) := by
  induction l <;> first | grind [getBio] | grind (splits := 20) [getBio, Option.isSome]
theorem getBio_gn (bid : Nat) (l : List PiBio) (h : getBio bid l = none) : ∀ x ∈ l, ¬(x.bioId == bid) := by
  induction l <;> first | grind [getBio] | grind (splits := 20) [getBio, Option.isSome]
theorem removeBio_gm (bid : Nat) (l : List PiBio) (x : PiBio) (h : x ∈ removeBio bid l) : x ∈ l := by
  induction l <;> first | grind [removeBio] | grind (splits := 20) [removeBio, Option.isSome]
theorem removeBio_gk (bid : Nat) (l : List PiBio) (x : PiBio) (h : x ∈ l) (hc : ¬(x.bioId == bid)) : x ∈ removeBio bid l := by
  induction l <;> first | grind [removeBio] | grind (splits := 20) [removeBio, Option.isSome]
theorem removeBio_getBio_gl (bid : Nat) (l : List PiBio) (h : (getBio bid l).isSome = true) : (removeBio bid l).length + 1 = l.length := by
  induction l <;> first | grind [removeBio, getBio, Option.isSome] | grind (splits := 20) [removeBio, getBio, Option.isSome, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumSectors_app_add  (l m : List PiBio) : sumSectors  (l ++ m) = sumSectors  l + sumSectors  m := by
  induction l <;> first | grind [sumSectors] | grind (splits := 20) [sumSectors, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_bioId_ap_id (a : PiBio) (l : List PiBio) (h : NoDupNat (l.map (·.bioId))) (h2 : ∀ x ∈ l, x.bioId ≠ a.bioId) : NoDupNat ((l ++ [a]).map (·.bioId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeBio_bioId_s_hh (bid : Nat) (l : List PiBio) : ((removeBio bid l).map (·.bioId)).Sublist (l.map (·.bioId)) := by
  induction l with
  | nil => simp [removeBio]
  | cons a0 t ih =>
    simp only [removeBio, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_bioId_removeBio_id (bid : Nat) (l : List PiBio) (h : NoDupNat (l.map (·.bioId))) : NoDupNat ((removeBio bid l).map (·.bioId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeBio_bioId_s_hh bid l)
theorem updateBio_bioId_s_hh (bid : Nat) (f : PiBio → PiBio) (l : List PiBio) (hf_f : ∀ x, (f x).bioId = x.bioId) : ((updateBio bid f l).map (·.bioId)).Sublist (l.map (·.bioId)) := by
  induction l with
  | nil => simp [updateBio]
  | cons a0 t ih =>
    simp only [updateBio, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_bioId_updateBio_id (bid : Nat) (f : PiBio → PiBio) (l : List PiBio) (hf_f : ∀ x, (f x).bioId = x.bioId) (h : NoDupNat (l.map (·.bioId))) : NoDupNat ((updateBio bid f l).map (·.bioId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateBio_bioId_s_hh bid f l hf_f)
theorem sumSectors_getBio_fle  (k0 : Nat) (l0 : List PiBio) (e0 : PiBio) (h : getBio k0 l0 = some e0) : e0.sectorCount ≤ sumSectors l0 := by
  induction l0 with
  | nil => simp [getBio] at h
  | cons a0 t0 ih =>
    simp only [getBio] at h; split at h
    · cases h; simp only [sumSectors]; omega
    · have := ih h; simp only [sumSectors]; omega
theorem sumSectors_removeBio_frm  (k0 : Nat) (l0 : List PiBio) (e0 : PiBio) (h : getBio k0 l0 = some e0) : sumSectors (removeBio k0 l0) + e0.sectorCount = sumSectors l0 := by
  induction l0 with
  | nil => simp [getBio] at h
  | cons a0 t0 ih =>
    simp only [getBio] at h; simp only [removeBio]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumSectors]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumSectors]; omega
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
theorem NoDupNat_PiBio_bioId_uq_hh (l : List PiBio) (hn : NoDupNat (l.map (·.bioId))) (x y : PiBio) (hx : x ∈ l) (hy : y ∈ l) (e : x.bioId = y.bioId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PiBio_bioId_ax_hh (l : List PiBio) (a : PiBio) (hn : NoDupNat (l.map (·.bioId))) (h : ∀ y ∈ l, y.bioId ≠ a.bioId) : NoDupNat ((l ++ [a]).map (·.bioId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateBio_yw (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (x : PiBio) (h : x ∈ updateBio bid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.bioId = bid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateBio] at h
  | cons a0 t ih => simp only [updateBio] at h; grind
theorem updateBio_yz_hh (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (h : ∀ y ∈ l, y.bioId ≠ bid0) : updateBio bid0 f0 l = l := by
  induction l with
  | nil => simp [updateBio]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateBio, *]
theorem updateBio_bioId_yk_hh (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (hf : ∀ y, (f0 y).bioId = y.bioId) (hn : (l.map (·.bioId)).Nodup) (x : PiBio) (h : x ∈ updateBio bid0 f0 l) : (x ∈ l ∧ x.bioId ≠ bid0) ∨ ∃ y ∈ l, y.bioId = bid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateBio] at h
  | cons a0 t ih => have hz := updateBio_yz_hh bid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateBio] at h; grind
theorem sumSectors_updateBio_ym_hh  (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (e : PiBio) (hn : (l.map (·.bioId)).Nodup) (hm : e ∈ l) (hk : e.bioId = bid0) : sumSectors  (updateBio bid0 f0 l) + sumSectors  [e] = sumSectors  l + sumSectors  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateBio_yz_hh bid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateBio, sumSectors, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bioId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateBio, sumSectors, c] at *; omega
theorem sumSectors_updateBio_NoDupNat_yp_hh  (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (e : PiBio) (hn : NoDupNat (l.map (·.bioId))) (hm : e ∈ l) (hk : e.bioId = bid0) : sumSectors  (updateBio bid0 f0 l) + sumSectors  [e] = sumSectors  l + sumSectors  [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumSectors_updateBio_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumSectors_updateBio_NoDupNat_yp_hh => sumSectors  (updateBio bid0 f0 l), e ∈ l
theorem updateBio_getBio_fs (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (hf : ∀ y, (f0 y).bioId = y.bioId) : getBio bid0 (updateBio bid0 f0 l) = (getBio bid0 l).map f0 := by
  induction l with
  | nil => simp [updateBio, getBio]
  | cons a0 t ih => by_cases c : a0.bioId = bid0 <;> simp [updateBio, getBio, c, hf, ih]
theorem updateBio_getBio_fo (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (j : Nat) (hf : ∀ y, (f0 y).bioId = y.bioId) (hj : j ≠ bid0) : getBio j (updateBio bid0 f0 l) = getBio j l := by
  induction l with
  | nil => simp [updateBio, getBio]
  | cons a0 t ih => by_cases c : a0.bioId = bid0 <;> by_cases c2 : a0.bioId = j <;> first | (simp [updateBio, getBio, c, c2, hf, ih]; done) | (simp [updateBio, getBio, c, c2, hf, ih] <;> simp_all; done) | grind [updateBio, getBio]
theorem updateBio_NoDupNat_yi_hh (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (y : PiBio) (hn : NoDupNat (l.map (·.bioId))) (h : y ∈ l) : (y ∈ updateBio bid0 f0 l ∧ y.bioId ≠ bid0) ∨ (f0 y ∈ updateBio bid0 f0 l ∧ y.bioId = bid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateBio_yz_hh bid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.bioId = bid0
      · exact Or.inr ⟨by simp [updateBio, c], c⟩
      · exact Or.inl ⟨by simp [updateBio, c], c⟩
    · by_cases c : a0.bioId = bid0
      · have e : y.bioId ≠ bid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateBio, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateBio, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateBio, c, q.1], q.2⟩
grind_pattern updateBio_NoDupNat_yi_hh => updateBio bid0 f0 l, y ∈ l
theorem updateBio_NoDupNat_ye_hh (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (e x : PiBio) (hf : ∀ y, (f0 y).bioId = y.bioId) (hn : NoDupNat (l.map (·.bioId))) (hm : e ∈ l) (hk : e.bioId = bid0) (h : x ∈ updateBio bid0 f0 l) : (x ∈ l ∧ x.bioId ≠ bid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateBio_bioId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_PiBio_bioId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateBio_NoDupNat_ye_hh => x ∈ updateBio bid0 f0 l, e ∈ l
theorem updateBio_NoDupNat_yk (bid0 : Nat) (f0 : PiBio → PiBio) (l : List PiBio) (hf : ∀ y, (f0 y).bioId = y.bioId) (hn : NoDupNat (l.map (·.bioId))) (x : PiBio) (h : x ∈ updateBio bid0 f0 l) : (x ∈ l ∧ x.bioId ≠ bid0) ∨ ∃ y ∈ l, y.bioId = bid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateBio_bioId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getBio_pk_hh (bid0 : Nat) (l : List PiBio) (e : PiBio) (h : getBio bid0 l = some e) : e ∈ l ∧ (e.bioId == bid0) := by
  induction l generalizing e with
  | nil => simp [getBio] at h
  | cons a0 t ih => first | grind [getBio] | (simp only [getBio] at h; (repeat' split at h) <;> grind)
grind_pattern getBio_pk_hh => getBio bid0 l, some e
theorem getBio_pk (bid0 : Nat) (l : List PiBio) (e : PiBio) (h : getBio bid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getBio] at h
  | cons a0 t ih => first | grind [getBio] | (simp only [getBio] at h; (repeat' split at h) <;> grind)
theorem sumSectors_ml_hh  (l : List PiBio) (e : PiBio) (h : e ∈ l) : sumSectors  [e] ≤ sumSectors  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumSectors]; omega
                    · have := ih g; simp only [sumSectors] at *; omega
grind_pattern sumSectors_ml_hh => sumSectors  l, e ∈ l
theorem removeBio_rz_hh (bid0 : Nat) (l : List PiBio) (h : ∀ y ∈ l, y.bioId ≠ bid0) : removeBio bid0 l = l := by
  induction l with
  | nil => simp [removeBio]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeBio, *]
theorem removeBio_rk_hh (bid0 : Nat) (l : List PiBio) (hn : (l.map (·.bioId)).Nodup) (x : PiBio) : x ∈ removeBio bid0 l ↔ x ∈ l ∧ x.bioId ≠ bid0 := by
  induction l with
  | nil => simp [removeBio]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeBio_rz_hh bid0 t; have hm : ∀ y ∈ t, y.bioId ≠ a0.bioId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.bioId = bid0
    · have w := hz (by rw [← c]; exact hm); simp [removeBio, c, w]; grind
    · simp [removeBio, c, i]; grind
theorem sumSectors_removeBio_rm_hh  (bid0 : Nat) (l : List PiBio) (e : PiBio) (hn : (l.map (·.bioId)).Nodup) (hm : e ∈ l) (hk : e.bioId = bid0) : sumSectors  (removeBio bid0 l) + sumSectors  [e] = sumSectors  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeBio_rz_hh bid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeBio, sumSectors, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bioId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeBio, sumSectors, c] at *; omega
theorem List_length_removeBio_rm_hh  (bid0 : Nat) (l : List PiBio) (e : PiBio) (hn : (l.map (·.bioId)).Nodup) (hm : e ∈ l) (hk : e.bioId = bid0) : List.length  (removeBio bid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeBio_rz_hh bid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeBio, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.bioId = bid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeBio, List.length_cons, c] at *; omega
theorem removeBio_NoDupNat_ri (bid0 : Nat) (l : List PiBio) (hn : NoDupNat (l.map (·.bioId))) (x : PiBio) (h : x ∈ removeBio bid0 l) : x ∈ l ∧ x.bioId ≠ bid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeBio_rk_hh _ l hn x).1 h
theorem sumSectors_removeBio_NoDupNat_rp_hh  (bid0 : Nat) (l : List PiBio) (e : PiBio) (hn : NoDupNat (l.map (·.bioId))) (hm : e ∈ l) (hk : e.bioId = bid0) : sumSectors  (removeBio bid0 l) + sumSectors  [e] = sumSectors  l := by
  rw [NoDupNat_n_hh] at hn; exact sumSectors_removeBio_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumSectors_removeBio_NoDupNat_rp_hh => sumSectors  (removeBio bid0 l), e ∈ l
theorem List_length_removeBio_NoDupNat_rp_hh  (bid0 : Nat) (l : List PiBio) (e : PiBio) (hn : NoDupNat (l.map (·.bioId))) (hm : e ∈ l) (hk : e.bioId = bid0) : List.length  (removeBio bid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeBio_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeBio_NoDupNat_rp_hh => List.length  (removeBio bid0 l), e ∈ l
theorem sumSectors_removeBio_lx_hh  (bid0 : Nat) (l : List PiBio) : sumSectors  (removeBio bid0 l) ≤ sumSectors  l := by
  induction l with
  | nil => simp [removeBio, sumSectors]
  | cons a0 t ih => simp only [removeBio, sumSectors]; (repeat' split) <;> simp_all [sumSectors] <;> omega
grind_pattern sumSectors_removeBio_lx_hh => sumSectors  (removeBio bid0 l)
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
def cn (g : PiBio → Nat) : List PiBio → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : PiBio → Nat) (l : List PiBio) (x : PiBio) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : PiBio → PiBio) (l : List PiBio) (p : PiBio) (h : getBio i l = some p) (n : NoDupNat (l.map (·.bioId))) (hk : (f p).bioId = p.bioId) : (p ∈ l ∧ p.bioId = i) ∧ (updateBio i f l).map (·.bioId) = l.map (·.bioId) ∧ (∀ x ∈ updateBio i f l, x = f p ∨ (x ∈ l ∧ x.bioId ≠ i)) ∧ (∀ g : PiBio → Nat, cn g (updateBio i f l) + g p = cn g l + g (f p)) ∧ getBio i (updateBio i f l) = some (f p) ∧ f p ∈ updateBio i f l ∧ ∀ y ∈ l, y.bioId ≠ i → y ∈ updateBio i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getBio] at h; simp only [updateBio]; split at h
    · rename_i z; cases h; have z' : p.bioId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getBio]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.bioId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getBio]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List PiBio) (h : getBio i l = none) : ∀ r ∈ l, r.bioId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getBio] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List PiBio) (h : getBio i l = none) : i ∉ l.map (·.bioId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List PiBio) (h : NoDupNat (l.map (·.bioId))) (d : PiBio) (m : d ∈ l) : getBio d.bioId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getBio]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem rs (i : Nat) (l : List PiBio) : (removeBio i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeBio]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem s1 (l : List PiBio) : sumSectors l = cn (fun x => x.sectorCount) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumSectors, cn, ih]
theorem rc (i : Nat) (l : List PiBio) (p : PiBio) (h : getBio i l = some p) : sumSectors (removeBio i l) + p.sectorCount = sumSectors l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getBio] at h; simp only [removeBio]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [sumSectors]; omega
                   · rename_i z; rw [if_neg z]; have := ih h; simp only [sumSectors]; omega
theorem go (i j : Nat) (l : List PiBio) (n : j ≠ i) : getBio j (removeBio i l) = getBio j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeBio]; by_cases z : a.bioId = i
                   · rw [if_pos (by simpa using z)]; simp only [getBio]; rw [if_neg (by simp only [beq_iff_eq]; omega)]
                   · rw [if_neg (by simpa using z)]; simp only [getBio, ih]
abbrev V := verifyTuplesAux
theorem v1 (p : List Nat) (t : List PiTuple) (i k : Nat) (h : V i p t = true) : V i (p.take k) (t.take k) = true ∧ V (i + k) (p.drop k) (t.drop k) = true := by
  induction p generalizing t i k with
  | nil => cases t with
           | nil => simp [V, verifyTuplesAux]
           | cons a b => cases h
  | cons a r ih => cases t with
    | nil => cases h
    | cons b u =>
      cases k with
      | zero => exact ⟨rfl, h⟩
      | succ k => simp only [V, verifyTuplesAux, Bool.and_eq_true] at h; have q := ih u (i + 1) k h.2
                  simp only [V, List.take_succ_cons, List.drop_succ_cons, verifyTuplesAux, Bool.and_eq_true]; exact ⟨⟨h.1, q.1⟩, by rw [show i + (k + 1) = i + 1 + k by omega]; exact q.2⟩
theorem v2 (p q : List Nat) (t u : List PiTuple) (i : Nat) (h : V i p t = true) (g : V (i + p.length) q u = true) : V i (p ++ q) (t ++ u) = true := by
  induction p generalizing t i with
  | nil => cases t with
           | nil => exact g
           | cons a b => cases h
  | cons a r ih => cases t with
    | nil => cases h
    | cons b u' => simp only [V, verifyTuplesAux, Bool.and_eq_true] at h; simp only [V, List.cons_append, verifyTuplesAux, Bool.and_eq_true]
                   exact ⟨h.1, ih u' (i + 1) h.2 (by rw [show i + 1 + r.length = i + (a :: r).length by simp only [List.length_cons]; omega]; exact g)⟩
theorem v3 (p : List Nat) (i a : Nat) : V i p (genTuples i a p) = true ∧ (genTuples i a p).length = p.length := by
  induction p generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons b r ih => simp only [V, genTuples, verifyTuplesAux, List.length_cons, (ih (i + 1)).2]; simp [show verifyTuplesAux _ _ _ = true from (ih (i + 1)).1]
theorem v4 (p : List Nat) (t : List PiTuple) (i : Nat) (h : V i p t = true) : ∀ j, j < p.length → ∃ x y, p[j]? = some x ∧ t[j]? = some y ∧ y.guardTag = guardTagFn x ∧ y.refTag = i + j := by
  induction p generalizing t i with
  | nil => intro j k; cases k
  | cons a r ih => cases t with
    | nil => cases h
    | cons b u =>
      simp only [V, verifyTuplesAux, Bool.and_eq_true, beq_iff_eq] at h; intro j k; cases j with
      | zero => exact ⟨a, b, rfl, rfl, h.1.1, h.1.2⟩
      | succ j => obtain ⟨x, y, a1, a2, a3, a4⟩ := ih u (i + 1) h.2 j (Nat.lt_of_succ_lt_succ k); exact ⟨x, y, by simpa using a1, by simpa using a2, a3, by omega⟩
theorem v5 (p : List Nat) (t : List PiTuple) (i j d : Nat) (h : V i p t = true) (g : j < t.length) (e : d > 0) : verifyTuplesAux i p (corruptTupleGuard j d t) = false ∧ verifyTuplesAux i p (corruptTupleRef j d t) = false := by
  induction p generalizing t i j with
  | nil => cases t with
           | nil => cases g
           | cons a b => cases h
  | cons a r ih => cases t with
    | nil => cases h
    | cons b u =>
      simp only [V, verifyTuplesAux, Bool.and_eq_true, beq_iff_eq] at h; cases j with
      | zero =>
        have x : (b.guardTag + d == guardTagFn a) = false := by simp only [beq_eq_false_iff_ne]; omega
        have y : (b.refTag + d == i) = false := by simp only [beq_eq_false_iff_ne]; omega
        simp only [corruptTupleGuard, corruptTupleRef, verifyTuplesAux, x, y, Bool.false_and, Bool.and_false, and_self]
      | succ j => have q := ih u (i + 1) j h.2 (Nat.lt_of_succ_lt_succ g); simp only [corruptTupleGuard, corruptTupleRef, verifyTuplesAux, q.1, q.2, Bool.and_false, and_self]
theorem mk (b : PiBio) (h1 : b.sectorCount ≥ 1) (h2 : b.payloads.length = b.sectorCount) (h3 : b.tuples.length = b.sectorCount) (h4 : V b.startSector b.payloads b.tuples = true) : ValidPiBio b :=
  ⟨h1, h2, h3, by simp only [verifyPiBio, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun i k => v4 _ _ _ h4 i (by rw [h2]; exact k)⟩
theorem vv (b : PiBio) (h : ValidPiBio b) : V b.startSector b.payloads b.tuples = true := by
  have := h.2.2.2.1; simp only [verifyPiBio, Bool.and_eq_true] at this; exact this.2
theorem spl (b : PiBio) (h : ValidPiBio b) (l r k : Nat) (g : k ≠ 0) (f : k < b.sectorCount) : ValidPiBio ⟨l, b.startSector, k, b.payloads.take k, b.tuples.take k, false⟩ ∧ ValidPiBio ⟨r, b.startSector + k, b.sectorCount - k, b.payloads.drop k, b.tuples.drop k, false⟩ := by
  have q := v1 _ _ _ k (vv b h); have a := h.2.1; have c := h.2.2.1
  exact ⟨mk _ (Nat.pos_of_ne_zero g) (by simp only [List.length_take]; omega) (by simp only [List.length_take]; omega) q.1, mk _ (by (try dsimp only); omega) (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega) q.2⟩
theorem step_ok (s : PiState) (o : PiOp) (h : ValidPi s) : ValidPi (stepPi s o) := by
  have ⟨h1, h2, h3⟩ := h
  have M : ∀ a m, getBio a s.bios = some m → m ∈ s.bios := fun a m e => (ku a id _ m e h1 rfl).1.1
  have N : ∀ i l, NoDupNat (l.map (·.bioId)) → NoDupNat ((removeBio i l).map (·.bioId)) := fun i l n => ns _ _ n ((rs i l).map _)
  cases o with
  | prepBio i a t p =>
    simp only [stepPi]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, List.isEmpty_iff] at z
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z.2))), by (try dsimp only); rw [s1, ca, ← s1, h2], fun x m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact h3 x m
      · rw [List.mem_singleton.1 m]; exact mk _ (List.length_pos_iff.2 z.1) rfl (v3 _ _ _).2 (v3 _ _ _).1
  | splitBio i l r k =>
    simp only [stepPi]; split
    · exact h
    · rename_i b e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, beq_iff_eq, decide_eq_true_eq] at z; obtain ⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩ := z
        have q := spl b (h3 b (M _ _ e)) l r k z1 (by omega); have R := rc _ _ _ e
        have g1 := gk _ _ (oi _ (Bool.eq_false_iff.2 z4)); have g2 := gk _ _ (oi _ (Bool.eq_false_iff.2 z5))
        have J : ∀ x y : PiBio, removeBio i s.bios ++ [x, y] = (removeBio i s.bios ++ [x]) ++ [y] := fun x y => by simp
        refine ⟨?_, ?_, fun x m => ?_⟩
        · (try dsimp only); rw [J, List.map_append]; refine na _ _ (by rw [List.map_append]; exact na _ _ (N _ _ h1) g1) ?_
          rw [List.map_append, List.mem_append]; exact fun m => m.elim g2 fun m => z3 (List.mem_singleton.1 m).symm
        · (try dsimp only); rw [J, s1, ca, ca, ← s1]; (try dsimp only); omega
        · rcases List.mem_append.1 m with m | m
          · exact h3 x ((rs _ _).subset m)
          · rcases List.mem_cons.1 m with m | m
            · rw [m]; exact q.1
            · rw [List.mem_singleton.1 m]; exact q.2
  | mergeBio l r j =>
    simp only [stepPi]; split
    · exact h
    · rename_i n; split
      · rename_i a b e1 e2; split
        · exact h
        · rename_i z; simp only [Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at z
          have w := h3 a (M _ _ e1); have u := h3 b (M _ _ e2); have w2 := w.2.1; have w3 := w.2.2.1; have u2 := u.2.1; have u3 := u.2.2.1; have w1 := w.1
          have R := rc _ _ _ e1; have R2 := rc r (removeBio l s.bios) b (by rw [go _ _ _ (by simpa using fun q => n (by simp [q]))]; exact e2)
          refine ⟨?_, ?_, fun x m => ?_⟩
          · (try dsimp only); rw [List.map_append]; exact na _ _ (N _ _ (N _ _ h1)) (gk _ _ (oi _ (Bool.eq_false_iff.2 z.2)))
          · (try dsimp only); rw [s1, ca, ← s1]; (try dsimp only); omega
          · rcases List.mem_append.1 m with m | m
            · exact h3 x ((rs _ _).subset ((rs _ _).subset m))
            · rw [List.mem_singleton.1 m]; exact mk _ (by (try dsimp only); omega) (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) (v2 _ _ _ _ _ (vv _ w) (by rw [w2, z.1]; exact vv _ u))
      · exact h
  | verifyBio i =>
    simp only [stepPi]; split
    · exact h
    · rename_i b e; split
      · obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i (fun x => { x with verified := true }) _ b e h1 rfl
        have c := a4 (fun x => x.sectorCount)
        refine ⟨by (try dsimp only); rw [a2]; exact h1, by rw [s1] at h2 ⊢; (try dsimp only at c ⊢); omega, fun x m => (a3 x m).elim (fun q => by rw [q]; exact h3 b a1) fun q => h3 x q.1⟩
      · exact h
theorem cA (s : PiState) (b : PiBio) (l r k : Nat) (h : ValidPi s) (m : b ∈ s.bios) (a : 0 < k) (c : k < b.sectorCount) (d : l ≠ r) (e : (getBio l (removeBio b.bioId s.bios)).isNone) (f : (getBio r (removeBio b.bioId s.bios)).isNone) : (stepPi s (.splitBio b.bioId l r k)).totalSectors = s.totalSectors ∧ (stepPi s (.splitBio b.bioId l r k)).splitCount = s.splitCount + 1 ∧ ∃ bl ∈ (stepPi s (.splitBio b.bioId l r k)).bios, ∃ br ∈ (stepPi s (.splitBio b.bioId l r k)).bios,
      bl.bioId = l ∧ br.bioId = r ∧ bl.startSector = b.startSector ∧ br.startSector = b.startSector + k ∧ bl.sectorCount + br.sectorCount = b.sectorCount ∧ (∃ t0, br.tuples[0]? = some t0 ∧ t0.refTag = b.startSector + k) := by
  have g := mf _ h.1 b m; rw [Option.isNone_iff_eq_none] at e f; simp only [stepPi, g]; rw [if_neg (by simp only [e, f, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; rintro ((((q | q) | q) | q) | q) <;> first | omega | exact d q | cases q)]
  obtain ⟨x, y, a1, a2, a3, a4⟩ := (h.2.2 b m).2.2.2.2 k c
  exact ⟨rfl, rfl, _, List.mem_append_right _ (List.mem_cons_self), _, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl, rfl, rfl, by (try dsimp only); omega, y, by simp only [List.getElem?_drop, Nat.add_zero]; exact a2, a4⟩
theorem cB (s : PiState) (a b : PiBio) (j : Nat) (h : ValidPi s) (m : a ∈ s.bios) (n : b ∈ s.bios) (d : a.bioId ≠ b.bioId) (e : a.startSector + a.sectorCount ≠ b.startSector) : (stepPi s (.mergeBio a.bioId b.bioId j)).bios = s.bios ∧ (stepPi s (.mergeBio a.bioId b.bioId j)).rejectCount = s.rejectCount + 1 := by
  simp only [stepPi, mf _ h.1 a m, mf _ h.1 b n]; rw [if_neg (by simpa using d), if_pos (by simp [e])]; exact ⟨rfl, rfl⟩
theorem cC (b : PiBio) (i d : Nat) (h : ValidPiBio b) (g : i < b.sectorCount) (e : d > 0) : verifyPiBio { b with tuples := corruptTupleGuard i d b.tuples } = false ∧ verifyPiBio { b with tuples := corruptTupleRef i d b.tuples } = false := by
  have q := v5 _ _ _ i d (vv b h) (by rw [h.2.2.1]; exact g) e; simp only [verifyPiBio, q.1, q.2, Bool.and_false, and_self]
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint gn
--nohint gk
--nohint mf
--nohint rs
--nohint s1
--nohint rc
--nohint go
--nohint v1
--nohint v2
--nohint v3
--nohint v4
--nohint v5
--nohint mk
--nohint vv
--nohint spl
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List PiOp) : ∀ s, ValidPi s → ValidPi (runPi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPi (initPi ) := by
  first | (simp [ValidPi, initPi, NoDupNat, guardTagFn, genTuples, verifyTuplesAux, verifyPiBio, corruptTupleGuard, corruptTupleRef, getBio, removeBio, updateBio, sumSectors, ValidPiBio, getBio_mem, getBio_none, getBio_isNone, updateBio_mem, updateBio_same, updateBio_other, sumSectors_updateBio, sumSectors_getBio_le, sumSectors_removeBio, removeBio_len, updateBio_length, removeBio_mem, sumSectors_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBio_gs, getBio_gn, removeBio_gm, removeBio_gk, removeBio_getBio_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumSectors_app_add, NoDupNat_bioId_ap_id, NoDupNat_bioId_removeBio_id, NoDupNat_bioId_updateBio_id, sumSectors_getBio_fle, sumSectors_removeBio_frm, updateBio_yw, updateBio_getBio_fs, updateBio_getBio_fo, updateBio_NoDupNat_yk, getBio_pk, removeBio_NoDupNat_ri]; done) | grind [ValidPi, initPi, NoDupNat, guardTagFn, genTuples, verifyTuplesAux, verifyPiBio, corruptTupleGuard, corruptTupleRef, getBio, removeBio, updateBio, sumSectors, ValidPiBio, getBio_mem, getBio_none, getBio_isNone, updateBio_mem, updateBio_same, updateBio_other, sumSectors_updateBio, sumSectors_getBio_le, sumSectors_removeBio, removeBio_len, updateBio_length, removeBio_mem, sumSectors_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBio_gs, getBio_gn, removeBio_gm, removeBio_gk, removeBio_getBio_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumSectors_app_add, NoDupNat_bioId_ap_id, NoDupNat_bioId_removeBio_id, NoDupNat_bioId_updateBio_id, sumSectors_getBio_fle, sumSectors_removeBio_frm, updateBio_yw, updateBio_getBio_fs, updateBio_getBio_fo, updateBio_NoDupNat_yk, getBio_pk, removeBio_NoDupNat_ri] | (simp [ValidPi, initPi, NoDupNat, guardTagFn, genTuples, verifyTuplesAux, verifyPiBio, corruptTupleGuard, corruptTupleRef, getBio, removeBio, updateBio, sumSectors, ValidPiBio, getBio_mem, getBio_none, getBio_isNone, updateBio_mem, updateBio_same, updateBio_other, sumSectors_updateBio, sumSectors_getBio_le, sumSectors_removeBio, removeBio_len, updateBio_length, removeBio_mem, sumSectors_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBio_gs, getBio_gn, removeBio_gm, removeBio_gk, removeBio_getBio_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumSectors_app_add, NoDupNat_bioId_ap_id, NoDupNat_bioId_removeBio_id, NoDupNat_bioId_updateBio_id, sumSectors_getBio_fle, sumSectors_removeBio_frm, updateBio_yw, updateBio_getBio_fs, updateBio_getBio_fo, updateBio_NoDupNat_yk, getBio_pk, removeBio_NoDupNat_ri]; omega)
theorem reach_ok  (ops : List PiOp) : ValidPi (runPi (initPi ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPi (initPi ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPi, initPi, NoDupNat, guardTagFn, genTuples, verifyTuplesAux, verifyPiBio, corruptTupleGuard, corruptTupleRef, getBio, removeBio, updateBio, sumSectors, ValidPiBio, getBio_mem, getBio_none, getBio_isNone, updateBio_mem, updateBio_same, updateBio_other, sumSectors_updateBio, sumSectors_getBio_le, sumSectors_removeBio, removeBio_len, updateBio_length, removeBio_mem, sumSectors_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBio_gs, getBio_gn, removeBio_gm, removeBio_gk, removeBio_getBio_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumSectors_app_add, NoDupNat_bioId_ap_id, NoDupNat_bioId_removeBio_id, NoDupNat_bioId_updateBio_id, sumSectors_getBio_fle, sumSectors_removeBio_frm, updateBio_yw, updateBio_getBio_fs, updateBio_getBio_fo, updateBio_NoDupNat_yk, getBio_pk, removeBio_NoDupNat_ri]; done) | grind [ValidPi, initPi, NoDupNat, guardTagFn, genTuples, verifyTuplesAux, verifyPiBio, corruptTupleGuard, corruptTupleRef, getBio, removeBio, updateBio, sumSectors, ValidPiBio, getBio_mem, getBio_none, getBio_isNone, updateBio_mem, updateBio_same, updateBio_other, sumSectors_updateBio, sumSectors_getBio_le, sumSectors_removeBio, removeBio_len, updateBio_length, removeBio_mem, sumSectors_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBio_gs, getBio_gn, removeBio_gm, removeBio_gk, removeBio_getBio_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumSectors_app_add, NoDupNat_bioId_ap_id, NoDupNat_bioId_removeBio_id, NoDupNat_bioId_updateBio_id, sumSectors_getBio_fle, sumSectors_removeBio_frm, updateBio_yw, updateBio_getBio_fs, updateBio_getBio_fo, updateBio_NoDupNat_yk, getBio_pk, removeBio_NoDupNat_ri] | (simp [ValidPi, initPi, NoDupNat, guardTagFn, genTuples, verifyTuplesAux, verifyPiBio, corruptTupleGuard, corruptTupleRef, getBio, removeBio, updateBio, sumSectors, ValidPiBio, getBio_mem, getBio_none, getBio_isNone, updateBio_mem, updateBio_same, updateBio_other, sumSectors_updateBio, sumSectors_getBio_le, sumSectors_removeBio, removeBio_len, updateBio_length, removeBio_mem, sumSectors_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getBio_gs, getBio_gn, removeBio_gm, removeBio_gk, removeBio_getBio_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumSectors_app_add, NoDupNat_bioId_ap_id, NoDupNat_bioId_removeBio_id, NoDupNat_bioId_updateBio_id, sumSectors_getBio_fle, sumSectors_removeBio_frm, updateBio_yw, updateBio_getBio_fs, updateBio_getBio_fo, updateBio_NoDupNat_yk, getBio_pk, removeBio_NoDupNat_ri]; omega))
  · rename_i h m a c d e f; exact (cA _ _ _ _ _ h m a c d e f).1
  · rename_i h m a c d e f; exact (cA _ _ _ _ _ h m a c d e f).2.1
  · rename_i h m a c d e f; exact (cA _ _ _ _ _ h m a c d e f).2.2
  · rename_i h m n d e; exact (cB _ _ _ _ h m n d e).1
  · rename_i h m n d e; exact (cB _ _ _ _ h m n d e).2
  · rename_i h g e; exact (cC _ _ _ h g e).1
  · rename_i h g e; exact (cC _ _ _ h g e).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
