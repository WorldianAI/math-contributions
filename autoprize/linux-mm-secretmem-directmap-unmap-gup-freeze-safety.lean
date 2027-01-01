/-
  AutoPrize (autoprize.org), problem linux-mm-secretmem-directmap-unmap-gup-freeze-safety
  Accepted 2026-12-31, proof id 60101, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSecretFolio_mem (k : Nat) (l : List SecretFolio) (e : SecretFolio) (h : findSecretFolio k l = some e) : e ∈ l ∧ e.folioId = k := by
  induction l <;> first | grind [findSecretFolio] | grind (splits := 20) [findSecretFolio, Option.isSome]
theorem findSecretFolio_none (k : Nat) (l : List SecretFolio) (h : findSecretFolio k l = none) : ∀ e ∈ l, e.folioId ≠ k := by
  induction l <;> first | grind [findSecretFolio] | grind (splits := 20) [findSecretFolio, Option.isSome]
theorem findSecretFolio_isNone (k : Nat) (l : List SecretFolio) (h : (findSecretFolio k l).isSome = false) : findSecretFolio k l = none := by
  induction l <;> first | grind [findSecretFolio, Option.isSome] | grind (splits := 20) [findSecretFolio, Option.isSome, Option.isSome]
theorem findSecretFolio_uniq (l : List SecretFolio) (e : SecretFolio) (hn : NoDupSecretFolios l) (h : e ∈ l) : findSecretFolio e.folioId l = some e := by
  induction l <;> first | grind [findSecretFolio, NoDupSecretFolios] | grind (splits := 20) [findSecretFolio, NoDupSecretFolios, Option.isSome]
theorem updSecretFolio_mem (k : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (x : SecretFolio) (h : x ∈ updSecretFolio k fn l) : x ∈ l ∨ ∃ e, findSecretFolio k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSecretFolio, updSecretFolio] | grind (splits := 20) [findSecretFolio, updSecretFolio, Option.isSome]
theorem updSecretFolio_same (k : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (hf : ∀ e, (fn e).folioId = e.folioId) : findSecretFolio k (updSecretFolio k fn l) = (findSecretFolio k l).map fn := by
  induction l <;> first | grind [findSecretFolio, updSecretFolio] | grind (splits := 20) [findSecretFolio, updSecretFolio, Option.isSome]
theorem updSecretFolio_other (k j : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (hf : ∀ e, (fn e).folioId = e.folioId) (h : j ≠ k) : findSecretFolio j (updSecretFolio k fn l) = findSecretFolio j l := by
  induction l <;> first | grind [findSecretFolio, updSecretFolio] | grind (splits := 20) [findSecretFolio, updSecretFolio, Option.isSome]
theorem updSecretFolio_memk (k : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (x : SecretFolio) (hf : ∀ e, (fn e).folioId = e.folioId) (hn : NoDupSecretFolios l) (h : x ∈ updSecretFolio k fn l) : (x ∈ l ∧ x.folioId ≠ k) ∨ ∃ e, findSecretFolio k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSecretFolio, updSecretFolio, NoDupSecretFolios, updSecretFolio_mem, findSecretFolio_mem] | grind (splits := 20) [findSecretFolio, updSecretFolio, NoDupSecretFolios, updSecretFolio_mem, findSecretFolio_mem, Option.isSome]
theorem sumMapCount_updSecretFolio (k : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (e : SecretFolio) (h : findSecretFolio k l = some e) : sumMapCount (updSecretFolio k fn l) + (e.mapCount) = sumMapCount l + ((fn e).mapCount) := by
  induction l <;> first | grind [findSecretFolio, updSecretFolio, sumMapCount] | grind (splits := 20) [findSecretFolio, updSecretFolio, sumMapCount, Option.isSome]
theorem sumMapCount_findSecretFolio_le (k : Nat) (l : List SecretFolio) (e : SecretFolio) (h : findSecretFolio k l = some e) : (e.mapCount) ≤ sumMapCount l := by
  induction l <;> first | grind [findSecretFolio, sumMapCount] | grind (splits := 20) [findSecretFolio, sumMapCount, Option.isSome]
theorem updSecretFolio_length (k : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) : (updSecretFolio k fn l).length = l.length := by
  induction l <;> first | grind [updSecretFolio] | grind (splits := 20) [updSecretFolio, Option.isSome]
theorem NoDupSecretFolios_updSecretFolio (k : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (hf : ∀ e, (fn e).folioId = e.folioId) (h : NoDupSecretFolios l) : NoDupSecretFolios (updSecretFolio k fn l) := by
  induction l <;> first | grind [updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, updSecretFolio_mem] | grind (splits := 20) [updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, updSecretFolio_mem, Option.isSome]
theorem sumMapCount_append (l m : List SecretFolio) : sumMapCount (l ++ m) = sumMapCount l + sumMapCount m := by
  induction l <;> first | grind [sumMapCount] | grind (splits := 20) [sumMapCount, Option.isSome]
theorem NoDupSecretFolios_append (l : List SecretFolio) (a : SecretFolio) (h : NoDupSecretFolios l) (h2 : ∀ x ∈ l, x.folioId ≠ a.folioId) : NoDupSecretFolios (l ++ [a]) := by
  induction l <;> first | grind [NoDupSecretFolios] | grind (splits := 20) [NoDupSecretFolios, Option.isSome]
theorem NoDupSecretFolios_cat_folioId (l m : List SecretFolio) : NoDupSecretFolios (l ++ m) ↔ NoDupSecretFolios l ∧ NoDupSecretFolios m ∧ ∀ x ∈ l, ∀ y ∈ m, x.folioId ≠ y.folioId := by
  induction l <;> first | grind [NoDupSecretFolios] | grind (splits := 20) [NoDupSecretFolios, Option.isSome]
theorem findSecretFolio_gs (fid : Nat) (l : List SecretFolio) (x : SecretFolio) (h : findSecretFolio fid l = some x) : x ∈ l ∧ (x.folioId == fid) := by
  induction l <;> first | grind [findSecretFolio] | grind (splits := 20) [findSecretFolio, Option.isSome]
theorem findSecretFolio_gn (fid : Nat) (l : List SecretFolio) (h : findSecretFolio fid l = none) : ∀ x ∈ l, ¬(x.folioId == fid) := by
  induction l <;> first | grind [findSecretFolio] | grind (splits := 20) [findSecretFolio, Option.isSome]
theorem countSecret_app_add (pred : SecretFolio → Bool) (l m : List SecretFolio) : countSecret pred (l ++ m) = countSecret pred l + countSecret pred m := by
  induction l <;> first | grind [countSecret] | grind (splits := 20) [countSecret, Option.isSome]
theorem sumMapCount_app_add  (l m : List SecretFolio) : sumMapCount  (l ++ m) = sumMapCount  l + sumMapCount  m := by
  induction l <;> first | grind [sumMapCount] | grind (splits := 20) [sumMapCount, Option.isSome]
theorem NoDupSecretFolios_n_hh (l : List SecretFolio) : (NoDupSecretFolios l) ↔ (l.map (·.folioId)).Nodup := by
  induction l with
  | nil => simp [NoDupSecretFolios]
  | cons a0 t ih => simp only [NoDupSecretFolios, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupSecretFolios_ap_id (a : SecretFolio) (l : List SecretFolio) (h : NoDupSecretFolios l) (h2 : ∀ x ∈ l, x.folioId ≠ a.folioId) : NoDupSecretFolios (l ++ [a]) := by
  rw [NoDupSecretFolios_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updSecretFolio_folioId_s_hh (fid : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (hf_fn : ∀ x, (fn x).folioId = x.folioId) : ((updSecretFolio fid fn l).map (·.folioId)).Sublist (l.map (·.folioId)) := by
  induction l with
  | nil => simp [updSecretFolio]
  | cons a0 t ih =>
    simp only [updSecretFolio, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupSecretFolios_updSecretFolio_id (fid : Nat) (fn : SecretFolio → SecretFolio) (l : List SecretFolio) (hf_fn : ∀ x, (fn x).folioId = x.folioId) (h : NoDupSecretFolios l) : NoDupSecretFolios (updSecretFolio fid fn l) := by
  rw [NoDupSecretFolios_n_hh] at h ⊢; exact h.sublist (updSecretFolio_folioId_s_hh fid fn l hf_fn)
theorem countSecret_findSecretFolio_fle (pred : SecretFolio → Bool) (k0 : Nat) (l0 : List SecretFolio) (e0 : SecretFolio) (h : findSecretFolio k0 l0 = some e0) : (if pred e0 then 1 else 0) ≤ countSecret pred l0 := by
  induction l0 with
  | nil => simp [findSecretFolio] at h
  | cons a0 t0 ih =>
    simp only [findSecretFolio] at h; split at h
    · cases h; simp only [countSecret]; omega
    · have := ih h; simp only [countSecret]; omega
theorem sumMapCount_findSecretFolio_fle  (k0 : Nat) (l0 : List SecretFolio) (e0 : SecretFolio) (h : findSecretFolio k0 l0 = some e0) : e0.mapCount ≤ sumMapCount l0 := by
  induction l0 with
  | nil => simp [findSecretFolio] at h
  | cons a0 t0 ih =>
    simp only [findSecretFolio] at h; split at h
    · cases h; simp only [sumMapCount]; omega
    · have := ih h; simp only [sumMapCount]; omega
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
theorem NoDupSecretFolios_SecretFolio_folioId_uq_hh (l : List SecretFolio) (hn : NoDupSecretFolios l) (x y : SecretFolio) (hx : x ∈ l) (hy : y ∈ l) (e : x.folioId = y.folioId) : x = y := by
  rw [NoDupSecretFolios_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updSecretFolio_yw (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (x : SecretFolio) (h : x ∈ updSecretFolio fid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.folioId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSecretFolio] at h
  | cons a0 t ih => simp only [updSecretFolio] at h; grind
theorem updSecretFolio_yz_hh (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (h : ∀ y ∈ l, y.folioId ≠ fid0) : updSecretFolio fid0 fn0 l = l := by
  induction l with
  | nil => simp [updSecretFolio]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updSecretFolio, *]
theorem updSecretFolio_folioId_yk_hh (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hn : (l.map (·.folioId)).Nodup) (x : SecretFolio) (h : x ∈ updSecretFolio fid0 fn0 l) : (x ∈ l ∧ x.folioId ≠ fid0) ∨ ∃ y ∈ l, y.folioId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updSecretFolio] at h
  | cons a0 t ih => have hz := updSecretFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updSecretFolio] at h; grind
theorem countSecret_updSecretFolio_ym_hh (pred0 : SecretFolio → Bool) (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (e : SecretFolio) (hn : (l.map (·.folioId)).Nodup) (hm : e ∈ l) (hk : e.folioId = fid0) : countSecret pred0 (updSecretFolio fid0 fn0 l) + countSecret pred0 [e] = countSecret pred0 l + countSecret pred0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSecretFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSecretFolio, countSecret, w, hk]; try omega
    · have := i g; have c : ¬ (a0.folioId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSecretFolio, countSecret, c] at *; omega
theorem countSecret_updSecretFolio_NoDupSecretFolios_yp_hh (pred0 : SecretFolio → Bool) (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (e : SecretFolio) (hn : NoDupSecretFolios l) (hm : e ∈ l) (hk : e.folioId = fid0) : countSecret pred0 (updSecretFolio fid0 fn0 l) + countSecret pred0 [e] = countSecret pred0 l + countSecret pred0 [fn0 e] := by
  rw [NoDupSecretFolios_n_hh] at hn; exact countSecret_updSecretFolio_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countSecret_updSecretFolio_NoDupSecretFolios_yp_hh => countSecret pred0 (updSecretFolio fid0 fn0 l), e ∈ l
theorem sumMapCount_updSecretFolio_ym_hh  (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (e : SecretFolio) (hn : (l.map (·.folioId)).Nodup) (hm : e ∈ l) (hk : e.folioId = fid0) : sumMapCount  (updSecretFolio fid0 fn0 l) + sumMapCount  [e] = sumMapCount  l + sumMapCount  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updSecretFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updSecretFolio, sumMapCount, w, hk]; try omega
    · have := i g; have c : ¬ (a0.folioId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updSecretFolio, sumMapCount, c] at *; omega
theorem sumMapCount_updSecretFolio_NoDupSecretFolios_yp_hh  (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (e : SecretFolio) (hn : NoDupSecretFolios l) (hm : e ∈ l) (hk : e.folioId = fid0) : sumMapCount  (updSecretFolio fid0 fn0 l) + sumMapCount  [e] = sumMapCount  l + sumMapCount  [fn0 e] := by
  rw [NoDupSecretFolios_n_hh] at hn; exact sumMapCount_updSecretFolio_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumMapCount_updSecretFolio_NoDupSecretFolios_yp_hh => sumMapCount  (updSecretFolio fid0 fn0 l), e ∈ l
theorem updSecretFolio_findSecretFolio_fs (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) : findSecretFolio fid0 (updSecretFolio fid0 fn0 l) = (findSecretFolio fid0 l).map fn0 := by
  induction l with
  | nil => simp [updSecretFolio, findSecretFolio]
  | cons a0 t ih => by_cases c : a0.folioId = fid0 <;> simp [updSecretFolio, findSecretFolio, c, hf, ih]
theorem updSecretFolio_findSecretFolio_fo (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (j : Nat) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hj : j ≠ fid0) : findSecretFolio j (updSecretFolio fid0 fn0 l) = findSecretFolio j l := by
  induction l with
  | nil => simp [updSecretFolio, findSecretFolio]
  | cons a0 t ih => by_cases c : a0.folioId = fid0 <;> by_cases c2 : a0.folioId = j <;> first | (simp [updSecretFolio, findSecretFolio, c, c2, hf, ih]; done) | (simp [updSecretFolio, findSecretFolio, c, c2, hf, ih] <;> simp_all; done) | grind [updSecretFolio, findSecretFolio]
theorem updSecretFolio_NoDupSecretFolios_yi_hh (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (y : SecretFolio) (hn : NoDupSecretFolios l) (h : y ∈ l) : (y ∈ updSecretFolio fid0 fn0 l ∧ y.folioId ≠ fid0) ∨ (fn0 y ∈ updSecretFolio fid0 fn0 l ∧ y.folioId = fid0) := by
  rw [NoDupSecretFolios_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updSecretFolio_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.folioId = fid0
      · exact Or.inr ⟨by simp [updSecretFolio, c], c⟩
      · exact Or.inl ⟨by simp [updSecretFolio, c], c⟩
    · by_cases c : a0.folioId = fid0
      · have e : y.folioId ≠ fid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updSecretFolio, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updSecretFolio, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updSecretFolio, c, q.1], q.2⟩
grind_pattern updSecretFolio_NoDupSecretFolios_yi_hh => updSecretFolio fid0 fn0 l, y ∈ l
theorem updSecretFolio_NoDupSecretFolios_ye_hh (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (e x : SecretFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hn : NoDupSecretFolios l) (hm : e ∈ l) (hk : e.folioId = fid0) (h : x ∈ updSecretFolio fid0 fn0 l) : (x ∈ l ∧ x.folioId ≠ fid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupSecretFolios_n_hh] at q
  rcases updSecretFolio_folioId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupSecretFolios_SecretFolio_folioId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updSecretFolio_NoDupSecretFolios_ye_hh => x ∈ updSecretFolio fid0 fn0 l, e ∈ l
theorem updSecretFolio_NoDupSecretFolios_yk (fid0 : Nat) (fn0 : SecretFolio → SecretFolio) (l : List SecretFolio) (hf : ∀ y, (fn0 y).folioId = y.folioId) (hn : NoDupSecretFolios l) (x : SecretFolio) (h : x ∈ updSecretFolio fid0 fn0 l) : (x ∈ l ∧ x.folioId ≠ fid0) ∨ ∃ y ∈ l, y.folioId = fid0 ∧ x = fn0 y := by
  rw [NoDupSecretFolios_n_hh] at hn; exact updSecretFolio_folioId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findSecretFolio_pk_hh (fid0 : Nat) (l : List SecretFolio) (e : SecretFolio) (h : findSecretFolio fid0 l = some e) : e ∈ l ∧ (e.folioId == fid0) := by
  induction l generalizing e with
  | nil => simp [findSecretFolio] at h
  | cons a0 t ih => first | grind [findSecretFolio] | (simp only [findSecretFolio] at h; (repeat' split at h) <;> grind)
grind_pattern findSecretFolio_pk_hh => findSecretFolio fid0 l, some e
theorem findSecretFolio_pk (fid0 : Nat) (l : List SecretFolio) (e : SecretFolio) (h : findSecretFolio fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findSecretFolio] at h
  | cons a0 t ih => first | grind [findSecretFolio] | (simp only [findSecretFolio] at h; (repeat' split at h) <;> grind)
theorem countSecret_ml_hh (pred0 : SecretFolio → Bool) (l : List SecretFolio) (e : SecretFolio) (h : e ∈ l) : countSecret pred0 [e] ≤ countSecret pred0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countSecret]; omega
                    · have := ih g; simp only [countSecret] at *; omega
grind_pattern countSecret_ml_hh => countSecret pred0 l, e ∈ l
theorem sumMapCount_ml_hh  (l : List SecretFolio) (e : SecretFolio) (h : e ∈ l) : sumMapCount  [e] ≤ sumMapCount  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumMapCount]; omega
                    · have := ih g; simp only [sumMapCount] at *; omega
grind_pattern sumMapCount_ml_hh => sumMapCount  l, e ∈ l
theorem NoDupSecretFolios_pw_hh (l : List SecretFolio) : NoDupSecretFolios l ↔ l.Pairwise (fun uu vv => uu.folioId ≠ vv.folioId) := by
  induction l with
  | nil => simp [NoDupSecretFolios]
  | cons a t ih => first | (simp only [NoDupSecretFolios, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupSecretFolios]
    | cons c u =>
      simp only [NoDupSecretFolios] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupSecretFolios_sl_hh (l m : List SecretFolio) (h : m.Sublist l) (h2 : NoDupSecretFolios l) : NoDupSecretFolios m := by
  rw [NoDupSecretFolios_pw_hh] at *; exact h2.sublist h
theorem NoDupSecretFolios_tail_sq (l : List SecretFolio) (h : NoDupSecretFolios l) : NoDupSecretFolios l.tail := NoDupSecretFolios_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupSecretFolios_dropLast_sq (l : List SecretFolio) (h : NoDupSecretFolios l) : NoDupSecretFolios l.dropLast := NoDupSecretFolios_sl_hh _ _ (List.dropLast_sublist _) h
set_option maxHeartbeats 0 in
theorem step_ok (s : SecretMemState) (op : SecretMemOp) (h : ValidSecretMem s) : ValidSecretMem (stepSecretMem s op) := by
  simp only [ValidSecretMem] at h
  cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSecretMem]); (repeat' apply And.intro)))
  · grind []
  · grind [NoDupSecretFolios, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, NoDupSecretFolios_ap_id, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]
  · grind []
  · grind [countSecret, countSecret_app_add]
  · grind [countSecret, countSecret_app_add]
  · omega
  · grind [sumMapCount, sumMapCount_append, sumMapCount_app_add]
  · grind [findSecretFolio, updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]
  · grind [findSecretFolio, updSecretFolio, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · omega
  · grind [findSecretFolio, updSecretFolio, sumMapCount, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, sumMapCount_append, findSecretFolio_gs, findSecretFolio_gn, sumMapCount_app_add, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]
  · grind [findSecretFolio, updSecretFolio, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · omega
  · grind [findSecretFolio, updSecretFolio, sumMapCount, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, sumMapCount_append, findSecretFolio_gs, findSecretFolio_gn, sumMapCount_app_add, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]
  · grind [findSecretFolio, updSecretFolio, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · omega
  · grind [findSecretFolio, updSecretFolio, sumMapCount, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, sumMapCount_append, findSecretFolio_gs, findSecretFolio_gn, sumMapCount_app_add, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]
  · grind [findSecretFolio, updSecretFolio, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · omega
  · grind [findSecretFolio, updSecretFolio, sumMapCount, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, sumMapCount_append, findSecretFolio_gs, findSecretFolio_gn, sumMapCount_app_add, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]
  · grind [findSecretFolio, updSecretFolio, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · omega
  · grind [findSecretFolio, updSecretFolio, sumMapCount, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, sumMapCount_append, findSecretFolio_gs, findSecretFolio_gn, sumMapCount_app_add, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]
  · grind [findSecretFolio, updSecretFolio, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · grind [findSecretFolio, updSecretFolio, countSecret, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_length, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, countSecret_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
  · omega
  · grind [findSecretFolio, updSecretFolio, sumMapCount, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, sumMapCount_append, findSecretFolio_gs, findSecretFolio_gn, sumMapCount_app_add, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, findSecretFolio_pk]
theorem run_ok (ops : List SecretMemOp) : ∀ s, ValidSecretMem s → ValidSecretMem (runSecretMem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSecretMem (initSecretMem ) := by
  first | (simp [ValidSecretMem, initSecretMem, findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done) | grind [ValidSecretMem, initSecretMem, findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq] | (simp [ValidSecretMem, initSecretMem, findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; omega)
theorem reach_ok  (ops : List SecretMemOp) : ValidSecretMem (runSecretMem (initSecretMem ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSecretMem (initSecretMem ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSecretMem, initSecretMem, findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done) | grind [ValidSecretMem, initSecretMem, findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq] | (simp [ValidSecretMem, initSecretMem, findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; omega))
  · (simp_all [findSecretFolio, updSecretFolio, countSecret, sumMapCount, initSecretMem, stepSecretMem, runSecretMem, NoDupSecretFolios, ValidSecretMem, secretMemWitnessTrace, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done)
  · (simp_all [findSecretFolio, updSecretFolio, countSecret, sumMapCount, initSecretMem, stepSecretMem, runSecretMem, NoDupSecretFolios, ValidSecretMem, secretMemWitnessTrace, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done)
  · (simp_all [findSecretFolio, updSecretFolio, countSecret, sumMapCount, initSecretMem, stepSecretMem, runSecretMem, NoDupSecretFolios, ValidSecretMem, secretMemWitnessTrace, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done)
  · (simp_all [findSecretFolio, updSecretFolio, countSecret, sumMapCount, initSecretMem, stepSecretMem, runSecretMem, NoDupSecretFolios, ValidSecretMem, secretMemWitnessTrace, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done)
  · (simp_all [findSecretFolio, updSecretFolio, countSecret, sumMapCount, initSecretMem, stepSecretMem, runSecretMem, NoDupSecretFolios, ValidSecretMem, secretMemWitnessTrace, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done)
  · (simp_all [findSecretFolio, updSecretFolio, countSecret, sumMapCount, initSecretMem, stepSecretMem, runSecretMem, NoDupSecretFolios, ValidSecretMem, secretMemWitnessTrace, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | rfl | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | rfl | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | rfl | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | rfl | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | rfl | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSecretMem]) <;> (repeat' split) <;> first | rfl | grind [findSecretFolio, updSecretFolio, countSecret, sumMapCount, NoDupSecretFolios, findSecretFolio_mem, findSecretFolio_none, findSecretFolio_isNone, findSecretFolio_uniq, updSecretFolio_mem, updSecretFolio_same, updSecretFolio_other, updSecretFolio_memk, sumMapCount_updSecretFolio, sumMapCount_findSecretFolio_le, updSecretFolio_length, NoDupSecretFolios_updSecretFolio, sumMapCount_append, NoDupSecretFolios_append, NoDupSecretFolios_cat_folioId, findSecretFolio_gs, findSecretFolio_gn, countSecret_app_add, sumMapCount_app_add, NoDupSecretFolios_ap_id, NoDupSecretFolios_updSecretFolio_id, countSecret_findSecretFolio_fle, sumMapCount_findSecretFolio_fle, updSecretFolio_yw, updSecretFolio_findSecretFolio_fs, updSecretFolio_findSecretFolio_fo, updSecretFolio_NoDupSecretFolios_yk, findSecretFolio_pk, NoDupSecretFolios_tail_sq, NoDupSecretFolios_dropLast_sq]))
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
