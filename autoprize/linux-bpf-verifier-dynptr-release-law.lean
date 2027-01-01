/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-dynptr-release-law
  Accepted 2026-12-31, proof id 60005, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDynptr_mem (k : Nat) (l : List DynptrSlot) (e : DynptrSlot) (h : findDynptr k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findDynptr] | grind (splits := 20) [findDynptr, Option.isSome]
theorem findDynptr_none (k : Nat) (l : List DynptrSlot) (h : findDynptr k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findDynptr] | grind (splits := 20) [findDynptr, Option.isSome]
theorem findDynptr_isNone (k : Nat) (l : List DynptrSlot) (h : (findDynptr k l).isSome = false) : findDynptr k l = none := by
  induction l <;> first | grind [findDynptr, Option.isSome] | grind (splits := 20) [findDynptr, Option.isSome, Option.isSome]
theorem mapSlotById_mem (k : Nat) (fn : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (x : DynptrSlot) (h : x ∈ mapSlotById k fn l) : x ∈ l ∨ ∃ e, findDynptr k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDynptr, mapSlotById] | grind (splits := 20) [findDynptr, mapSlotById, Option.isSome]
theorem mapSlotById_same (k : Nat) (fn : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf : ∀ e, (fn e).id = e.id) : findDynptr k (mapSlotById k fn l) = (findDynptr k l).map fn := by
  induction l <;> first | grind [findDynptr, mapSlotById] | grind (splits := 20) [findDynptr, mapSlotById, Option.isSome]
theorem mapSlotById_other (k j : Nat) (fn : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf : ∀ e, (fn e).id = e.id) (h : j ≠ k) : findDynptr j (mapSlotById k fn l) = findDynptr j l := by
  induction l <;> first | grind [findDynptr, mapSlotById] | grind (splits := 20) [findDynptr, mapSlotById, Option.isSome]
theorem mapSlotById_length (k : Nat) (fn : DynptrSlot → DynptrSlot) (l : List DynptrSlot) : (mapSlotById k fn l).length = l.length := by
  induction l <;> first | grind [mapSlotById] | grind (splits := 20) [mapSlotById, Option.isSome]
theorem noDupIds_append (l : List Nat) (a : Nat) (h : noDupIds l) (h2 : a ∉ l) : noDupIds (l ++ [a]) := by
  induction l <;> first | grind [noDupIds] | grind (splits := 20) [noDupIds, Option.isSome]
theorem noDupIds_app (l : List Nat) (m : List Nat) (h : noDupIds (l ++ m)) : noDupIds l := by
  induction l <;> first | grind [noDupIds] | grind (splits := 20) [noDupIds, Option.isSome]
theorem noDupIds_cat (l m : List Nat) : noDupIds (l ++ m) ↔ noDupIds l ∧ noDupIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupIds] | grind (splits := 20) [noDupIds, Option.isSome]
theorem findDynptr_gs (did : Nat) (l : List DynptrSlot) (x : DynptrSlot) (h : findDynptr did l = some x) : x ∈ l ∧ (x.id == did) := by
  induction l <;> first | grind [findDynptr] | grind (splits := 20) [findDynptr, Option.isSome]
theorem findDynptr_gn (did : Nat) (l : List DynptrSlot) (h : findDynptr did l = none) : ∀ x ∈ l, ¬(x.id == did) := by
  induction l <;> first | grind [findDynptr] | grind (splits := 20) [findDynptr, Option.isSome]
theorem hasUnreleased_gx  (l : List DynptrSlot) : hasUnreleased  l = true ↔ ∃ x ∈ l, (x.needsRelease) := by
  induction l <;> first | grind [hasUnreleased] | grind (splits := 20) [hasUnreleased, Option.isSome]
theorem noDupIds_nap (l m : List Nat) : noDupIds (l ++ m) ↔ noDupIds l ∧ noDupIds m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [noDupIds] | grind (splits := 20) [noDupIds, Option.isSome]
theorem noDupIds_nfi (p : Nat → Bool) (l : List Nat) (h : noDupIds l) : noDupIds (l.filter p) := by
  induction l <;> first | grind [noDupIds, List.mem_filter, List.filter_cons] | grind (splits := 20) [noDupIds, List.mem_filter, List.filter_cons, Option.isSome]
theorem noDupIds_ner (x : Nat) (l : List Nat) (h : noDupIds l) : noDupIds (l.erase x) := by
  induction l <;> first | grind [noDupIds, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [noDupIds, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem noDupIds_nfl (k : Nat) (l : List Nat) (h : noDupIds l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [noDupIds, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [noDupIds, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasUnreleased_app_or  (l m : List DynptrSlot) : hasUnreleased  (l ++ m) = (hasUnreleased  l || hasUnreleased  m) := by
  induction l <;> first | grind [hasUnreleased] | grind (splits := 20) [hasUnreleased, Option.isSome]
theorem noDupIds_n_hh (l : List Nat) : (noDupIds l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupIds]
  | cons a0 t ih => first | (simp only [noDupIds, List.nodup_cons, ih]; done) | grind [noDupIds, List.nodup_cons]
theorem noDupIds_id_ap_id (a : DynptrSlot) (l : List DynptrSlot) (h : noDupIds (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : noDupIds ((l ++ [a]).map (·.id)) := by
  rw [noDupIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapSlotById_id_s_hh (did : Nat) (f : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf_f : ∀ x, (f x).id = x.id) : ((mapSlotById did f l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [mapSlotById]
  | cons a0 t ih =>
    simp only [mapSlotById, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupIds_id_mapSlotById_id (did : Nat) (f : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf_f : ∀ x, (f x).id = x.id) (h : noDupIds (l.map (·.id))) : noDupIds ((mapSlotById did f l).map (·.id)) := by
  rw [noDupIds_n_hh] at h ⊢; exact h.sublist (mapSlotById_id_s_hh did f l hf_f)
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
theorem noDupIds_DynptrSlot_id_uq_hh (l : List DynptrSlot) (hn : noDupIds (l.map (·.id))) (x y : DynptrSlot) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [noDupIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupIds_DynptrSlot_id_ax_hh (l : List DynptrSlot) (a : DynptrSlot) (hn : noDupIds (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : noDupIds ((l ++ [a]).map (·.id)) := by
  rw [noDupIds_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapSlotById_yw (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (x : DynptrSlot) (h : x ∈ mapSlotById did0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.id = did0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapSlotById] at h
  | cons a0 t ih => simp only [mapSlotById] at h; grind
theorem mapSlotById_yz_hh (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (h : ∀ y ∈ l, y.id ≠ did0) : mapSlotById did0 f0 l = l := by
  induction l with
  | nil => simp [mapSlotById]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapSlotById, *]
theorem mapSlotById_id_yk_hh (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf : ∀ y, (f0 y).id = y.id) (hn : (l.map (·.id)).Nodup) (x : DynptrSlot) (h : x ∈ mapSlotById did0 f0 l) : (x ∈ l ∧ x.id ≠ did0) ∨ ∃ y ∈ l, y.id = did0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapSlotById] at h
  | cons a0 t ih => have hz := mapSlotById_yz_hh did0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapSlotById] at h; grind
theorem mapSlotById_findDynptr_fs (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf : ∀ y, (f0 y).id = y.id) : findDynptr did0 (mapSlotById did0 f0 l) = (findDynptr did0 l).map f0 := by
  induction l with
  | nil => simp [mapSlotById, findDynptr]
  | cons a0 t ih => by_cases c : a0.id = did0 <;> simp [mapSlotById, findDynptr, c, hf, ih]
theorem mapSlotById_findDynptr_fo (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (j : Nat) (hf : ∀ y, (f0 y).id = y.id) (hj : j ≠ did0) : findDynptr j (mapSlotById did0 f0 l) = findDynptr j l := by
  induction l with
  | nil => simp [mapSlotById, findDynptr]
  | cons a0 t ih => by_cases c : a0.id = did0 <;> by_cases c2 : a0.id = j <;> first | (simp [mapSlotById, findDynptr, c, c2, hf, ih]; done) | (simp [mapSlotById, findDynptr, c, c2, hf, ih] <;> simp_all; done) | grind [mapSlotById, findDynptr]
theorem mapSlotById_noDupIds_yi_hh (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (y : DynptrSlot) (hn : noDupIds (l.map (·.id))) (h : y ∈ l) : (y ∈ mapSlotById did0 f0 l ∧ y.id ≠ did0) ∨ (f0 y ∈ mapSlotById did0 f0 l ∧ y.id = did0) := by
  rw [noDupIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapSlotById_yz_hh did0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.id = did0
      · exact Or.inr ⟨by simp [mapSlotById, c], c⟩
      · exact Or.inl ⟨by simp [mapSlotById, c], c⟩
    · by_cases c : a0.id = did0
      · have e : y.id ≠ did0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapSlotById, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapSlotById, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapSlotById, c, q.1], q.2⟩
grind_pattern mapSlotById_noDupIds_yi_hh => mapSlotById did0 f0 l, y ∈ l
theorem mapSlotById_noDupIds_ye_hh (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (e x : DynptrSlot) (hf : ∀ y, (f0 y).id = y.id) (hn : noDupIds (l.map (·.id))) (hm : e ∈ l) (hk : e.id = did0) (h : x ∈ mapSlotById did0 f0 l) : (x ∈ l ∧ x.id ≠ did0) ∨ x = f0 e := by
  have q := hn; rw [noDupIds_n_hh] at q
  rcases mapSlotById_id_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupIds_DynptrSlot_id_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapSlotById_noDupIds_ye_hh => x ∈ mapSlotById did0 f0 l, e ∈ l
theorem mapSlotById_noDupIds_yk (did0 : Nat) (f0 : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf : ∀ y, (f0 y).id = y.id) (hn : noDupIds (l.map (·.id))) (x : DynptrSlot) (h : x ∈ mapSlotById did0 f0 l) : (x ∈ l ∧ x.id ≠ did0) ∨ ∃ y ∈ l, y.id = did0 ∧ x = f0 y := by
  rw [noDupIds_n_hh] at hn; exact mapSlotById_id_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findDynptr_pk_hh (did0 : Nat) (l : List DynptrSlot) (e : DynptrSlot) (h : findDynptr did0 l = some e) : e ∈ l ∧ (e.id == did0) := by
  induction l generalizing e with
  | nil => simp [findDynptr] at h
  | cons a0 t ih => first | grind [findDynptr] | (simp only [findDynptr] at h; (repeat' split at h) <;> grind)
grind_pattern findDynptr_pk_hh => findDynptr did0 l, some e
theorem findDynptr_pk (did0 : Nat) (l : List DynptrSlot) (e : DynptrSlot) (h : findDynptr did0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findDynptr] at h
  | cons a0 t ih => first | grind [findDynptr] | (simp only [findDynptr] at h; (repeat' split at h) <;> grind)
--w104
theorem mi (k : Nat) (f : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (hf : ∀ x, (f x).id = x.id) (h : noDupIds (l.map (·.id))) : noDupIds ((mapSlotById k f l).map (·.id)) := by
  have e : (mapSlotById k f l).map (·.id) = l.map (·.id) := by
    clear h; induction l with
    | nil => rfl
    | cons a t ih => simp only [mapSlotById]; split <;> simp [hf, ih]
  rw [e]; exact h
theorem me (k : Nat) (f : DynptrSlot → DynptrSlot) (l : List DynptrSlot) (g : SliceGrant) (hf : ∀ x, (f x).id = x.id ∧ (f x).size = x.size ∧ (f x).rdonly = x.rdonly) (h : ∃ d, d ∈ l ∧ d.id = g.dynptrId ∧ g.sliceOff + g.sliceLen ≤ d.size ∧ (g.writable = true → d.rdonly = false)) : ∃ d, d ∈ mapSlotById k f l ∧ d.id = g.dynptrId ∧ g.sliceOff + g.sliceLen ≤ d.size ∧ (g.writable = true → d.rdonly = false) := by
  obtain ⟨d, h1, h2⟩ := h
  induction l with
  | nil => simp at h1
  | cons a t ih => simp only [mapSlotById]; split <;> rcases List.mem_cons.1 h1 with q | q
                   · refine ⟨f a, by simp, ?_⟩; rw [(hf a).1, (hf a).2.1, (hf a).2.2, ← q]; exact h2
                   · exact ⟨d, by simp [q], h2⟩
                   · exact ⟨d, by simp [q], h2⟩
                   · obtain ⟨e, p, r⟩ := ih q; exact ⟨e, by simp [p], r⟩
--nohint mi
--nohint me
--stepalt refine mi _ _ _ ?_ h.1; intro x; rfl
--stepalt refine me _ _ _ _ ?_ (h.2.2.1 _ (by assumption)); intro x; exact ⟨rfl, rfl, rfl⟩
--stepalt (intro g hg; refine me _ _ _ g ?_ (hv0.2.2.1 g hg); intro x; exact ⟨rfl, rfl, rfl⟩)


set_option maxHeartbeats 0 in
theorem step_ok (s : DynptrState) (op : DynptrOp) (h : ValidDynptr s) : ValidDynptr (stepDynptr s op) := by
  simp only [ValidDynptr] at h
  cases op <;> (try simp only [stepDynptr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDynptr]); (repeat' apply And.intro)))
  · grind []
  · grind [noDupIds, noDupIds_append, noDupIds_app, noDupIds_cat, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, noDupIds_id_ap_id]
  · grind []
  · grind []
  · grind []
  · (refine mi _ _ _ ?_ h.1; intro x; rfl)
  · grind [findDynptr, mapSlotById, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, findDynptr_gs, findDynptr_gn, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, findDynptr_pk]
  · grind [findDynptr, mapSlotById, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, findDynptr_gs, findDynptr_gn, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, findDynptr_pk]
  · grind [findDynptr, mapSlotById, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, findDynptr_gs, findDynptr_gn, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, findDynptr_pk]
  · grind [findDynptr, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, noDupIds_id_ap_id, findDynptr_pk]
  · grind [findDynptr, findDynptr_mem, findDynptr_none, findDynptr_isNone, findDynptr_gs, findDynptr_gn, findDynptr_pk]
  · grind [findDynptr, findDynptr_mem, findDynptr_none, findDynptr_isNone, findDynptr_gs, findDynptr_gn, findDynptr_pk]
  · grind [findDynptr, findDynptr_mem, findDynptr_none, findDynptr_isNone, findDynptr_gs, findDynptr_gn, findDynptr_pk]
  · grind [findDynptr, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, noDupIds_id_ap_id, findDynptr_pk]
  · grind [findDynptr, findDynptr_mem, findDynptr_none, findDynptr_isNone, findDynptr_gs, findDynptr_gn, findDynptr_pk]
  · grind [findDynptr, findDynptr_mem, findDynptr_none, findDynptr_isNone, findDynptr_gs, findDynptr_gn, findDynptr_pk]
  · grind [findDynptr, findDynptr_mem, findDynptr_none, findDynptr_isNone, findDynptr_gs, findDynptr_gn, findDynptr_pk]
  · (refine mi _ _ _ ?_ h.1; intro x; rfl)
  · grind [findDynptr, mapSlotById, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, findDynptr_gs, findDynptr_gn, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, findDynptr_pk]
  · grind [findDynptr, mapSlotById, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, findDynptr_gs, findDynptr_gn, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, findDynptr_pk]
  · grind [findDynptr, mapSlotById, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, findDynptr_gs, findDynptr_gn, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, findDynptr_pk]
  · grind [noDupIds, noDupIds_append, noDupIds_app, noDupIds_cat, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, noDupIds_id_ap_id]
  · grind []
  · grind []
  · grind [hasUnreleased, hasUnreleased_gx, hasUnreleased_app_or]
theorem run_ok (ops : List DynptrOp) : ∀ s, ValidDynptr s → ValidDynptr (runDynptr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDynptr (initDynptr ) := by
  first | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done) | grind [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk] | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; omega)
theorem reach_ok  (ops : List DynptrOp) : ValidDynptr (runDynptr (initDynptr ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDynptr (initDynptr ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done) | grind [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk] | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; omega))
  · (simp_all [initDynptr, findDynptr, mapSlotById, hasUnreleased, stepDynptr, runDynptr, noDupIds, ValidDynptr, wDynptrSetup, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done)
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · (with_reducible apply run_ok; first | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done) | grind [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk] | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; omega))
  · decide +kernel
  · (simp_all [initDynptr, findDynptr, mapSlotById, hasUnreleased, stepDynptr, runDynptr, noDupIds, ValidDynptr, wDynptrSetup, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done)
  · (simp_all [initDynptr, findDynptr, mapSlotById, hasUnreleased, stepDynptr, runDynptr, noDupIds, ValidDynptr, wDynptrSetup, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done)
  · (simp_all [initDynptr, findDynptr, mapSlotById, hasUnreleased, stepDynptr, runDynptr, noDupIds, ValidDynptr, wDynptrSetup, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done)
  · (simp_all [initDynptr, findDynptr, mapSlotById, hasUnreleased, stepDynptr, runDynptr, noDupIds, ValidDynptr, wDynptrSetup, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done)
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · grind [ValidDynptr, stepDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]
  · decide +kernel
  · (simp_all [initDynptr, findDynptr, mapSlotById, hasUnreleased, stepDynptr, runDynptr, noDupIds, ValidDynptr, wDynptrSetup, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done)
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; done) | grind [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk] | (simp [ValidDynptr, initDynptr, findDynptr, mapSlotById, hasUnreleased, noDupIds, findDynptr_mem, findDynptr_none, findDynptr_isNone, mapSlotById_mem, mapSlotById_same, mapSlotById_other, mapSlotById_length, noDupIds_append, noDupIds_app, noDupIds_cat, findDynptr_gs, findDynptr_gn, hasUnreleased_gx, noDupIds_nap, noDupIds_nfi, noDupIds_ner, noDupIds_nfl, hasUnreleased_app_or, noDupIds_id_ap_id, noDupIds_id_mapSlotById_id, mapSlotById_yw, mapSlotById_findDynptr_fs, mapSlotById_findDynptr_fo, mapSlotById_noDupIds_yk, findDynptr_pk]; omega))
  · decide +kernel
  · decide +kernel
