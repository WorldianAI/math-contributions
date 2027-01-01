/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-asid-generation-fsm
  Accepted 2026-12-31, proof id 60137, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMm_mem (k : Nat) (l : List AsidEntry) (e : AsidEntry) (h : findMm k l = some e) : e ∈ l ∧ e.mmId = k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_none (k : Nat) (l : List AsidEntry) (h : findMm k l = none) : ∀ e ∈ l, e.mmId ≠ k := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_isNone (k : Nat) (l : List AsidEntry) (h : (findMm k l).isSome = false) : findMm k l = none := by
  induction l <;> first | grind [findMm, Option.isSome] | grind (splits := 20) [findMm, Option.isSome, Option.isSome]
theorem findMm_uniq (l : List AsidEntry) (e : AsidEntry) (hn : NoDupMm l) (h : e ∈ l) : findMm e.mmId l = some e := by
  induction l <;> first | grind [findMm, NoDupMm] | grind (splits := 20) [findMm, NoDupMm, Option.isSome]
theorem removeMm_len (k : Nat) (l : List AsidEntry) (e : AsidEntry) (h : findMm k l = some e) : (removeMm k l).length + 1 = l.length := by
  induction l <;> first | grind [findMm, removeMm] | grind (splits := 20) [findMm, removeMm, Option.isSome]
theorem removeMm_mem (k : Nat) (l : List AsidEntry) (x : AsidEntry) (h : x ∈ removeMm k l) : x ∈ l := by
  induction l <;> first | grind [removeMm] | grind (splits := 20) [removeMm, Option.isSome]
theorem NoDupMm_removeMm (k : Nat) (l : List AsidEntry) (h : NoDupMm l) : NoDupMm (removeMm k l) := by
  induction l <;> first | grind [removeMm, NoDupMm, removeMm_mem] | grind (splits := 20) [removeMm, NoDupMm, removeMm_mem, Option.isSome]
theorem removeMm_ne (k : Nat) (l : List AsidEntry) (x : AsidEntry) (hn : NoDupMm l) (h : x ∈ removeMm k l) : x.mmId ≠ k := by
  induction l <;> first | grind [removeMm, NoDupMm, removeMm_mem] | grind (splits := 20) [removeMm, NoDupMm, removeMm_mem, Option.isSome]
theorem NoDupMm_append (l : List AsidEntry) (a : AsidEntry) (h : NoDupMm l) (h2 : ∀ x ∈ l, x.mmId ≠ a.mmId) : NoDupMm (l ++ [a]) := by
  induction l <;> first | grind [NoDupMm] | grind (splits := 20) [NoDupMm, Option.isSome]
theorem replaceMm_len_le (id newAsid newGen : Nat) (l : List AsidEntry) : (replaceMm id newAsid newGen l).length ≤ l.length := by
  induction l <;> first | grind [replaceMm] | grind (splits := 20) [replaceMm, Option.isSome]
theorem replaceMm_len_eq (id newAsid newGen : Nat) (l : List AsidEntry) : (replaceMm id newAsid newGen l).length = l.length := by
  induction l <;> first | grind [replaceMm] | grind (splits := 20) [replaceMm, Option.isSome]
theorem replaceMm_key (id newAsid newGen : Nat) (l : List AsidEntry) (x : AsidEntry) (h : x ∈ replaceMm id newAsid newGen l) : ∃ y ∈ l, y.mmId = x.mmId := by
  induction l <;> first | grind [replaceMm] | grind (splits := 20) [replaceMm, Option.isSome]
theorem NoDupMm_replaceMm_p (id newAsid newGen : Nat) (l : List AsidEntry) (h : NoDupMm l) : NoDupMm (replaceMm id newAsid newGen l) := by
  induction l <;> first | grind [replaceMm, NoDupMm, replaceMm_key] | grind (splits := 20) [replaceMm, NoDupMm, replaceMm_key, Option.isSome]
theorem NoDupMm_cat_mmId (l m : List AsidEntry) : NoDupMm (l ++ m) ↔ NoDupMm l ∧ NoDupMm m ∧ ∀ x ∈ l, ∀ y ∈ m, x.mmId ≠ y.mmId := by
  induction l <;> first | grind [NoDupMm] | grind (splits := 20) [NoDupMm, Option.isSome]
theorem findMm_gs (id : Nat) (l : List AsidEntry) (x : AsidEntry) (h : findMm id l = some x) : x ∈ l ∧ (x.mmId == id) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem findMm_gn (id : Nat) (l : List AsidEntry) (h : findMm id l = none) : ∀ x ∈ l, ¬(x.mmId == id) := by
  induction l <;> first | grind [findMm] | grind (splits := 20) [findMm, Option.isSome]
theorem removeMm_gm (id : Nat) (l : List AsidEntry) (x : AsidEntry) (h : x ∈ removeMm id l) : x ∈ l := by
  induction l <;> first | grind [removeMm] | grind (splits := 20) [removeMm, Option.isSome]
theorem removeMm_gk (id : Nat) (l : List AsidEntry) (x : AsidEntry) (h : x ∈ l) (hc : ¬(x.mmId == id)) : x ∈ removeMm id l := by
  induction l <;> first | grind [removeMm] | grind (splits := 20) [removeMm, Option.isSome]
theorem removeMm_findMm_gl (id : Nat) (l : List AsidEntry) (h : (findMm id l).isSome = true) : (removeMm id l).length + 1 = l.length := by
  induction l <;> first | grind [removeMm, findMm, Option.isSome] | grind (splits := 20) [removeMm, findMm, Option.isSome, Option.isSome]
theorem AllValidEntry_gp (cap gen : Nat) (l : List AsidEntry) : AllValidEntry cap gen l ↔ ∀ x ∈ l, ((0 < x.mmId ∧ 0 < x.asid ∧ x.asid ≤ cap ∧ 0 < x.gen ∧ x.gen ≤ gen)) := by
  induction l <;> first | grind [AllValidEntry] | grind (splits := 20) [AllValidEntry, Option.isSome]
theorem CurrentGenFresh_gp (gen nextA : Nat) (l : List AsidEntry) : CurrentGenFresh gen nextA l ↔ ∀ x ∈ l, ((x.gen = gen → x.asid < nextA)) := by
  induction l <;> first | grind [CurrentGenFresh] | grind (splits := 20) [CurrentGenFresh, Option.isSome]
theorem removeMm_idn (k : Nat) (l : List AsidEntry) (h : ∀ e ∈ l, e.mmId ≠ k) : removeMm k l = l := by
  induction l <;> first | grind [removeMm] | grind (splits := 20) [removeMm, Option.isSome]
theorem removeMm_findMm_l (k : Nat) (l : List AsidEntry) (e : AsidEntry) (h : NoDupMm l) (h2 : findMm k l = some e) : (removeMm k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupMm, removeMm, findMm, removeMm_idn] | grind (splits := 20) [NoDupMm, removeMm, findMm, removeMm_idn, Option.isSome]
theorem NoDupMm_n_hh (l : List AsidEntry) : (NoDupMm l) ↔ (l.map (·.mmId)).Nodup := by
  induction l with
  | nil => simp [NoDupMm]
  | cons a0 t ih => simp only [NoDupMm, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupMm_ap_id (a : AsidEntry) (l : List AsidEntry) (h : NoDupMm l) (h2 : ∀ x ∈ l, x.mmId ≠ a.mmId) : NoDupMm (l ++ [a]) := by
  rw [NoDupMm_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem replaceMm_mmId_s_hh (id newAsid newGen : Nat) (l : List AsidEntry) : ((replaceMm id newAsid newGen l).map (·.mmId)).Sublist (l.map (·.mmId)) := by
  induction l with
  | nil => simp [replaceMm]
  | cons a0 t ih =>
    simp only [replaceMm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupMm_replaceMm_id (id newAsid newGen : Nat) (l : List AsidEntry) (h : NoDupMm l) : NoDupMm (replaceMm id newAsid newGen l) := by
  rw [NoDupMm_n_hh] at h ⊢; exact h.sublist (replaceMm_mmId_s_hh id newAsid newGen l)
theorem removeMm_mmId_s_hh (id : Nat) (l : List AsidEntry) : ((removeMm id l).map (·.mmId)).Sublist (l.map (·.mmId)) := by
  induction l with
  | nil => simp [removeMm]
  | cons a0 t ih =>
    simp only [removeMm, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupMm_removeMm_id (id : Nat) (l : List AsidEntry) (h : NoDupMm l) : NoDupMm (removeMm id l) := by
  rw [NoDupMm_n_hh] at h ⊢; exact h.sublist (removeMm_mmId_s_hh id l)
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
theorem NoDupMm_AsidEntry_mmId_uq_hh (l : List AsidEntry) (hn : NoDupMm l) (x y : AsidEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.mmId = y.mmId) : x = y := by
  rw [NoDupMm_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem replaceMm_yw (id0 newAsid0 newGen0 : Nat) (l : List AsidEntry) (x : AsidEntry) (h : x ∈ replaceMm id0 newAsid0 newGen0 l) : x ∈ l ∨ ∃ y ∈ l, y.mmId = id0 ∧ x = (fun w1 : AsidEntry => { mmId := id0, asid := newAsid0, gen := newGen0 }) y := by
  induction l with
  | nil => simp [replaceMm] at h
  | cons a0 t ih => simp only [replaceMm] at h; grind
theorem replaceMm_yz_hh (id0 newAsid0 newGen0 : Nat) (l : List AsidEntry) (h : ∀ y ∈ l, y.mmId ≠ id0) : replaceMm id0 newAsid0 newGen0 l = l := by
  induction l with
  | nil => simp [replaceMm]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [replaceMm, *]
theorem replaceMm_NoDupMm_yi_hh (id0 newAsid0 newGen0 : Nat) (l : List AsidEntry) (y : AsidEntry) (hn : NoDupMm l) (h : y ∈ l) : (y ∈ replaceMm id0 newAsid0 newGen0 l ∧ y.mmId ≠ id0) ∨ ((fun w1 : AsidEntry => { mmId := id0, asid := newAsid0, gen := newGen0 }) y ∈ replaceMm id0 newAsid0 newGen0 l ∧ y.mmId = id0) := by
  rw [NoDupMm_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := replaceMm_yz_hh id0 newAsid0 newGen0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mmId = id0
      · exact Or.inr ⟨by simp [replaceMm, c], c⟩
      · exact Or.inl ⟨by simp [replaceMm, c], c⟩
    · by_cases c : a0.mmId = id0
      · have e : y.mmId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [replaceMm, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [replaceMm, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [replaceMm, c, q.1], q.2⟩
grind_pattern replaceMm_NoDupMm_yi_hh => replaceMm id0 newAsid0 newGen0 l, y ∈ l
theorem findMm_pk_hh (id0 : Nat) (l : List AsidEntry) (e : AsidEntry) (h : findMm id0 l = some e) : e ∈ l ∧ (e.mmId == id0) := by
  induction l generalizing e with
  | nil => simp [findMm] at h
  | cons a0 t ih => first | grind [findMm] | (simp only [findMm] at h; (repeat' split at h) <;> grind)
grind_pattern findMm_pk_hh => findMm id0 l, some e
theorem findMm_pk (id0 : Nat) (l : List AsidEntry) (e : AsidEntry) (h : findMm id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMm] at h
  | cons a0 t ih => first | grind [findMm] | (simp only [findMm] at h; (repeat' split at h) <;> grind)
theorem removeMm_rz_hh (id0 : Nat) (l : List AsidEntry) (h : ∀ y ∈ l, y.mmId ≠ id0) : removeMm id0 l = l := by
  induction l with
  | nil => simp [removeMm]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeMm, *]
theorem removeMm_rk_hh (id0 : Nat) (l : List AsidEntry) (hn : (l.map (·.mmId)).Nodup) (x : AsidEntry) : x ∈ removeMm id0 l ↔ x ∈ l ∧ x.mmId ≠ id0 := by
  induction l with
  | nil => simp [removeMm]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeMm_rz_hh id0 t; have hm : ∀ y ∈ t, y.mmId ≠ a0.mmId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.mmId = id0
    · have w := hz (by rw [← c]; exact hm); simp [removeMm, c, w]; grind
    · simp [removeMm, c, i]; grind
theorem List_length_removeMm_rm_hh  (id0 : Nat) (l : List AsidEntry) (e : AsidEntry) (hn : (l.map (·.mmId)).Nodup) (hm : e ∈ l) (hk : e.mmId = id0) : List.length  (removeMm id0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeMm_rz_hh id0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeMm, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.mmId = id0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeMm, List.length_cons, c] at *; omega
theorem removeMm_NoDupMm_ri (id0 : Nat) (l : List AsidEntry) (hn : NoDupMm l) (x : AsidEntry) (h : x ∈ removeMm id0 l) : x ∈ l ∧ x.mmId ≠ id0 := by
  rw [NoDupMm_n_hh] at hn; exact (removeMm_rk_hh _ l hn x).1 h
theorem List_length_removeMm_NoDupMm_rp_hh  (id0 : Nat) (l : List AsidEntry) (e : AsidEntry) (hn : NoDupMm l) (hm : e ∈ l) (hk : e.mmId = id0) : List.length  (removeMm id0 l) + List.length  [e] = List.length  l := by
  rw [NoDupMm_n_hh] at hn; exact List_length_removeMm_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeMm_NoDupMm_rp_hh => List.length  (removeMm id0 l), e ∈ l
theorem NoDupMm_pw_hh (l : List AsidEntry) : NoDupMm l ↔ l.Pairwise (fun uu vv => uu.mmId ≠ vv.mmId) := by
  induction l with
  | nil => simp [NoDupMm]
  | cons a t ih => first | (simp only [NoDupMm, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupMm]
    | cons c u =>
      simp only [NoDupMm] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupMm_sl_hh (l m : List AsidEntry) (h : m.Sublist l) (h2 : NoDupMm l) : NoDupMm m := by
  rw [NoDupMm_pw_hh] at *; exact h2.sublist h
theorem NoDupMm_tail_sq (l : List AsidEntry) (h : NoDupMm l) : NoDupMm l.tail := NoDupMm_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupMm_dropLast_sq (l : List AsidEntry) (h : NoDupMm l) : NoDupMm l.dropLast := NoDupMm_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeMm_sb_hh (id0 : Nat) (l : List AsidEntry) : (removeMm id0 l).Sublist l := by
  induction l with
  | nil => simp [removeMm]
  | cons a0 t ih => simp only [removeMm]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupMm_removeMm_sq (id0 : Nat) (l : List AsidEntry) (h : NoDupMm l) : NoDupMm (removeMm id0 l) := NoDupMm_sl_hh _ _ (removeMm_sb_hh id0 l) h
--auto
theorem fs (k : Nat) (l : List AsidEntry) (c : AsidEntry) (h : findMm k l = some c) : c ∈ l ∧ c.mmId = k := by
  induction l with
  | nil => simp [findMm] at h
  | cons a t ih => simp only [findMm] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem av (c g : Nat) (l : List AsidEntry) : AllValidEntry c g l ↔ ∀ e ∈ l, 0 < e.mmId ∧ 0 < e.asid ∧ e.asid ≤ c ∧ 0 < e.gen ∧ e.gen ≤ g := by
  induction l with
  | nil => simp [AllValidEntry]
  | cons a t ih => simp only [AllValidEntry, ih, List.forall_mem_cons]
theorem cf (g n : Nat) (l : List AsidEntry) : CurrentGenFresh g n l ↔ ∀ e ∈ l, e.gen = g → e.asid < n := by
  induction l with
  | nil => simp [CurrentGenFresh]
  | cons a t ih => simp only [CurrentGenFresh, ih, List.forall_mem_cons]
theorem um (k n g : Nat) (l : List AsidEntry) (x : AsidEntry) (h : x ∈ replaceMm k n g l) : x = { mmId := k, asid := n, gen := g } ∨ x ∈ l := by
  induction l with
  | nil => simp [replaceMm] at h
  | cons a t ih => simp only [replaceMm] at h; split at h
                   · rcases List.mem_cons.1 h with g | g
                     · exact Or.inl g
                     · exact Or.inr (by simp [g])
                   · rcases List.mem_cons.1 h with g | g
                     · exact Or.inr (by simp [g])
                     · rcases ih g with q | q
                       · exact Or.inl q
                       · exact Or.inr (by simp [q])
theorem ci (g n k : Nat) (l m : List AsidEntry) (hf : ∀ e ∈ l, e.gen = g → e.asid < n) (hi : CurrentGenInjective g l) (hm : ∀ x ∈ m, x = { mmId := k, asid := n, gen := g } ∨ x ∈ l) : CurrentGenInjective g m := by
  intro a b ha hb ga gb e
  rcases hm a ha with p | p <;> rcases hm b hb with q | q
  · rw [p, q]
  · have := hf b q gb; rw [p] at e; simp only at e; omega
  · have := hf a p ga; rw [q] at e; simp only at e; omega
  · exact hi a b p q ga gb e
--nohint fs
--nohint av
--nohint cf
--nohint um
--nohint ci

set_option maxHeartbeats 0 in
theorem step_ok (s : AsidState) (op : AsidOp) (h : ValidAsid s) : ValidAsid (stepAsid s op) := by
  simp only [ValidAsid] at h
  cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidAsid]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · grind [findMm, replaceMm, NoDupMm, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, NoDupMm_ap_id, NoDupMm_replaceMm_id, replaceMm_yw, findMm_pk, NoDupMm_tail_sq, NoDupMm_dropLast_sq]
  · rename_i k h1 _ e he h2 h3; simp at h1; have V := (av _ _ _).1 h.2.2.2.2.2.1; rw [av]; intro x hx; rcases um _ _ _ _ _ hx with g | g
    · rw [g]; exact ⟨Nat.pos_of_ne_zero h1, h.2.2.1, h3, h.2.1, Nat.le_refl _⟩
    · exact V x g
  · have V := (cf _ _ _).1 h.2.2.2.2.2.2.1; rw [cf]; intro x hx z; rcases um _ _ _ _ _ hx with g | g
    · rw [g]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (V x g z)
  · rename_i k _ _ _ _ _ _; exact ci _ s.nextAsid k s.table _ ((cf _ _ _).1 h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.1 (fun x hx => um _ _ _ _ _ hx)
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [findMm, NoDupMm, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, NoDupMm_append, NoDupMm_cat_mmId, findMm_gs, findMm_gn, NoDupMm_ap_id, findMm_pk, NoDupMm_tail_sq, NoDupMm_dropLast_sq]
  · grind [findMm, AllValidEntry, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, AllValidEntry_gp, findMm_pk]
  · grind [findMm, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_gs, findMm_gn, CurrentGenFresh_gp, findMm_pk]
  · rename_i k _ _ _ _; refine ci _ s.nextAsid k s.table _ ((cf _ _ _).1 h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.1 (fun x hx => ?_)
    rcases List.mem_append.1 hx with g | g
    · exact Or.inr g
    · exact Or.inl (List.mem_singleton.1 g)
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [NoDupMm, CurrentGenInjective, NoDupMm_append, NoDupMm_cat_mmId, NoDupMm_ap_id, NoDupMm_tail_sq, NoDupMm_dropLast_sq]
  · grind [AllValidEntry, CurrentGenInjective, AllValidEntry_gp]
  · have V := (av _ _ _).1 h.2.2.2.2.2.1; rw [cf]; intro x hx z; have := (V x hx).2.2.2.2; omega
  · have V := (av _ _ _).1 h.2.2.2.2.2.1; intro a b ha _ z; have := (V a ha).2.2.2.2; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [findMm, removeMm, NoDupMm, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_removeMm_id, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]
  · grind [findMm, removeMm, AllValidEntry, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, removeMm_len, removeMm_mem, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, removeMm_idn, findMm_pk]
  · grind [findMm, removeMm, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, removeMm_len, removeMm_mem, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, CurrentGenFresh_gp, removeMm_idn, findMm_pk]
  · grind [findMm, removeMm, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, removeMm_len, removeMm_mem, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, removeMm_idn, findMm_pk]
  · omega
theorem run_ok (ops : List AsidOp) : ∀ s, ValidAsid s → ValidAsid (runAsid s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidAsid (initAsid cap) := by
  first | (simp [ValidAsid, initAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]; done) | grind [ValidAsid, initAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq] | (simp [ValidAsid, initAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]; omega)
theorem reach_ok (cap : Nat) (ops : List AsidOp) : ValidAsid (runAsid (initAsid cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runAsid (initAsid cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAsid, initAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]; done) | grind [ValidAsid, initAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq] | (simp [ValidAsid, initAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | rfl | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | rfl | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | rfl | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | rfl | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | rfl | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | rfl | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsid]) <;> (repeat' split) <;> first | rfl | grind [findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]))
  · rfl
  · rfl
  · rfl
  · grind [ValidAsid, stepAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]
  · grind [ValidAsid, stepAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]
  · grind [ValidAsid, stepAsid, findMm, replaceMm, removeMm, NoDupMm, AllValidEntry, CurrentGenFresh, CurrentGenInjective, findMm_mem, findMm_none, findMm_isNone, findMm_uniq, removeMm_len, removeMm_mem, NoDupMm_removeMm, removeMm_ne, NoDupMm_append, replaceMm_len_le, replaceMm_len_eq, replaceMm_key, NoDupMm_replaceMm_p, NoDupMm_cat_mmId, findMm_gs, findMm_gn, removeMm_gm, removeMm_gk, removeMm_findMm_gl, AllValidEntry_gp, CurrentGenFresh_gp, removeMm_idn, removeMm_findMm_l, NoDupMm_ap_id, NoDupMm_replaceMm_id, NoDupMm_removeMm_id, replaceMm_yw, findMm_pk, removeMm_NoDupMm_ri, NoDupMm_tail_sq, NoDupMm_dropLast_sq, NoDupMm_removeMm_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
