/-
  AutoPrize (autoprize.org), problem linux-mm-slab-common-find-mergeable-equiv-refcount-destroy
  Accepted 2026-12-31, proof id 60228, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCacheById_mem (k : Nat) (l : List SlabCache) (e : SlabCache) (h : findCacheById k l = some e) : e ∈ l ∧ e.cacheId = k := by
  induction l <;> first | grind [findCacheById] | grind (splits := 20) [findCacheById, Option.isSome]
theorem findCacheById_none (k : Nat) (l : List SlabCache) (h : findCacheById k l = none) : ∀ e ∈ l, e.cacheId ≠ k := by
  induction l <;> first | grind [findCacheById] | grind (splits := 20) [findCacheById, Option.isSome]
theorem findCacheById_isNone (k : Nat) (l : List SlabCache) (h : (findCacheById k l).isSome = false) : findCacheById k l = none := by
  induction l <;> first | grind [findCacheById, Option.isSome] | grind (splits := 20) [findCacheById, Option.isSome, Option.isSome]
theorem findCacheById_uniq (l : List SlabCache) (e : SlabCache) (hn : NoDupCaches l) (h : e ∈ l) : findCacheById e.cacheId l = some e := by
  induction l <;> first | grind [findCacheById, NoDupCaches] | grind (splits := 20) [findCacheById, NoDupCaches, Option.isSome]
theorem sumRefcounts_findCacheById_le (k : Nat) (l : List SlabCache) (e : SlabCache) (h : findCacheById k l = some e) : (e.refcount) ≤ sumRefcounts l := by
  induction l <;> first | grind [findCacheById, sumRefcounts] | grind (splits := 20) [findCacheById, sumRefcounts, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNats_removeNat (k : Nat) (l : List Nat) (h : NoDupNats l) : NoDupNats (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNats, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNats, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNats l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNats, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNats, removeNat_mem, Option.isSome]
theorem sumRefcounts_append (l m : List SlabCache) : sumRefcounts (l ++ m) = sumRefcounts l + sumRefcounts m := by
  induction l <;> first | grind [sumRefcounts] | grind (splits := 20) [sumRefcounts, Option.isSome]
theorem NoDupCaches_append (l : List SlabCache) (a : SlabCache) (h : NoDupCaches l) (h2 : ∀ x ∈ l, x.cacheId ≠ a.cacheId) : NoDupCaches (l ++ [a]) := by
  induction l <;> first | grind [NoDupCaches] | grind (splits := 20) [NoDupCaches, Option.isSome]
theorem NoDupNats_append (l : List Nat) (a : Nat) (h : NoDupNats l) (h2 : a ∉ l) : NoDupNats (l ++ [a]) := by
  induction l <;> first | grind [NoDupNats] | grind (splits := 20) [NoDupNats, Option.isSome]
theorem addAliasToCache_len_le (cid aid : Nat) (l : List SlabCache) : (addAliasToCache cid aid l).length ≤ l.length := by
  induction l <;> first | grind [addAliasToCache] | grind (splits := 20) [addAliasToCache, Option.isSome]
theorem addAliasToCache_len_eq (cid aid : Nat) (l : List SlabCache) : (addAliasToCache cid aid l).length = l.length := by
  induction l <;> first | grind [addAliasToCache] | grind (splits := 20) [addAliasToCache, Option.isSome]
theorem addAliasToCache_key (cid aid : Nat) (l : List SlabCache) (x : SlabCache) (h : x ∈ addAliasToCache cid aid l) : ∃ y ∈ l, y.cacheId = x.cacheId := by
  induction l <;> first | grind [addAliasToCache] | grind (splits := 20) [addAliasToCache, Option.isSome]
theorem NoDupCaches_addAliasToCache_p (cid aid : Nat) (l : List SlabCache) (h : NoDupCaches l) : NoDupCaches (addAliasToCache cid aid l) := by
  induction l <;> first | grind [addAliasToCache, NoDupCaches, addAliasToCache_key] | grind (splits := 20) [addAliasToCache, NoDupCaches, addAliasToCache_key, Option.isSome]
theorem NoDupNats_app (l : List Nat) (m : List Nat) (h : NoDupNats (l ++ m)) : NoDupNats l := by
  induction l <;> first | grind [NoDupNats] | grind (splits := 20) [NoDupNats, Option.isSome]
theorem NoDupCaches_cat_cacheId (l m : List SlabCache) : NoDupCaches (l ++ m) ↔ NoDupCaches l ∧ NoDupCaches m ∧ ∀ x ∈ l, ∀ y ∈ m, x.cacheId ≠ y.cacheId := by
  induction l <;> first | grind [NoDupCaches] | grind (splits := 20) [NoDupCaches, Option.isSome]
theorem NoDupNats_cat (l m : List Nat) : NoDupNats (l ++ m) ↔ NoDupNats l ∧ NoDupNats m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNats] | grind (splits := 20) [NoDupNats, Option.isSome]
theorem findMergeable_gs (sp : CacheSpec) (l : List SlabCache) (x : SlabCache) (h : findMergeable sp l = some x) : x ∈ l ∧ (slabCompat sp x.spec) := by
  induction l <;> first | grind [findMergeable] | grind (splits := 20) [findMergeable, Option.isSome]
theorem findMergeable_gn (sp : CacheSpec) (l : List SlabCache) (h : findMergeable sp l = none) : ∀ x ∈ l, ¬(slabCompat sp x.spec) := by
  induction l <;> first | grind [findMergeable] | grind (splits := 20) [findMergeable, Option.isSome]
theorem findCacheById_gs (cid : Nat) (l : List SlabCache) (x : SlabCache) (h : findCacheById cid l = some x) : x ∈ l ∧ (x.cacheId == cid) := by
  induction l <;> first | grind [findCacheById] | grind (splits := 20) [findCacheById, Option.isSome]
theorem findCacheById_gn (cid : Nat) (l : List SlabCache) (h : findCacheById cid l = none) : ∀ x ∈ l, ¬(x.cacheId == cid) := by
  induction l <;> first | grind [findCacheById] | grind (splits := 20) [findCacheById, Option.isSome]
theorem sumRefcounts_app_add  (l m : List SlabCache) : sumRefcounts  (l ++ m) = sumRefcounts  l + sumRefcounts  m := by
  induction l <;> first | grind [sumRefcounts] | grind (splits := 20) [sumRefcounts, Option.isSome]
theorem NoDupNats_n_hh (l : List Nat) : (NoDupNats l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNats]
  | cons a0 t ih => first | (simp only [NoDupNats, List.nodup_cons, ih]; done) | grind [NoDupNats, List.nodup_cons]
theorem NoDupCaches_n_hh (l : List SlabCache) : (NoDupCaches l) ↔ (l.map (·.cacheId)).Nodup := by
  induction l with
  | nil => simp [NoDupCaches]
  | cons a0 t ih => simp only [NoDupCaches, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupCaches_ap_id (a : SlabCache) (l : List SlabCache) (h : NoDupCaches l) (h2 : ∀ x ∈ l, x.cacheId ≠ a.cacheId) : NoDupCaches (l ++ [a]) := by
  rw [NoDupCaches_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem addAliasToCache_cacheId_s_hh (cid aid : Nat) (l : List SlabCache) : ((addAliasToCache cid aid l).map (·.cacheId)).Sublist (l.map (·.cacheId)) := by
  induction l with
  | nil => simp [addAliasToCache]
  | cons a0 t ih =>
    simp only [addAliasToCache, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupCaches_addAliasToCache_id (cid aid : Nat) (l : List SlabCache) (h : NoDupCaches l) : NoDupCaches (addAliasToCache cid aid l) := by
  rw [NoDupCaches_n_hh] at h ⊢; exact h.sublist (addAliasToCache_cacheId_s_hh cid aid l)
theorem sumRefcounts_findCacheById_fle  (k0 : Nat) (l0 : List SlabCache) (e0 : SlabCache) (h : findCacheById k0 l0 = some e0) : e0.refcount ≤ sumRefcounts l0 := by
  induction l0 with
  | nil => simp [findCacheById] at h
  | cons a0 t0 ih =>
    simp only [findCacheById] at h; split at h
    · cases h; simp only [sumRefcounts]; omega
    · have := ih h; simp only [sumRefcounts]; omega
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
theorem NoDupNats_SlabCache_cacheId_uq_hh (l : List SlabCache) (hn : NoDupNats (l.map (·.cacheId))) (x y : SlabCache) (hx : x ∈ l) (hy : y ∈ l) (e : x.cacheId = y.cacheId) : x = y := by
  rw [NoDupNats_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNats_SlabCache_cacheId_ax_hh (l : List SlabCache) (a : SlabCache) (hn : NoDupNats (l.map (·.cacheId))) (h : ∀ y ∈ l, y.cacheId ≠ a.cacheId) : NoDupNats ((l ++ [a]).map (·.cacheId)) := by
  rw [NoDupNats_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupCaches_SlabCache_cacheId_uq_hh (l : List SlabCache) (hn : NoDupCaches l) (x y : SlabCache) (hx : x ∈ l) (hy : y ∈ l) (e : x.cacheId = y.cacheId) : x = y := by
  rw [NoDupCaches_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findMergeable_pk_hh (sp0 : CacheSpec) (l : List SlabCache) (e : SlabCache) (h : findMergeable sp0 l = some e) : e ∈ l ∧ (slabCompat sp0 e.spec) := by
  induction l generalizing e with
  | nil => simp [findMergeable] at h
  | cons a0 t ih => first | grind [findMergeable] | (simp only [findMergeable] at h; (repeat' split at h) <;> grind)
grind_pattern findMergeable_pk_hh => findMergeable sp0 l, some e
theorem findMergeable_pk (sp0 : CacheSpec) (l : List SlabCache) (e : SlabCache) (h : findMergeable sp0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findMergeable] at h
  | cons a0 t ih => first | grind [findMergeable] | (simp only [findMergeable] at h; (repeat' split at h) <;> grind)
theorem findCacheById_pk_hh (cid0 : Nat) (l : List SlabCache) (e : SlabCache) (h : findCacheById cid0 l = some e) : e ∈ l ∧ (e.cacheId == cid0) := by
  induction l generalizing e with
  | nil => simp [findCacheById] at h
  | cons a0 t ih => first | grind [findCacheById] | (simp only [findCacheById] at h; (repeat' split at h) <;> grind)
grind_pattern findCacheById_pk_hh => findCacheById cid0 l, some e
theorem findCacheById_pk (cid0 : Nat) (l : List SlabCache) (e : SlabCache) (h : findCacheById cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findCacheById] at h
  | cons a0 t ih => first | grind [findCacheById] | (simp only [findCacheById] at h; (repeat' split at h) <;> grind)
theorem sumRefcounts_ml_hh  (l : List SlabCache) (e : SlabCache) (h : e ∈ l) : sumRefcounts  [e] ≤ sumRefcounts  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRefcounts]; omega
                    · have := ih g; simp only [sumRefcounts] at *; omega
grind_pattern sumRefcounts_ml_hh => sumRefcounts  l, e ∈ l
theorem NoDupNats_pw_hh (l : List Nat) : NoDupNats l ↔ l.Pairwise (fun uu vv => uu ≠ vv) := by
  induction l with
  | nil => simp [NoDupNats]
  | cons a t ih => first | (simp only [NoDupNats, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupNats]
    | cons c u =>
      simp only [NoDupNats] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupNats_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : NoDupNats l) : NoDupNats m := by
  rw [NoDupNats_pw_hh] at *; exact h2.sublist h
theorem NoDupNats_tail_sq (l : List Nat) (h : NoDupNats l) : NoDupNats l.tail := NoDupNats_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupNats_dropLast_sq (l : List Nat) (h : NoDupNats l) : NoDupNats l.dropLast := NoDupNats_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupCaches_pw_hh (l : List SlabCache) : NoDupCaches l ↔ l.Pairwise (fun uu vv => uu.cacheId ≠ vv.cacheId) := by
  induction l with
  | nil => simp [NoDupCaches]
  | cons a t ih => first | (simp only [NoDupCaches, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupCaches]
    | cons c u =>
      simp only [NoDupCaches] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupCaches_sl_hh (l m : List SlabCache) (h : m.Sublist l) (h2 : NoDupCaches l) : NoDupCaches m := by
  rw [NoDupCaches_pw_hh] at *; exact h2.sublist h
theorem NoDupCaches_tail_sq (l : List SlabCache) (h : NoDupCaches l) : NoDupCaches l.tail := NoDupCaches_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupCaches_dropLast_sq (l : List SlabCache) (h : NoDupCaches l) : NoDupCaches l.dropLast := NoDupCaches_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeNat_sb_hh (x0 : Nat) (l : List Nat) : (removeNat x0 l).Sublist l := by
  induction l with
  | nil => simp [removeNat]
  | cons a0 t ih => simp only [removeNat]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupNats_removeNat_sq (x0 : Nat) (l : List Nat) (h : NoDupNats l) : NoDupNats (removeNat x0 l) := NoDupNats_sl_hh _ _ (removeNat_sb_hh x0 l) h
--auto
theorem nd (l : List Nat) : NoDupNats l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNats]
  | cons a t ih => simp only [NoDupNats, List.nodup_cons, ih]; exact and_congr ⟨fun h m => h a m rfl, fun h y m e => h (e ▸ m)⟩ Iff.rfl
theorem nk (l : List SlabCache) : NoDupCaches l ↔ (l.map (·.cacheId)).Nodup := by
  induction l with
  | nil => simp [NoDupCaches]
  | cons a t ih => simp only [NoDupCaches, List.map_cons, List.nodup_cons, ih]; exact and_congr ⟨fun h m => (by obtain ⟨d, m, e⟩ := List.mem_map.1 m; exact h d m e.symm), fun h y m e => h (List.mem_map.2 ⟨y, m, e.symm⟩)⟩ Iff.rfl
theorem sm (p q : List SlabCache) : sumRefcounts (p ++ q) = sumRefcounts p + sumRefcounts q := by
  induction p with
  | nil => simp [sumRefcounts]
  | cons a t ih => simp only [List.cons_append, sumRefcounts, ih, Nat.add_assoc]
theorem sy (a b : CacheSpec) : slabCompat a b = slabCompat b a := by
  unfold slabCompat; rw [Bool.and_comm (isMergeable a), BEq.comm (a := effectiveSize a), BEq.comm (a := effAlign a), BEq.comm (a := a.flags.reclaimAccount), BEq.comm (a := a.flags.account), BEq.comm (a := a.flags.typesafeByRcu)]
theorem rn (x : Nat) (l : List Nat) : removeNat x l = l.erase x := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.erase_cons, removeNat, ih]
def P (l : List SlabCache) (nc na : Nat) : Prop := (l.map (·.cacheId)).Nodup ∧
  (∀ c ∈ l, 1 ≤ c.refcount ∧ c.refcount = c.aliases.length ∧ c.aliases.Nodup ∧ c.cacheId < nc ∧ (∀ a ∈ c.aliases, a < na)) ∧
  (∀ c1 ∈ l, ∀ c2 ∈ l, c1.cacheId ≠ c2.cacheId → slabCompat c1.spec c2.spec = false ∧ (∀ a ∈ c1.aliases, a ∉ c2.aliases))
theorem vp (s : SlabRegistry) (h : ValidSlab s) : P s.caches s.nextCacheId s.nextAliasId :=
  ⟨(nk _).1 h.2.2.1, fun c m => have q := h.2.2.2.1 c m; ⟨q.1, q.2.1, (nd _).1 q.2.2.1, q.2.2.2⟩, fun a m b k => h.2.2.2.2.1 a b m k⟩
theorem pv (s : SlabRegistry) (a : 1 ≤ s.nextCacheId) (b : 1 ≤ s.nextAliasId) (h : P s.caches s.nextCacheId s.nextAliasId) (e : s.activeAliases = sumRefcounts s.caches) (f : s.caches.length + s.destroyedCount + 1 = s.nextCacheId) : ValidSlab s :=
  ⟨a, b, (nk _).2 h.1, fun c m => have q := h.2.1 c m; ⟨q.1, q.2.1, (nd _).2 q.2.2.1, q.2.2.2⟩, fun a b m k => h.2.2 a m b k, e, f⟩
theorem mm (p q : List SlabCache) (c d x : SlabCache) (m : x ∈ p ++ d :: q) : x = d ∨ x ∈ p ++ c :: q := by
  rcases List.mem_append.1 m with m | m
  · exact Or.inr (List.mem_append.2 (Or.inl m))
  · rcases List.mem_cons.1 m with m | m
    · exact Or.inl m
    · exact Or.inr (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ m)))
theorem rp (p q : List SlabCache) (c d : SlabCache) (n u v : Nat) (h : P (p ++ c :: q) n u) (e1 : d.cacheId = c.cacheId) (e2 : d.spec = c.spec) (r1 : 1 ≤ d.refcount) (r2 : d.refcount = d.aliases.length) (r3 : d.aliases.Nodup) (le : u ≤ v) (al : ∀ a ∈ d.aliases, a < v ∧ (a ∈ c.aliases ∨ u ≤ a)) : P (p ++ d :: q) n v := by
  have mc : c ∈ p ++ c :: q := by simp
  refine ⟨?_, fun x m => ?_, fun x m y k ne => ?_⟩
  · have := h.1; simp only [List.map_append, List.map_cons, e1] at this ⊢; exact this
  · rcases mm p q c d x m with r | r
    · subst r; exact ⟨r1, r2, r3, by rw [e1]; exact (h.2.1 c mc).2.2.2.1, fun a z => (al a z).1⟩
    · have g := h.2.1 x r; exact ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, fun a z => Nat.lt_of_lt_of_le (g.2.2.2.2 a z) le⟩
  · rcases mm p q c d x m with r | r <;> rcases mm p q c d y k with w | w
    · rw [r, w] at ne; exact absurd rfl ne
    · subst r; rw [e1] at ne; have g := h.2.2 c mc y w ne; refine ⟨by rw [e2]; exact g.1, fun a z z2 => ?_⟩
      rcases (al a z).2 with o | o
      · exact g.2 a o z2
      · have := (h.2.1 y w).2.2.2.2 a z2; omega
    · subst w; rw [e1] at ne; have g := h.2.2 x r c mc ne; refine ⟨by rw [e2]; exact g.1, fun a z2 z => ?_⟩
      rcases (al a z).2 with o | o
      · exact g.2 a z2 o
      · have := (h.2.1 x r).2.2.2.2 a z2; omega
    · exact h.2.2 x r y w ne
theorem dl (p q : List SlabCache) (c : SlabCache) (n u : Nat) (h : P (p ++ c :: q) n u) : P (p ++ q) n u := by
  have S : (p ++ q).Sublist (p ++ c :: q) := (List.Sublist.refl p).append (List.sublist_cons_self c q)
  exact ⟨h.1.sublist (S.map _), fun x m => h.2.1 x (S.subset m), fun x m y k => h.2.2 x (S.subset m) y (S.subset k)⟩
theorem fm (sp : CacheSpec) (l : List SlabCache) : (∀ c, findMergeable sp l = some c → c ∈ l) ∧ (findMergeable sp l = none → ∀ c ∈ l, slabCompat sp c.spec = false) := by
  induction l with
  | nil => exact ⟨fun c h => (by cases h), fun _ c m => (by cases m)⟩
  | cons a t ih =>
    simp only [findMergeable]; split
    · exact ⟨fun c h => (by cases h; simp), fun h => (by cases h)⟩
    · rename_i z; refine ⟨fun c h => List.mem_cons_of_mem _ (ih.1 c h), fun h c m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact Bool.eq_false_iff.2 z
      · exact ih.2 h c m
theorem ad (i a : Nat) (l : List SlabCache) (h : ∃ c ∈ l, c.cacheId = i) : ∃ p c q, l = p ++ c :: q ∧ addAliasToCache i a l = p ++ { c with refcount := c.refcount + 1, aliases := a :: c.aliases } :: q := by
  induction l with
  | nil => obtain ⟨c, m, _⟩ := h; cases m
  | cons b t ih =>
    simp only [addAliasToCache]; split
    · exact ⟨[], b, t, rfl, rfl⟩
    · rename_i z; obtain ⟨c, m, e⟩ := h; rcases List.mem_cons.1 m with m | m
      · subst m; exact absurd (by simpa using e) z
      · obtain ⟨p, c, q, e1, e2⟩ := ih ⟨c, m, e⟩; exact ⟨b :: p, c, q, by rw [e1]; rfl, by rw [e2]; rfl⟩
theorem dx (a : Nat) (l : List SlabCache) : ((∀ c ∈ l, a ∉ c.aliases) ∧ destroyAliasInCaches a l = (l, false, false)) ∨ ∃ p c q, l = p ++ c :: q ∧ a ∈ c.aliases ∧ ((c.refcount = 1 ∧ destroyAliasInCaches a l = (p ++ q, true, true)) ∨ (c.refcount ≠ 1 ∧ destroyAliasInCaches a l = (p ++ { c with refcount := c.refcount - 1, aliases := removeNat a c.aliases } :: q, true, false))) := by
  induction l with
  | nil => exact Or.inl ⟨fun c m => (by cases m), rfl⟩
  | cons b t ih =>
    by_cases z : a ∈ b.aliases
    · have z' : b.aliases.contains a = true := List.contains_iff_mem.2 z
      right; refine ⟨[], b, t, rfl, z, ?_⟩; simp only [destroyAliasInCaches, if_pos z']; by_cases y : b.refcount = 1
      · left; exact ⟨y, by rw [if_pos (by simpa using y)]; rfl⟩
      · right; exact ⟨y, by rw [if_neg (by simpa using y)]; rfl⟩
    · have z' : ¬ b.aliases.contains a = true := fun h => z (List.contains_iff_mem.1 h)
      simp only [destroyAliasInCaches, if_neg z']
      rcases ih with ⟨i1, i2⟩ | ⟨p, c, q, e, m, i | i⟩
      · left; refine ⟨fun c m => ?_, by rw [i2]⟩; rcases List.mem_cons.1 m with m | m
        · rw [m]; exact z
        · exact i1 c m
      · right; refine ⟨b :: p, c, q, by rw [e]; rfl, m, Or.inl ⟨i.1, by rw [i.2]; rfl⟩⟩
      · right; refine ⟨b :: p, c, q, by rw [e]; rfl, m, Or.inr ⟨i.1, by rw [i.2]; rfl⟩⟩
theorem dg (p q : List SlabCache) (c : SlabCache) (n u a : Nat) (h : P (p ++ c :: q) n u) (m : a ∈ c.aliases) (z : c.refcount ≠ 1) : P (p ++ { c with refcount := c.refcount - 1, aliases := removeNat a c.aliases } :: q) n u := by
  have g := h.2.1 c (by simp); have L := List.length_erase_of_mem m
  refine rp p q c _ n u u h rfl rfl ?_ ?_ ?_ (Nat.le_refl _) ?_
  · show 1 ≤ c.refcount - 1; omega
  · show c.refcount - 1 = (removeNat a c.aliases).length; rw [rn, L]; omega
  · show (removeNat a c.aliases).Nodup; rw [rn]; exact g.2.2.1.erase _
  · intro x k; have k : x ∈ removeNat a c.aliases := k; rw [rn] at k; have k := List.mem_of_mem_erase k; exact ⟨g.2.2.2.2 x k, Or.inl k⟩
theorem step_ok (s : SlabRegistry) (op : SlabOp) (h : ValidSlab s) : ValidSlab (stepSlab s op) := by
  have j := vp s h; have h0 := h; obtain ⟨h1, h2, _, _, _, h6, h7⟩ := h
  cases op with
  | createCache sp =>
    simp only [stepSlab]; split
    · rename_i c e; have mc := (fm _ _).1 c e; obtain ⟨p, d, q, e1, e2⟩ := ad c.cacheId s.nextAliasId s.caches ⟨c, mc, rfl⟩
      rw [e1] at j h6 h7; have g := j.2.1 d (by simp)
      refine pv _ h1 (Nat.le_succ_of_le h2) ?_ ?_ ?_
      · show P (addAliasToCache _ _ _) _ _; rw [e2]; refine rp p q d _ _ s.nextAliasId (s.nextAliasId + 1) j rfl rfl (Nat.succ_pos _) (congrArg (· + 1) g.2.1) ?_ (Nat.le_succ _) ?_
        · exact List.nodup_cons.2 ⟨fun m => Nat.lt_irrefl _ (g.2.2.2.2 _ m), g.2.2.1⟩
        · intro a m; rcases List.mem_cons.1 m with m | m
          · subst m; exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_refl _)⟩
          · exact ⟨Nat.lt_succ_of_lt (g.2.2.2.2 a m), Or.inl m⟩
      · show s.activeAliases + 1 = sumRefcounts (addAliasToCache _ _ _); rw [e2, h6, sm, sm]; simp only [sumRefcounts]; omega
      · show (addAliasToCache _ _ _).length + s.destroyedCount + 1 = s.nextCacheId; rw [e2, ← h7]; simp only [List.length_append, List.length_cons]
    · rename_i e; have F := (fm _ _).2 e
      refine pv _ (Nat.succ_pos _) (Nat.succ_pos _) ⟨?_, fun x m => ?_, fun x m y k ne => ?_⟩ ?_ ?_
      · refine List.nodup_cons.2 ⟨fun m => ?_, j.1⟩; obtain ⟨x, m, r⟩ := List.mem_map.1 m; have := (j.2.1 x m).2.2.2.1; have r : x.cacheId = s.nextCacheId := r; omega
      · rcases List.mem_cons.1 m with m | m
        · subst m; exact ⟨Nat.le_refl _, rfl, by simp, Nat.lt_succ_self _, fun a k => by rw [List.mem_singleton.1 k]; exact Nat.lt_succ_self _⟩
        · have g := j.2.1 x m; exact ⟨g.1, g.2.1, g.2.2.1, Nat.lt_succ_of_lt g.2.2.2.1, fun a k => Nat.lt_succ_of_lt (g.2.2.2.2 a k)⟩
      · rcases List.mem_cons.1 m with m | m <;> rcases List.mem_cons.1 k with k | k
        · rw [m, k] at ne; exact absurd rfl ne
        · subst m; exact ⟨F y k, fun a z z2 => by rw [List.mem_singleton.1 z] at z2; exact Nat.lt_irrefl _ ((j.2.1 y k).2.2.2.2 _ z2)⟩
        · subst k; exact ⟨by rw [sy]; exact F x m, fun a z2 z => by rw [List.mem_singleton.1 z] at z2; exact Nat.lt_irrefl _ ((j.2.1 x m).2.2.2.2 _ z2)⟩
        · exact j.2.2 x m y k ne
      · show s.activeAliases + 1 = 1 + sumRefcounts s.caches; omega
      · show s.caches.length + 1 + s.destroyedCount + 1 = s.nextCacheId + 1; omega
  | destroyAlias a =>
    rcases dx a s.caches with ⟨_, e⟩ | ⟨p, c, q, e1, m, ⟨r, e⟩ | ⟨r, e⟩⟩
    · simp only [stepSlab, e]; exact h0
    · simp only [stepSlab, e]; rw [e1] at j h6 h7; refine pv _ h1 h2 (dl _ _ c _ _ j) ?_ ?_
      · show s.activeAliases - 1 = sumRefcounts (p ++ q); rw [h6, sm, sm]; simp only [sumRefcounts]; omega
      · show (p ++ q).length + (s.destroyedCount + 1) + 1 = s.nextCacheId; rw [← h7]; simp only [List.length_append, List.length_cons]; omega
    · simp only [stepSlab, e]; rw [e1] at j h6 h7; have g := (j.2.1 c (by simp)).1; refine pv _ h1 h2 (dg _ _ c _ _ a j m r) ?_ ?_
      · show s.activeAliases - 1 = sumRefcounts (p ++ _ :: q); rw [h6, sm, sm]; simp only [sumRefcounts]; omega
      · show (p ++ _ :: q).length + s.destroyedCount + 1 = s.nextCacheId; rw [← h7]; simp only [List.length_append, List.length_cons]
theorem fi (i : Nat) (p q : List SlabCache) (h : i ∉ p.map (·.cacheId)) : findCacheById i (p ++ q) = findCacheById i q := by
  induction p with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, List.mem_cons, not_or] at h; simp only [List.cons_append, findCacheById]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem fw (s : SlabRegistry) (c : SlabCache) (a : Nat) (h : ValidSlab s) (mc : c ∈ s.caches) (m : a ∈ c.aliases) : (1 < c.refcount → (stepSlab s (.destroyAlias a)).destroyedCount = s.destroyedCount ∧ (stepSlab s (.destroyAlias a)).caches.length = s.caches.length ∧ (∃ c', findCacheById c.cacheId (stepSlab s (.destroyAlias a)).caches = some c' ∧ c'.refcount = c.refcount - 1)) ∧ (c.refcount = 1 → (stepSlab s (.destroyAlias a)).destroyedCount = s.destroyedCount + 1 ∧ (stepSlab s (.destroyAlias a)).caches.length + 1 = s.caches.length ∧ findCacheById c.cacheId (stepSlab s (.destroyAlias a)).caches = none) := by
  have j := vp s h
  have K : ∀ p d q, s.caches = p ++ d :: q → a ∈ d.aliases → d = c ∧ c.cacheId ∉ p.map (·.cacheId) ∧ c.cacheId ∉ q.map (·.cacheId) := by
    intro p d q e k; rw [e] at j mc
    have i : d.cacheId = c.cacheId := Decidable.byContradiction fun n => (j.2.2 d (by simp) c mc n).2 a k m
    have N := j.1; rw [List.map_append, List.map_cons, List.nodup_append] at N
    have n1 : d.cacheId ∉ p.map (·.cacheId) := fun z => N.2.2 _ z _ (List.mem_cons_self) rfl
    have n2 := (List.nodup_cons.1 N.2.1).1
    rw [← i]; refine ⟨?_, n1, n2⟩
    rcases List.mem_append.1 mc with z | z
    · exact absurd (List.mem_map.2 ⟨c, z, i.symm⟩) n1
    · rcases List.mem_cons.1 z with z | z
      · exact z.symm
      · exact absurd (List.mem_map.2 ⟨c, z, i.symm⟩) n2
  have L0 : ∀ q : List SlabCache, c.cacheId ∉ q.map (·.cacheId) → findCacheById c.cacheId q = none := by
    intro q n; have := fi c.cacheId q [] n; rwa [List.append_nil] at this
  rcases dx a s.caches with ⟨n, _⟩ | ⟨p, d, q, e1, k, ⟨r, e⟩ | ⟨r, e⟩⟩
  · exact absurd m (n c mc)
  · obtain ⟨z, n1, n2⟩ := K p d q e1 k; subst z; simp only [stepSlab, e]; refine ⟨fun y => absurd r (by omega), fun _ => ⟨rfl, ?_, ?_⟩⟩
    · show (p ++ q).length + 1 = _; rw [e1]; simp only [List.length_append, List.length_cons]; omega
    · show findCacheById _ (p ++ q) = none; rw [fi _ _ _ n1]; exact L0 q n2
  · obtain ⟨z, n1, n2⟩ := K p d q e1 k; subst z; simp only [stepSlab, e]; refine ⟨fun y => ⟨rfl, ?_, ⟨({ d with refcount := d.refcount - 1, aliases := removeNat a d.aliases } : SlabCache), ?_, rfl⟩⟩, fun y => absurd y r⟩
    · show (p ++ _ :: q).length = _; rw [e1]; simp only [List.length_append, List.length_cons]
    · show findCacheById _ (p ++ _ :: q) = _; rw [fi _ _ _ n1]; simp only [findCacheById, beq_self_eq_true, if_true]
--nohint nd
--nohint nk
--nohint sm
--nohint sy
--nohint rn
--nohint P
--nohint vp
--nohint pv
--nohint mm
--nohint rp
--nohint dl
--nohint fm
--nohint ad
--nohint dx
--nohint dg
--nohint fi
--nohint fw



theorem run_ok (ops : List SlabOp) : ∀ s, ValidSlab s → ValidSlab (runSlab s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSlab (initSlab ) := by
  first | (simp [ValidSlab, initSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]; done) | grind [ValidSlab, initSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq] | (simp [ValidSlab, initSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]; omega)
theorem reach_ok  (ops : List SlabOp) : ValidSlab (runSlab (initSlab ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSlab (initSlab ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSlab, initSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]; done) | grind [ValidSlab, initSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq] | (simp [ValidSlab, initSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]; omega))
  · (simp_all [effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, initSlab, stepSlab, runSlab, NoDupNats, NoDupCaches, ValidSlab, hwFlags, slabWitnessTrace, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]; done)
  · grind [ValidSlab, stepSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]
  · grind [ValidSlab, stepSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]
  · grind [ValidSlab, stepSlab, effAlign, effectiveSize, isMergeable, slabCompat, findMergeable, findCacheById, addAliasToCache, removeNat, destroyAliasInCaches, sumRefcounts, NoDupNats, NoDupCaches, hwFlags, findCacheById_mem, findCacheById_none, findCacheById_isNone, findCacheById_uniq, sumRefcounts_findCacheById_le, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNats_removeNat, removeNat_not, sumRefcounts_append, NoDupCaches_append, NoDupNats_append, addAliasToCache_len_le, addAliasToCache_len_eq, addAliasToCache_key, NoDupCaches_addAliasToCache_p, NoDupNats_app, NoDupCaches_cat_cacheId, NoDupNats_cat, findMergeable_gs, findMergeable_gn, findCacheById_gs, findCacheById_gn, sumRefcounts_app_add, NoDupCaches_ap_id, NoDupCaches_addAliasToCache_id, sumRefcounts_findCacheById_fle, findMergeable_pk, findCacheById_pk, NoDupNats_tail_sq, NoDupNats_dropLast_sq, NoDupCaches_tail_sq, NoDupCaches_dropLast_sq, NoDupNats_removeNat_sq]
  · exact ((fw _ _ _ (by assumption) (by assumption) (by assumption)).1 (by assumption)).1
  · exact ((fw _ _ _ (by assumption) (by assumption) (by assumption)).1 (by assumption)).2.1
  · exact ((fw _ _ _ (by assumption) (by assumption) (by assumption)).1 (by assumption)).2.2
  · exact ((fw _ _ _ (by assumption) (by assumption) (by assumption)).2 (by assumption)).1
  · exact ((fw _ _ _ (by assumption) (by assumption) (by assumption)).2 (by assumption)).2.1
  · exact ((fw _ _ _ (by assumption) (by assumption) (by assumption)).2 (by assumption)).2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
