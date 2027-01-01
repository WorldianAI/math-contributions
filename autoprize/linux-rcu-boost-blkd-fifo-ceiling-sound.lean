/-
  AutoPrize (autoprize.org), problem linux-rcu-boost-blkd-fifo-ceiling-sound
  Accepted 2026-12-31, proof id 61258, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getBlkd_mem (k : Nat) (l : List BlkdReader) (e : BlkdReader) (h : getBlkd k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getBlkd] | grind (splits := 20) [getBlkd, Option.isSome]
theorem getBlkd_none (k : Nat) (l : List BlkdReader) (h : getBlkd k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getBlkd] | grind (splits := 20) [getBlkd, Option.isSome]
theorem getBlkd_isNone (k : Nat) (l : List BlkdReader) (h : (getBlkd k l).isSome = false) : getBlkd k l = none := by
  induction l <;> first | grind [getBlkd, Option.isSome] | grind (splits := 20) [getBlkd, Option.isSome, Option.isSome]
theorem allUnboosted_getBlkd (k : Nat) (l : List BlkdReader) (e : BlkdReader) (hl : allUnboosted l) (h : getBlkd k l = some e) : e.boosted = false := by
  induction l <;> first | grind [getBlkd, allUnboosted] | grind (splits := 20) [getBlkd, allUnboosted, Option.isSome]
theorem allUnboosted_mem (l : List BlkdReader) (e : BlkdReader) (h : allUnboosted l) (hm : e ∈ l) : e.boosted = false := by
  induction l <;> first | grind [allUnboosted] | grind (splits := 20) [allUnboosted, Option.isSome]
theorem allUnboosted_append (l m : List BlkdReader) : allUnboosted (l ++ m) ↔ allUnboosted l ∧ allUnboosted m := by
  induction l <;> first | grind [allUnboosted] | grind (splits := 20) [allUnboosted, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem allUnboosted_cat (l m : List BlkdReader) : allUnboosted (l ++ m) ↔ allUnboosted l ∧ allUnboosted m := by
  induction l <;> first | grind [allUnboosted] | grind (splits := 20) [allUnboosted, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getBlkd_gs (tid : Nat) (l : List BlkdReader) (x : BlkdReader) (h : getBlkd tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getBlkd] | grind (splits := 20) [getBlkd, Option.isSome]
theorem getBlkd_gn (tid : Nat) (l : List BlkdReader) (h : getBlkd tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getBlkd] | grind (splits := 20) [getBlkd, Option.isSome]
theorem allUnboosted_gp  (l : List BlkdReader) (x : BlkdReader) (h : allUnboosted l) (hm : x ∈ l) : (x.boosted = false) := by
  induction l <;> first | grind [allUnboosted] | grind (splits := 20) [allUnboosted, Option.isSome]
theorem SortedEpoch_so (a : BlkdReader) (l : List BlkdReader) : SortedEpoch (a :: l) ↔ (∀ x ∈ l, a.gpEpoch ≤ x.gpEpoch) ∧ SortedEpoch l := by
  induction l generalizing a <;> first | grind [SortedEpoch] | grind (splits := 20) [SortedEpoch, Option.isSome]
theorem SortedEpoch_st (a : BlkdReader) (l : List BlkdReader) (h : SortedEpoch (a :: l)) : SortedEpoch l := by
  induction l <;> first | grind [SortedEpoch] | grind (splits := 20) [SortedEpoch, Option.isSome]
theorem SortedEpoch_sa (b : BlkdReader) (l : List BlkdReader) (h : SortedEpoch l) (h2 : ∀ x ∈ l, x.gpEpoch ≤ b.gpEpoch) : SortedEpoch (l ++ [b]) := by
  induction l <;> first | grind [SortedEpoch, SortedEpoch_so] | grind (splits := 20) [SortedEpoch, SortedEpoch_so, Option.isSome]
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
theorem NoDupNat_tid_ap_id (a : BlkdReader) (l : List BlkdReader) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_BlkdReader_tid_uq_hh (l : List BlkdReader) (hn : NoDupNat (l.map (·.tid))) (x y : BlkdReader) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BlkdReader_tid_ax_hh (l : List BlkdReader) (a : BlkdReader) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeBlkd_xs_hh (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.tid == tid0) := by
  induction l generalizing r with
  | nil => simp [removeBlkd] at h
  | cons a0 t ih =>
    simp only [removeBlkd] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem removeBlkd_xl (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeBlkd_xm (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) : x ∈ l ∧ (x.tid == tid0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeBlkd_xu (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) (y : BlkdReader) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeBlkd_xv (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) (y : BlkdReader) (hy : y ∈ l) (hc : ¬ (y.tid == tid0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem removeBlkd_tid_xn_hh (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) (hn : (l.map (·.tid)).Nodup) : (r.map (·.tid)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeBlkd_tid_xp (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) (hn : NoDupNat (l.map (·.tid))) : NoDupNat (r.map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeBlkd_tid_xn_hh (h := h) (hn := hn)
theorem removeBlkd_boosted_xn_hh (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) (hn : (l.map (·.boosted)).Nodup) : (r.map (·.boosted)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem allUnboosted_dm_hh (a : List BlkdReader) (x : BlkdReader) (b : List BlkdReader) (h : allUnboosted (a ++ x :: b)) : allUnboosted (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [allUnboosted] at h; exact h.2) | (cases b <;> grind [allUnboosted]) | grind [allUnboosted]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [allUnboosted] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, allUnboosted] at * <;> grind [allUnboosted]) | grind [allUnboosted]
theorem allUnboosted_removeBlkd_xq (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) (hn : allUnboosted l) : allUnboosted r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact allUnboosted_dm_hh _ _ _ hn
theorem SortedEpoch_dm_hh (a : List BlkdReader) (x : BlkdReader) (b : List BlkdReader) (h : SortedEpoch (a ++ x :: b)) : SortedEpoch (a ++ b) := by
  induction a with
  | nil => simp only [List.nil_append] at *; first | (simp only [SortedEpoch] at h; exact h.2) | (cases b <;> grind [SortedEpoch]) | grind [SortedEpoch]
  | cons c a ih => simp only [List.cons_append] at *; first | (simp only [SortedEpoch] at h ⊢; exact ⟨fun y hy => h.1 y (by simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]), ih h.2⟩) | (cases a <;> cases b <;> simp only [List.nil_append, List.cons_append, SortedEpoch] at * <;> grind [SortedEpoch]) | grind [SortedEpoch]
theorem SortedEpoch_removeBlkd_xq (tid0 : Nat) (l : List BlkdReader) (x : BlkdReader) (r : List BlkdReader) (h : (removeBlkd tid0 l) = some (x, r)) (hn : SortedEpoch l) : SortedEpoch r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeBlkd_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact SortedEpoch_dm_hh _ _ _ hn
theorem getBlkd_pk_hh (tid0 : Nat) (l : List BlkdReader) (e : BlkdReader) (h : getBlkd tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getBlkd] at h
  | cons a0 t ih => first | grind [getBlkd] | (simp only [getBlkd] at h; (repeat' split at h) <;> grind)
grind_pattern getBlkd_pk_hh => getBlkd tid0 l, some e
theorem getBlkd_pk (tid0 : Nat) (l : List BlkdReader) (e : BlkdReader) (h : getBlkd tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getBlkd] at h
  | cons a0 t ih => first | grind [getBlkd] | (simp only [getBlkd] at h; (repeat' split at h) <;> grind)
theorem SortedEpoch_pw_hh (l : List BlkdReader) : SortedEpoch l ↔ l.Pairwise (fun uu vv => uu.gpEpoch ≤ vv.gpEpoch) := by
  induction l with
  | nil => simp [SortedEpoch]
  | cons a t ih => first | (simp only [SortedEpoch, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [SortedEpoch]
    | cons c u =>
      simp only [SortedEpoch] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem SortedEpoch_sl_hh (l m : List BlkdReader) (h : m.Sublist l) (h2 : SortedEpoch l) : SortedEpoch m := by
  rw [SortedEpoch_pw_hh] at *; exact h2.sublist h
theorem SortedEpoch_tail_sq (l : List BlkdReader) (h : SortedEpoch l) : SortedEpoch l.tail := SortedEpoch_sl_hh _ _ (List.tail_sublist _) h
theorem SortedEpoch_dropLast_sq (l : List BlkdReader) (h : SortedEpoch l) : SortedEpoch l.dropLast := SortedEpoch_sl_hh _ _ (List.dropLast_sublist _) h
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
theorem gn (i : Nat) (l : List BlkdReader) (h : getBlkd i l = none) : ∀ r ∈ l, r.tid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getBlkd] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List BlkdReader) (h : getBlkd i l = none) : i ∉ l.map (·.tid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem so (l : List BlkdReader) : SortedEpoch l ↔ l.Pairwise (fun a b => a.gpEpoch ≤ b.gpEpoch) := by
  induction l with
  | nil => simp [SortedEpoch]
  | cons a t ih => cases t with
    | nil => simp [SortedEpoch]
    | cons b r => rw [List.pairwise_cons, ← ih]; constructor
                  · intro h; refine ⟨fun x m => ?_, h.2⟩; rcases List.mem_cons.1 m with m | m
                    · rw [m]; exact h.1
                    · exact Nat.le_trans h.1 ((List.pairwise_cons.1 (ih.1 h.2)).1 x m)
                  · intro h; exact ⟨h.1 b List.mem_cons_self, h.2⟩
def BP (a b : BlkdReader) : Prop := a.boosted = false → b.boosted = false
theorem au (l : List BlkdReader) : allUnboosted l ↔ ∀ x ∈ l, x.boosted = false := by
  induction l with
  | nil => simp [allUnboosted]
  | cons a t ih => simp only [allUnboosted, ih, List.mem_cons]; exact ⟨fun h x m => m.elim (fun e => by rw [e]; exact h.1) (h.2 x), fun h => ⟨h a (Or.inl rfl), fun x m => h x (Or.inr m)⟩⟩
theorem bo (l : List BlkdReader) : BoostPrefix l ↔ l.Pairwise BP := by
  induction l with
  | nil => simp [BoostPrefix]
  | cons a t ih => rw [List.pairwise_cons]; simp only [BoostPrefix]; split
                   · rename_i z; rw [ih]; exact ⟨fun h => ⟨fun x _ k => (by rw [z] at k; cases k), h⟩, fun h => h.2⟩
                   · rename_i z; have z : a.boosted = false := by simpa using z
                     rw [au]; refine ⟨fun h => ⟨fun x m _ => h x m, ?_⟩, fun h x m => h.1 x m z⟩
                     exact List.pairwise_of_forall_mem_list fun x _ y m _ => h y m
theorem bf (g c : Nat) (l : List BlkdReader) : ∀ r, boostFirstEligible g c l = some r → ∃ a x b, l = a ++ x :: b ∧ r = a ++ { x with boosted := true, effPrio := Nat.max x.basePrio c } :: b ∧ x.boosted = false ∧ x.gpEpoch ≤ g ∧ ∀ y ∈ a, y.boosted = false → ¬ y.gpEpoch ≤ g := by
  induction l with
  | nil => intro r h; cases h
  | cons a t ih =>
    intro r h; simp only [boostFirstEligible] at h; split at h
    · rename_i z; have z : a.boosted = false ∧ a.gpEpoch ≤ g := by simpa using z
      cases h; exact ⟨[], a, t, rfl, rfl, z.1, z.2, fun y m => (by cases m)⟩
    · rename_i z; split at h
      · cases h
      · rename_i q e; cases h; obtain ⟨u, x, b, h1, h2, h3, h4, h5⟩ := ih _ e
        refine ⟨a :: u, x, b, by rw [h1]; rfl, by rw [h2]; rfl, h3, h4, fun y m k l => ?_⟩
        rcases List.mem_cons.1 m with m | m
        · rw [m] at k l; exact z (by simp [k, l])
        · exact h5 y m k l
theorem bs (g c : Nat) (l r : List BlkdReader) (h : boostFirstEligible g c l = some r) (s : SortedEpoch l) (b : BoostPrefix l) : r.map (·.tid) = l.map (·.tid) ∧ SortedEpoch r ∧ BoostPrefix r ∧ countBoosted r = countBoosted l + 1 ∧ ∀ y ∈ r, y ∈ l ∨ ∃ x ∈ l, x.boosted = false ∧ x.gpEpoch ≤ g ∧ y = { x with boosted := true, effPrio := Nat.max x.basePrio c } := by
  obtain ⟨u, x, v, h1, h2, h3, h4, h5⟩ := bf g c l r h; rw [so] at s ⊢; rw [bo] at b ⊢; subst h1; subst h2
  obtain ⟨s1, s2, s3⟩ := List.pairwise_append.1 s; obtain ⟨b1, b2, b3⟩ := List.pairwise_append.1 b
  have ab : ∀ y ∈ u, y.boosted = true := fun y m => by
    cases k : y.boosted with
    | true => rfl
    | false => exact absurd (Nat.le_trans (s3 y m x List.mem_cons_self) h4) (h5 y m k)
  refine ⟨by simp, List.pairwise_append.2 ⟨s1, List.pairwise_cons.2 (List.pairwise_cons.1 s2), fun y m z k => ?_⟩, List.pairwise_append.2 ⟨b1, List.pairwise_cons.2 ⟨fun z _ k => (by cases k), (List.pairwise_cons.1 b2).2⟩, fun y m z _ k => (by rw [ab y m] at k; cases k)⟩, ?_, fun y m => ?_⟩
  · rcases List.mem_cons.1 k with k | k
    · rw [k]; exact s3 y m x List.mem_cons_self
    · exact s3 y m z (List.mem_cons_of_mem _ k)
  · simp [countBoosted, List.filter_append, List.filter_cons, h3]; omega
  · rcases List.mem_append.1 m with m | m
    · exact Or.inl (List.mem_append_left _ m)
    · rcases List.mem_cons.1 m with m | m
      · exact Or.inr ⟨x, by simp, h3, h4, m⟩
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ m))
theorem rb (i : Nat) (l : List BlkdReader) : ∀ x r, removeBlkd i l = some (x, r) → r.Sublist l ∧ x ∈ l ∧ countBoosted l = countBoosted r + if x.boosted then 1 else 0 := by
  induction l with
  | nil => intro x r h; cases h
  | cons a t ih =>
    intro x r h; simp only [removeBlkd] at h; split at h
    · cases h; exact ⟨List.sublist_cons_self _ _, List.mem_cons_self, by simp only [countBoosted, List.filter_cons]; split <;> simp⟩
    · split at h
      · cases h
      · rename_i y q e; cases h; obtain ⟨i1, i2, i3⟩ := ih _ _ e
        exact ⟨i1.cons_cons a, List.mem_cons_of_mem _ i2, by simp only [countBoosted, List.filter_cons] at i3 ⊢; cases a.boosted <;> simp at i3 ⊢ <;> omega⟩
def E (s : RcuBoostState) (r : BlkdReader) : Prop := r.basePrio ≤ r.effPrio ∧ (r.basePrio ≤ s.boostCeiling → r.effPrio ≤ s.boostCeiling) ∧ (s.gpActive = true → r.gpEpoch = s.gpSeq ∨ r.gpEpoch = s.gpSeq + 1) ∧ (s.gpActive = false → r.gpEpoch = s.gpSeq + 1 ∧ r.boosted = false) ∧ (r.boosted = true → s.gpActive = true ∧ r.gpEpoch = s.gpSeq ∧ r.effPrio = Nat.max r.basePrio s.boostCeiling) ∧ (r.boosted = false → r.effPrio = r.basePrio)
theorem ini (c : Nat) : ValidRcuBoost (initRcuBoost c) := ⟨trivial, trivial, trivial, rfl, fun x m => (by cases m)⟩
theorem step_ok (s : RcuBoostState) (o : RcuBoostOp) (h : ValidRcuBoost s) : ValidRcuBoost (stepRcuBoost s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h; have h5 : ∀ r ∈ s.blkdTasks, E s r := h5
  cases o with
  | preemptReader i p =>
    simp only [stepRcuBoost]; split
    · exact h
    · rename_i z; refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), (so _).2 (List.pairwise_append.2 ⟨(so _).1 h2, by simp, fun x m y k => ?_⟩), (bo _).2 (List.pairwise_append.2 ⟨(bo _).1 h3, by simp, fun x m y k => ?_⟩), ?_, fun x m => ?_⟩
      · rw [List.mem_singleton.1 k]; obtain ⟨-, -, e3, e4, -⟩ := h5 x m; (try dsimp only)
        cases a : s.gpActive with
        | true => have := e3 a; omega
        | false => have := (e4 a).1; omega
      · rw [List.mem_singleton.1 k]; exact fun _ => rfl
      · (try dsimp only); rw [h4]; simp [countBoosted, List.filter_append]
      · rcases List.mem_append.1 m with m | m
        · exact h5 x m
        · rw [List.mem_singleton.1 m]; exact ⟨Nat.le_refl _, id, fun _ => Or.inr rfl, fun _ => ⟨rfl, rfl⟩, fun k => (by cases k), fun _ => rfl⟩
  | startGp =>
    simp only [stepRcuBoost]; split
    · exact h
    · rename_i z; have z : s.gpActive = false := by simpa using z
      refine ⟨h1, h2, h3, h4, fun x m => ?_⟩; obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h5 x m; have e4 := e4 z
      exact ⟨e1, e2, fun _ => Or.inl e4.1, fun k => (by cases k), fun k => (by rw [e4.2] at k; cases k), e6⟩
  | rcuBoostStep =>
    simp only [stepRcuBoost]; split
    · exact h
    · rename_i z; have z : s.gpActive = true := by simpa using z
      split
      · exact h
      · rename_i r e; obtain ⟨a1, a2, a3, a4, a5⟩ := bs _ _ _ _ e h2 h3
        refine ⟨by (try dsimp only); rw [a1]; exact h1, a2, a3, by (try dsimp only); omega, fun y m => ?_⟩
        rcases a5 y m with q | ⟨x, m, b1, b2, q⟩
        · exact h5 y q
        · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h5 x m; rw [q]
          exact ⟨Nat.le_max_left _ _, fun k => Nat.max_le.2 ⟨k, Nat.le_refl _⟩, e3, fun k => (by rw [z] at k; cases k), fun _ => ⟨z, by have := e3 z; (try dsimp only); omega, rfl⟩, fun k => (by cases k)⟩
  | unlockSpecial i =>
    simp only [stepRcuBoost]; split
    · exact h
    · rename_i x r e; obtain ⟨a1, a2, a3⟩ := rb _ _ _ _ e
      exact ⟨ns _ _ h1 (a1.map _), (so _).2 (((so _).1 h2).sublist a1), (bo _).2 (((bo _).1 h3).sublist a1), by (try dsimp only); omega, fun y m => h5 y (a1.subset m)⟩
  | completeGp =>
    simp only [stepRcuBoost]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at z
      refine ⟨h1, h2, h3, h4, fun x m => ?_⟩; obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h5 x m
      have k : ¬ x.gpEpoch ≤ s.gpSeq := fun k => z.2 (List.any_eq_true.2 ⟨x, m, by simpa using k⟩)
      have b : x.boosted = false := by
        cases b : x.boosted with
        | false => rfl
        | true => have := (e5 b).2.1; omega
      exact ⟨e1, e2, fun k => (by cases k), fun _ => ⟨by have := e3 z.1; (try dsimp only); omega, b⟩, fun k => (by rw [b] at k; cases k), e6⟩
theorem c2 (s : RcuBoostState) (r : List BlkdReader) (h : ValidRcuBoost s) (a : s.gpActive = true) (e : boostFirstEligible s.gpSeq s.boostCeiling s.blkdTasks = some r) : BoostPrefix (stepRcuBoost s .rcuBoostStep).blkdTasks ∧ countBoosted (stepRcuBoost s .rcuBoostStep).blkdTasks = countBoosted s.blkdTasks + 1 := by
  obtain ⟨-, -, a3, a4, -⟩ := bs _ _ _ _ e h.2.1 h.2.2.1; simp only [stepRcuBoost, e, a]; exact ⟨a3, a4⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint so
--nohint BP
--nohint au
--nohint bo
--nohint bf
--nohint bs
--nohint rb
--nohint E
--nohint ini
--nohint c2



theorem run_ok (ops : List RcuBoostOp) : ∀ s, ValidRcuBoost s → ValidRcuBoost (runRcuBoost s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (ceiling : Nat) : ValidRcuBoost (initRcuBoost ceiling) := by
  first | (simp [ValidRcuBoost, initRcuBoost, NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, rejRcu, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]; done) | grind [ValidRcuBoost, initRcuBoost, NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, rejRcu, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq] | (simp [ValidRcuBoost, initRcuBoost, NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, rejRcu, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]; omega)
theorem reach_ok (ceiling : Nat) (ops : List RcuBoostOp) : ValidRcuBoost (runRcuBoost (initRcuBoost ceiling) ops) := run_ok ops _ (init_ok ceiling)
grind_pattern reach_ok => runRcuBoost (initRcuBoost ceiling) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _)
  · (simp_all [NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, initRcuBoost, rejRcu, stepRcuBoost, runRcuBoost, ValidRcuBoost, rcuBoostWitness, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]; done)
  · rename_i h a e; exact (c2 _ _ h a e).1
  · (simp_all [NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, initRcuBoost, rejRcu, stepRcuBoost, runRcuBoost, ValidRcuBoost, rcuBoostWitness, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]; done)
  · rename_i h a e; exact (c2 _ _ h a e).2
  · grind [ValidRcuBoost, stepRcuBoost, NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, rejRcu, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]
  · grind [ValidRcuBoost, stepRcuBoost, NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, rejRcu, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]
  · grind [ValidRcuBoost, stepRcuBoost, NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, rejRcu, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]
  · (simp_all [NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, initRcuBoost, rejRcu, stepRcuBoost, runRcuBoost, ValidRcuBoost, rcuBoostWitness, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]; done)
  · (simp_all [NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, initRcuBoost, rejRcu, stepRcuBoost, runRcuBoost, ValidRcuBoost, rcuBoostWitness, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]; done)
  · (simp_all [NoDupNat, getBlkd, removeBlkd, countBoosted, allUnboosted, BoostPrefix, SortedEpoch, boostFirstEligible, hasGpBlocker, initRcuBoost, rejRcu, stepRcuBoost, runRcuBoost, ValidRcuBoost, rcuBoostWitness, getBlkd_mem, getBlkd_none, getBlkd_isNone, allUnboosted_getBlkd, allUnboosted_mem, allUnboosted_append, NoDupNat_append, NoDupNat_app, allUnboosted_cat, NoDupNat_cat, getBlkd_gs, getBlkd_gn, allUnboosted_gp, SortedEpoch_so, SortedEpoch_st, SortedEpoch_sa, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_tid_ap_id, removeBlkd_xl, removeBlkd_xm, removeBlkd_xu, removeBlkd_xv, NoDupNat_removeBlkd_tid_xp, allUnboosted_removeBlkd_xq, SortedEpoch_removeBlkd_xq, getBlkd_pk, SortedEpoch_tail_sq, SortedEpoch_dropLast_sq]; done)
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
