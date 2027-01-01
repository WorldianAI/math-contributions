/-
  AutoPrize (autoprize.org), problem linux-fs-squashfs-cache-lru-pin-refcount-pending-dedup
  Accepted 2026-12-31, proof id 61270, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateSlot_len_le (sid : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) : (updateSlot sid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateSlot] | grind (splits := 20) [updateSlot, Option.isSome]
theorem updateSlot_len_eq (sid : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) : (updateSlot sid fn l).length = l.length := by
  induction l <;> first | grind [updateSlot] | grind (splits := 20) [updateSlot, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findByBlk_gs (blk : Nat) (l : List CacheEntry) (x : CacheEntry) (h : findByBlk blk l = some x) : x ∈ l ∧ (x.blockAddr == some blk) := by
  induction l <;> first | grind [findByBlk] | grind (splits := 20) [findByBlk, Option.isSome]
theorem findByBlk_gn (blk : Nat) (l : List CacheEntry) (h : findByBlk blk l = none) : ∀ x ∈ l, ¬(x.blockAddr == some blk) := by
  induction l <;> first | grind [findByBlk] | grind (splits := 20) [findByBlk, Option.isSome]
theorem pickUnused_gs  (l : List CacheEntry) (x : CacheEntry) (h : pickUnused  l = some x) : x ∈ l ∧ (x.blockAddr.isNone && x.refcount == 0) := by
  induction l <;> first | grind [pickUnused] | grind (splits := 20) [pickUnused, Option.isSome]
theorem pickUnused_gn  (l : List CacheEntry) (h : pickUnused  l = none) : ∀ x ∈ l, ¬(x.blockAddr.isNone && x.refcount == 0) := by
  induction l <;> first | grind [pickUnused] | grind (splits := 20) [pickUnused, Option.isSome]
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
theorem NoDupNat_slotId_ap_id (a : CacheEntry) (l : List CacheEntry) (h : NoDupNat (l.map (·.slotId))) (h2 : ∀ x ∈ l, x.slotId ≠ a.slotId) : NoDupNat ((l ++ [a]).map (·.slotId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSlot_slotId_s_hh (sid : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (hf_fn : ∀ x, (fn x).slotId = x.slotId) : ((updateSlot sid fn l).map (·.slotId)).Sublist (l.map (·.slotId)) := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih =>
    simp only [updateSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_slotId_updateSlot_id (sid : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (hf_fn : ∀ x, (fn x).slotId = x.slotId) (h : NoDupNat (l.map (·.slotId))) : NoDupNat ((updateSlot sid fn l).map (·.slotId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateSlot_slotId_s_hh sid fn l hf_fn)
theorem updateSlot_blockAddr_s_hh (sid : Nat) (fn : CacheEntry → CacheEntry) (l : List CacheEntry) (hf_fn : ∀ x, (fn x).blockAddr = x.blockAddr) : ((updateSlot sid fn l).map (·.blockAddr)).Sublist (l.map (·.blockAddr)) := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih =>
    simp only [updateSlot, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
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
theorem NoDupNat_CacheEntry_slotId_uq_hh (l : List CacheEntry) (hn : NoDupNat (l.map (·.slotId))) (x y : CacheEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.slotId = y.slotId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_CacheEntry_slotId_ax_hh (l : List CacheEntry) (a : CacheEntry) (hn : NoDupNat (l.map (·.slotId))) (h : ∀ y ∈ l, y.slotId ≠ a.slotId) : NoDupNat ((l ++ [a]).map (·.slotId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateSlot_yw (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) (x : CacheEntry) (h : x ∈ updateSlot sid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSlot] at h
  | cons a0 t ih => simp only [updateSlot] at h; grind
theorem updateSlot_yz_hh (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) (h : ∀ y ∈ l, y.slotId ≠ sid0) : updateSlot sid0 fn0 l = l := by
  induction l with
  | nil => simp [updateSlot]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateSlot, *]
theorem updateSlot_slotId_yk_hh (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : (l.map (·.slotId)).Nodup) (x : CacheEntry) (h : x ∈ updateSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateSlot] at h
  | cons a0 t ih => have hz := updateSlot_yz_hh sid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateSlot] at h; grind
theorem updateSlot_NoDupNat_yi_hh (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) (y : CacheEntry) (hn : NoDupNat (l.map (·.slotId))) (h : y ∈ l) : (y ∈ updateSlot sid0 fn0 l ∧ y.slotId ≠ sid0) ∨ (fn0 y ∈ updateSlot sid0 fn0 l ∧ y.slotId = sid0) := by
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
theorem updateSlot_NoDupNat_ye_hh (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) (e x : CacheEntry) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : NoDupNat (l.map (·.slotId))) (hm : e ∈ l) (hk : e.slotId = sid0) (h : x ∈ updateSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateSlot_slotId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_CacheEntry_slotId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateSlot_NoDupNat_ye_hh => x ∈ updateSlot sid0 fn0 l, e ∈ l
theorem updateSlot_NoDupNat_yk (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) (hf : ∀ y, (fn0 y).slotId = y.slotId) (hn : NoDupNat (l.map (·.slotId))) (x : CacheEntry) (h : x ∈ updateSlot sid0 fn0 l) : (x ∈ l ∧ x.slotId ≠ sid0) ∨ ∃ y ∈ l, y.slotId = sid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateSlot_slotId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findByBlk_pk_hh (blk0 : Nat) (l : List CacheEntry) (e : CacheEntry) (h : findByBlk blk0 l = some e) : e ∈ l ∧ (e.blockAddr == some blk0) := by
  induction l generalizing e with
  | nil => simp [findByBlk] at h
  | cons a0 t ih => first | grind [findByBlk] | (simp only [findByBlk] at h; (repeat' split at h) <;> grind)
grind_pattern findByBlk_pk_hh => findByBlk blk0 l, some e
theorem findByBlk_pk (blk0 : Nat) (l : List CacheEntry) (e : CacheEntry) (h : findByBlk blk0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findByBlk] at h
  | cons a0 t ih => first | grind [findByBlk] | (simp only [findByBlk] at h; (repeat' split at h) <;> grind)
theorem pickUnused_pk_hh  (l : List CacheEntry) (e : CacheEntry) (h : pickUnused  l = some e) : e ∈ l ∧ (e.blockAddr.isNone && e.refcount == 0) := by
  induction l generalizing e with
  | nil => simp [pickUnused] at h
  | cons a0 t ih => first | grind [pickUnused] | (simp only [pickUnused] at h; (repeat' split at h) <;> grind)
grind_pattern pickUnused_pk_hh => pickUnused  l, some e
theorem pickUnused_pk  (l : List CacheEntry) (e : CacheEntry) (h : pickUnused  l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [pickUnused] at h
  | cons a0 t ih => first | grind [pickUnused] | (simp only [pickUnused] at h; (repeat' split at h) <;> grind)
theorem updateSlot_mp_hh (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) : updateSlot sid0 fn0 l = l.map (fun y => (if y.slotId == sid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateSlot, List.map_cons, ih]
theorem updateSlot_mp_e_hh (sid0 : Nat) (fn0 : CacheEntry → CacheEntry) (l : List CacheEntry) (x : CacheEntry) (h : x ∈ updateSlot sid0 fn0 l) : ∃ y ∈ l, x = (if y.slotId == sid0 then fn0 y else y) := by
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
def gP (i : Nat) : List CacheEntry → Option CacheEntry | [] => none | a :: t => if a.slotId == i then some a else gP i t
def cn (g : CacheEntry → Nat) : List CacheEntry → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : CacheEntry → Nat) (l : List CacheEntry) (x : CacheEntry) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (h : i ∉ l.map (·.slotId)) : updateSlot i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateSlot]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (p : CacheEntry) (h : gP i l = some p) (n : NoDupNat (l.map (·.slotId))) (hk : (f p).slotId = p.slotId) : (p ∈ l ∧ p.slotId = i) ∧ (updateSlot i f l).map (·.slotId) = l.map (·.slotId) ∧ (∀ x ∈ updateSlot i f l, x = f p ∨ (x ∈ l ∧ x.slotId ≠ i)) ∧ (∀ g : CacheEntry → Nat, cn g (updateSlot i f l) + g p = cn g l + g (f p)) ∧ gP i (updateSlot i f l) = some (f p) ∧ f p ∈ updateSlot i f l ∧ ∀ y ∈ l, y.slotId ≠ i → y ∈ updateSlot i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [gP] at h; simp only [updateSlot]; split at h
    · rename_i z; cases h; have z' : p.slotId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [gP]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.slotId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [gP]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List CacheEntry) (h : NoDupNat (l.map (·.slotId))) (d : CacheEntry) (m : d ∈ l) : gP d.slotId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [gP]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem be (a b : Option Nat) : (a == b) = decide (a = b) := by by_cases h : a = b <;> simp [h]
theorem fb (b : Nat) (l : List CacheEntry) : (∀ e, findByBlk b l = some e → e ∈ l ∧ e.blockAddr = some b) ∧ (findByBlk b l = none → ∀ e ∈ l, e.blockAddr ≠ some b) := by
  induction l with
  | nil => exact ⟨fun e h => (by cases h), fun _ e m => (by cases m)⟩
  | cons a t ih =>
    simp only [findByBlk, be]; split
    · rename_i z; exact ⟨fun e h => (by cases h; exact ⟨List.mem_cons_self, by simpa using z⟩), fun h => (by cases h)⟩
    · rename_i z; refine ⟨fun e h => ⟨List.mem_cons_of_mem _ (ih.1 e h).1, (ih.1 e h).2⟩, fun h e m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; simpa using z
      · exact ih.2 h e m
theorem um (i : Nat) (f : CacheEntry → CacheEntry) (l : List CacheEntry) (x : CacheEntry) (m : x ∈ updateSlot i f l) : x ∈ l ∨ ∃ y ∈ l, x = f y := by
  induction l with
  | nil => cases m
  | cons a t ih => rcases List.mem_cons.1 m with m | m
                   · rw [m]; split
                     · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
                     · exact Or.inl List.mem_cons_self
                   · exact (ih m).imp (List.mem_cons_of_mem _) fun ⟨y, m, q⟩ => ⟨y, List.mem_cons_of_mem _ m, q⟩
theorem n1 (i : Nat) (f : CacheEntry → CacheEntry) (hf : ∀ x, (f x).blockAddr = x.blockAddr) (l : List CacheEntry) (h : NoDupSomeBlk l) : NoDupSomeBlk (updateSlot i f l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    refine ⟨fun b e x m => ?_, ih h.2⟩
    have e : a.blockAddr = some b := by revert e; split <;> intro e
                                        · rw [hf] at e; exact e
                                        · exact e
    rcases um i f t x m with m | ⟨y, m, q⟩
    · exact h.1 b e x m
    · rw [q, hf]; exact h.1 b e y m
theorem n2 (i k : Nat) (f : CacheEntry → CacheEntry) (hf : ∀ x, (f x).blockAddr = some k) (l : List CacheEntry) (n : NoDupNat (l.map (·.slotId))) (h : NoDupSomeBlk l) (g : ∀ x ∈ l, x.blockAddr ≠ some k) : NoDupSomeBlk (updateSlot i f l) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    have g2 := fun x m => g x (List.mem_cons_of_mem a m); simp only [updateSlot]; split
    · rename_i z; have z : a.slotId = i := by simpa using z
      rw [uo i f t (by rw [← z]; exact n.1)]; refine ⟨fun b e x m => ?_, h.2⟩
      rw [hf] at e; cases e; exact g2 x m
    · refine ⟨fun b e x m => ?_, ih n.2 h.2 g2⟩
      rcases um i f t x m with m | ⟨y, m, q⟩
      · exact h.1 b e x m
      · rw [q, hf]; intro r; exact g a List.mem_cons_self (e.trans r.symm)
theorem fu (b : Nat) (f : CacheEntry → CacheEntry) (hf : ∀ x, (f x).blockAddr = x.blockAddr) (l : List CacheEntry) (n : NoDupNat (l.map (·.slotId))) (p : CacheEntry) (h : findByBlk b l = some p) : findByBlk b (updateSlot p.slotId f l) = some (f p) := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findByBlk] at h; simp only [updateSlot]; split at h
    · rename_i z; cases h; rw [if_pos (by simp)]; simp only [findByBlk]; rw [hf, if_pos z]
    · rename_i z; have m := ((fb b t).1 p h).1
      rw [if_neg (by simp only [beq_iff_eq]; intro q; exact n.1 (List.mem_map.2 ⟨p, m, q.symm⟩))]; simp only [findByBlk]; rw [if_neg z]; exact ih n.2 h
theorem pk (l : List CacheEntry) (u : CacheEntry) (h : pickUnused l = some u) : u ∈ l ∧ u.refcount = 0 := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [pickUnused] at h; split at h
                   · rename_i z; cases h; simp at z; exact ⟨List.mem_cons_self, z.2⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem pl (l : List CacheEntry) : ∀ b u, pickLruEvictable.go b l = some u → b = some u ∨ (u ∈ l ∧ u.refcount = 0) := by
  induction l with
  | nil => intro b u h; exact Or.inl h
  | cons a t ih =>
    intro b u h; simp only [pickLruEvictable.go] at h
    have R : pickLruEvictable.go b t = some u → b = some u ∨ (u ∈ a :: t ∧ u.refcount = 0) := fun h => (ih _ _ h).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
    split at h
    · rename_i z; simp at z
      have S : pickLruEvictable.go (some a) t = some u → u ∈ a :: t ∧ u.refcount = 0 := fun h => (ih _ _ h).elim (fun q => (by cases q; exact ⟨List.mem_cons_self, z.1⟩)) fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      split at h
      · exact Or.inr (S h)
      · split at h
        · exact Or.inr (S h)
        · exact R h
    · exact R h
def K (c n : Nat) (E : List CacheEntry) : Prop := c > 0 ∧ E.length = c ∧ NoDupNat (E.map (·.slotId)) ∧ NoDupSomeBlk E ∧ (∀ e ∈ E, e.pending = true → e.refcount > 0 ∧ e.blockAddr.isSome = true) ∧ (∀ e ∈ E, e.blockAddr = none → e.refcount = 0 ∧ e.pending = false) ∧ ∀ e ∈ E, e.lastUsed ≤ n
theorem fin (c n n' : Nat) (E : List CacheEntry) (h : K c n E) (p : CacheEntry) (m : p ∈ E) (f : CacheEntry → CacheEntry) (k : (f p).slotId = p.slotId) (hn : n ≤ n') (d : NoDupSomeBlk (updateSlot p.slotId f E)) (a : (f p).pending = true → (f p).refcount > 0 ∧ (f p).blockAddr.isSome = true) (b : (f p).blockAddr = none → (f p).refcount = 0 ∧ (f p).pending = false) (l : (f p).lastUsed ≤ n') : K c n' (updateSlot p.slotId f E) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; obtain ⟨-, a2, a3, -⟩ := ku p.slotId f _ p (mf _ h3 p m) h3 k
  refine ⟨h1, ?_, by rw [a2]; exact h3, d, fun x m => ?_, fun x m => ?_, fun x m => ?_⟩
  · have := congrArg List.length a2; rw [List.length_map, List.length_map] at this; omega
  · rcases a3 x m with q | q
    · rw [q]; exact a
    · exact h5 x q.1
  · rcases a3 x m with q | q
    · rw [q]; exact b
    · exact h6 x q.1
  · rcases a3 x m with q | q
    · rw [q]; exact l
    · exact Nat.le_trans (h7 x q.1) hn
theorem gi (k : Nat) : ∀ i, (mkEmptyEntries.go i k).length = k ∧ NoDupNat ((mkEmptyEntries.go i k).map (·.slotId)) ∧ NoDupSomeBlk (mkEmptyEntries.go i k) ∧ ∀ e ∈ mkEmptyEntries.go i k, i ≤ e.slotId ∧ e.blockAddr = none ∧ e.refcount = 0 ∧ e.pending = false ∧ e.lastUsed = 0 := by
  induction k with
  | zero => intro i; exact ⟨rfl, trivial, trivial, fun e m => (by cases m)⟩
  | succ k ih =>
    intro i; obtain ⟨i1, i2, i3, i4⟩ := ih (i + 1); simp only [mkEmptyEntries.go]
    refine ⟨congrArg (· + 1) i1, ⟨fun m => ?_, i2⟩, ⟨fun b e => (by cases e), i3⟩, fun e m => ?_⟩
    · obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (i4 x m).1; (try dsimp only at q); omega
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; exact ⟨Nat.le_refl _, rfl, rfl, rfl, rfl⟩
      · obtain ⟨j1, j2⟩ := i4 e m; exact ⟨by omega, j2⟩
theorem ini (c : Nat) (h : c > 0) : ValidSquashCache (initSquashCache c) := by
  obtain ⟨i1, i2, i3, i4⟩ := gi c 0
  exact ⟨h, i1, i2, i3, fun e m q => (by rw [(i4 e m).2.2.2.1] at q; cases q), fun e m _ => ⟨(i4 e m).2.2.1, (i4 e m).2.2.2.1⟩, fun e m => (by rw [(i4 e m).2.2.2.2]; exact Nat.zero_le _)⟩
theorem ms (c n : Nat) (E : List CacheEntry) (h : K c n E) (b : Nat) (g : findByBlk b E = none) (v : CacheEntry) (m : v ∈ E) : K c (n + 1) (updateSlot v.slotId (fun x => { x with blockAddr := some b, refcount := 1, pending := true, lastUsed := n + 1 }) E) :=
  fin c n (n + 1) E h v m _ rfl (Nat.le_succ _) (n2 _ b _ (fun _ => rfl) E h.2.2.1 h.2.2.2.1 ((fb b E).2 g)) (fun _ => ⟨Nat.one_pos, rfl⟩) (fun q => (by cases q)) (Nat.le_refl _)
theorem step_ok (s : CacheState) (o : CacheOp) (hv : ValidSquashCache s) : ValidSquashCache (stepCache s o) := by
  have h : K s.cap s.clock s.entries := hv; have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | cacheGet b =>
    simp only [stepCache]; cases e : findByBlk b s.entries with
    | some p => have w := (fb b _).1 p e
                exact fin _ _ _ _ h p w.1 (fun x => { x with refcount := x.refcount + 1, lastUsed := s.clock + 1 }) rfl (Nat.le_succ _) (by exact n1 _ (fun x => { x with refcount := x.refcount + 1, lastUsed := s.clock + 1 }) (fun _ => rfl) _ h4) (fun q => ⟨Nat.succ_pos _, (h5 p w.1 q).2⟩) (fun q => (by have q : p.blockAddr = none := q; rw [w.2] at q; cases q)) (Nat.le_refl _)
    | none =>
      cases a : pickUnused s.entries with
      | some v => exact ms _ _ _ h b e v (pk _ _ a).1
      | none => cases c : pickLruEvictable s.entries with
        | none => simp only [c]; exact hv
        | some v => simp only [c]; exact ms _ _ _ h b e v ((pl _ _ _ c).elim (fun q => (by cases q)) fun q => q.1)
  | completeRead b =>
    simp only [stepCache]; split
    · rename_i p e; have w := (fb b _).1 p e; split
      · exact fin _ _ _ _ h p w.1 (fun x => { x with pending := false }) rfl (Nat.le_refl _) (by exact n1 _ (fun x => { x with pending := false }) (fun _ => rfl) _ h4) (fun q => (by cases q)) (fun q => (by have q : p.blockAddr = none := q; rw [w.2] at q; cases q)) (h7 p w.1)
      · exact hv
    · exact hv
  | cachePut b =>
    simp only [stepCache]; split
    · rename_i p e; have w := (fb b _).1 p e; split
      · exact hv
      · rename_i z; simp at z
        exact fin _ _ _ _ h p w.1 (fun x => { x with refcount := x.refcount - 1 }) rfl (Nat.le_refl _) (by exact n1 _ (fun x => { x with refcount := x.refcount - 1 }) (fun _ => rfl) _ h4) (fun q => (by have q : p.pending = true := q; rw [z.1] at q; cases q)) (fun q => (by have q : p.blockAddr = none := q; rw [w.2] at q; cases q)) (h7 p w.1)
    · exact hv
theorem c1 (s : CacheState) (e : CacheEntry) (b : Nat) (h : ValidSquashCache s) (m : e ∈ s.entries) (g : e.refcount > 0) : ∃ x ∈ (stepCache s (.cacheGet b)).entries, x.slotId = e.slotId ∧ x.blockAddr = e.blockAddr ∧ x.refcount ≥ e.refcount := by
  have h3 := h.2.2.1
  have M : ∀ v ∈ s.entries, v.refcount = 0 → ∀ f : CacheEntry → CacheEntry, (f v).slotId = v.slotId → e ∈ updateSlot v.slotId f s.entries := fun v mv z f k => by
    refine (ku v.slotId f _ v (mf _ h3 v mv) h3 k).2.2.2.2.2.2 e m fun q => ?_
    have a := mf _ h3 e m; have c := mf _ h3 v mv; rw [q, c] at a; cases a; omega
  simp only [stepCache]; cases w : findByBlk b s.entries with
  | some p =>
    have mp := ((fb b _).1 p w).1; have k := ku p.slotId (fun x => { x with refcount := x.refcount + 1, lastUsed := s.clock + 1 }) _ p (mf _ h3 p mp) h3 rfl
    by_cases q : e.slotId = p.slotId
    · have a := mf _ h3 e m; have c := mf _ h3 p mp; rw [q, c] at a; cases a; exact ⟨_, k.2.2.2.2.2.1, rfl, rfl, Nat.le_succ _⟩
    · exact ⟨e, k.2.2.2.2.2.2 e m q, rfl, rfl, Nat.le_refl _⟩
  | none =>
    cases a : pickUnused s.entries with
    | some v => exact ⟨e, M v (pk _ _ a).1 (pk _ _ a).2 _ rfl, rfl, rfl, Nat.le_refl _⟩
    | none => cases c : pickLruEvictable s.entries with
      | none => simp only [c]; exact ⟨e, m, rfl, rfl, Nat.le_refl _⟩
      | some v => simp only [c]; have q := (pl _ _ _ c).elim (fun q => (by cases q)) id; exact ⟨e, M v q.1 q.2 _ rfl, rfl, rfl, Nat.le_refl _⟩
theorem c6 (s : CacheState) (b : Nat) (g : findByBlk b s.entries = none) (p : ∀ e ∈ s.entries, e.refcount > 0) : stepCache s (.cacheGet b) = { s with allPinnedStalls := s.allPinnedStalls + 1 } := by
  have a : pickUnused s.entries = none := by
    cases a : pickUnused s.entries with
    | none => rfl
    | some v => have q := pk _ _ a; have := p v q.1; omega
  have c : pickLruEvictable s.entries = none := by
    cases c : pickLruEvictable s.entries with
    | none => rfl
    | some v => have q := (pl _ _ _ c).elim (fun q => (by cases q)) id; have := p v q.1; omega
  simp only [stepCache, g, a, c]
theorem c5 (s : CacheState) (b : Nat) (e : CacheEntry) (h : ValidSquashCache s) (g : findByBlk b s.entries = some e) : ∃ x, findByBlk b (stepCache s (.cacheGet b)).entries = some x ∧ x.refcount = e.refcount + 1 := by
  simp only [stepCache, g]; exact ⟨_, fu b (fun x => { x with refcount := x.refcount + 1, lastUsed := s.clock + 1 }) (fun _ => rfl) _ h.2.2.1 e g, rfl⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gP
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint mf
--nohint be
--nohint fb
--nohint um
--nohint n1
--nohint n2
--nohint fu
--nohint pk
--nohint pl
--nohint K
--nohint fin
--nohint gi
--nohint ini
--nohint ms
--nohint c1
--nohint c5



theorem run_ok (ops : List CacheOp) : ∀ s, ValidSquashCache s → ValidSquashCache (runCache s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i h; exact run_ok _ _ (ini _ h)
  · first | (rename_i h m g; exact c1 _ _ _ h m g) | (rename_i h m g q; exact c1 _ _ _ h m g)
  · (simp_all [NoDupNat, mkEmptyEntries, findByBlk, updateSlot, pickUnused, pickLruEvictable, initSquashCache, stepCache, runCache, NoDupSomeBlk, ValidSquashCache, cacheWitness, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findByBlk_gs, findByBlk_gn, pickUnused_gs, pickUnused_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, updateSlot_yw, updateSlot_NoDupNat_yk, findByBlk_pk, pickUnused_pk, c6]; done)
  · (simp_all [NoDupNat, mkEmptyEntries, findByBlk, updateSlot, pickUnused, pickLruEvictable, initSquashCache, stepCache, runCache, NoDupSomeBlk, ValidSquashCache, cacheWitness, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findByBlk_gs, findByBlk_gn, pickUnused_gs, pickUnused_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, updateSlot_yw, updateSlot_NoDupNat_yk, findByBlk_pk, pickUnused_pk, c6]; done)
  · (simp_all [NoDupNat, mkEmptyEntries, findByBlk, updateSlot, pickUnused, pickLruEvictable, initSquashCache, stepCache, runCache, NoDupSomeBlk, ValidSquashCache, cacheWitness, NoDupNat_append, updateSlot_len_le, updateSlot_len_eq, NoDupNat_app, NoDupNat_cat, findByBlk_gs, findByBlk_gn, pickUnused_gs, pickUnused_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_slotId_ap_id, NoDupNat_slotId_updateSlot_id, updateSlot_yw, updateSlot_NoDupNat_yk, findByBlk_pk, pickUnused_pk, c6]; done)
  · rename_i h g q; exact c5 _ _ _ h g
  · rename_i h g p; rw [c6 _ _ g p]
  · rename_i h g p; rw [c6 _ _ g p]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
