/-
  AutoPrize (autoprize.org), problem linux-fs-ext4-orphan-recovery-trunc-before-unlink-slot-uniq
  Accepted 2026-12-31, proof id 61236, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findInode_mem (k : Nat) (l : List Ext4Inode) (e : Ext4Inode) (h : findInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_none (k : Nat) (l : List Ext4Inode) (h : findInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_isNone (k : Nat) (l : List Ext4Inode) (h : (findInode k l).isSome = false) : findInode k l = none := by
  induction l <;> first | grind [findInode, Option.isSome] | grind (splits := 20) [findInode, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateInode_len_le (ino : Nat) (fn : Ext4Inode → Ext4Inode) (l : List Ext4Inode) : (updateInode ino fn l).length ≤ l.length := by
  induction l <;> first | grind [updateInode] | grind (splits := 20) [updateInode, Option.isSome]
theorem updateInode_len_eq (ino : Nat) (fn : Ext4Inode → Ext4Inode) (l : List Ext4Inode) : (updateInode ino fn l).length = l.length := by
  induction l <;> first | grind [updateInode] | grind (splits := 20) [updateInode, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findInode_gs (ino : Nat) (l : List Ext4Inode) (x : Ext4Inode) (h : findInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (ino : Nat) (l : List Ext4Inode) (h : findInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem slotInUse_gx (slot : Nat) (l : List Ext4Inode) : slotInUse slot l = true ↔ ∃ x ∈ l, ((x.orphanSlot == some slot)) := by
  induction l <;> first | grind [slotInUse] | grind (splits := 20) [slotInUse, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem slotInUse_app_or (slot : Nat) (l m : List Ext4Inode) : slotInUse slot (l ++ m) = (slotInUse slot l || slotInUse slot m) := by
  induction l <;> first | grind [slotInUse] | grind (splits := 20) [slotInUse, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_ino_ap_id (a : Ext4Inode) (l : List Ext4Inode) (h : NoDupNat (l.map (·.ino))) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupNat ((l ++ [a]).map (·.ino)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateInode_ino_s_hh (ino : Nat) (fn : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (hf_fn : ∀ x, (fn x).ino = x.ino) : ((updateInode ino fn l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updateInode]
  | cons a0 t ih =>
    simp only [updateInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_ino_updateInode_id (ino : Nat) (fn : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (hf_fn : ∀ x, (fn x).ino = x.ino) (h : NoDupNat (l.map (·.ino))) : NoDupNat ((updateInode ino fn l).map (·.ino)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateInode_ino_s_hh ino fn l hf_fn)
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
theorem NoDupNat_Ext4Inode_ino_uq_hh (l : List Ext4Inode) (hn : NoDupNat (l.map (·.ino))) (x y : Ext4Inode) (hx : x ∈ l) (hy : y ∈ l) (e : x.ino = y.ino) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Ext4Inode_ino_ax_hh (l : List Ext4Inode) (a : Ext4Inode) (hn : NoDupNat (l.map (·.ino))) (h : ∀ y ∈ l, y.ino ≠ a.ino) : NoDupNat ((l ++ [a]).map (·.ino)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateInode_yw (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (x : Ext4Inode) (h : x ∈ updateInode ino0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateInode] at h
  | cons a0 t ih => simp only [updateInode] at h; grind
theorem updateInode_yz_hh (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (h : ∀ y ∈ l, y.ino ≠ ino0) : updateInode ino0 fn0 l = l := by
  induction l with
  | nil => simp [updateInode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateInode, *]
theorem updateInode_ino_yk_hh (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : (l.map (·.ino)).Nodup) (x : Ext4Inode) (h : x ∈ updateInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateInode] at h
  | cons a0 t ih => have hz := updateInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateInode] at h; grind
theorem updateInode_findInode_fs (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (hf : ∀ y, (fn0 y).ino = y.ino) : findInode ino0 (updateInode ino0 fn0 l) = (findInode ino0 l).map fn0 := by
  induction l with
  | nil => simp [updateInode, findInode]
  | cons a0 t ih => by_cases c : a0.ino = ino0 <;> simp [updateInode, findInode, c, hf, ih]
theorem updateInode_findInode_fo (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (j : Nat) (hf : ∀ y, (fn0 y).ino = y.ino) (hj : j ≠ ino0) : findInode j (updateInode ino0 fn0 l) = findInode j l := by
  induction l with
  | nil => simp [updateInode, findInode]
  | cons a0 t ih => by_cases c : a0.ino = ino0 <;> by_cases c2 : a0.ino = j <;> first | (simp [updateInode, findInode, c, c2, hf, ih]; done) | (simp [updateInode, findInode, c, c2, hf, ih] <;> simp_all; done) | grind [updateInode, findInode]
theorem updateInode_NoDupNat_yi_hh (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (y : Ext4Inode) (hn : NoDupNat (l.map (·.ino))) (h : y ∈ l) : (y ∈ updateInode ino0 fn0 l ∧ y.ino ≠ ino0) ∨ (fn0 y ∈ updateInode ino0 fn0 l ∧ y.ino = ino0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.ino = ino0
      · exact Or.inr ⟨by simp [updateInode, c], c⟩
      · exact Or.inl ⟨by simp [updateInode, c], c⟩
    · by_cases c : a0.ino = ino0
      · have e : y.ino ≠ ino0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateInode, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateInode, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateInode, c, q.1], q.2⟩
grind_pattern updateInode_NoDupNat_yi_hh => updateInode ino0 fn0 l, y ∈ l
theorem updateInode_NoDupNat_ye_hh (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (e x : Ext4Inode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupNat (l.map (·.ino))) (hm : e ∈ l) (hk : e.ino = ino0) (h : x ∈ updateInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateInode_ino_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_Ext4Inode_ino_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateInode_NoDupNat_ye_hh => x ∈ updateInode ino0 fn0 l, e ∈ l
theorem updateInode_NoDupNat_yk (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupNat (l.map (·.ino))) (x : Ext4Inode) (h : x ∈ updateInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateInode_ino_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findInode_pk_hh (ino0 : Nat) (l : List Ext4Inode) (e : Ext4Inode) (h : findInode ino0 l = some e) : e ∈ l ∧ (e.ino == ino0) := by
  induction l generalizing e with
  | nil => simp [findInode] at h
  | cons a0 t ih => first | grind [findInode] | (simp only [findInode] at h; (repeat' split at h) <;> grind)
grind_pattern findInode_pk_hh => findInode ino0 l, some e
theorem findInode_pk (ino0 : Nat) (l : List Ext4Inode) (e : Ext4Inode) (h : findInode ino0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findInode] at h
  | cons a0 t ih => first | grind [findInode] | (simp only [findInode] at h; (repeat' split at h) <;> grind)
theorem updateInode_mp_hh (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) : updateInode ino0 fn0 l = l.map (fun y => (if y.ino == ino0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateInode, List.map_cons, ih]
theorem updateInode_mp_e_hh (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (x : Ext4Inode) (h : x ∈ updateInode ino0 fn0 l) : ∃ y ∈ l, x = (if y.ino == ino0 then fn0 y else y) := by
  rw [updateInode_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateInode_mp_e_hh => x ∈ updateInode ino0 fn0 l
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
def cn (g : Ext4Inode → Nat) : List Ext4Inode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : Ext4Inode → Nat) (l : List Ext4Inode) (x : Ext4Inode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (h : i ∉ l.map (·.ino)) : updateInode i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateInode]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (p : Ext4Inode) (h : findInode i l = some p) (n : NoDupNat (l.map (·.ino))) (hk : (f p).ino = p.ino) : (p ∈ l ∧ p.ino = i) ∧ (updateInode i f l).map (·.ino) = l.map (·.ino) ∧ (∀ x ∈ updateInode i f l, x = f p ∨ (x ∈ l ∧ x.ino ≠ i)) ∧ (∀ g : Ext4Inode → Nat, cn g (updateInode i f l) + g p = cn g l + g (f p)) ∧ findInode i (updateInode i f l) = some (f p) ∧ f p ∈ updateInode i f l ∧ ∀ y ∈ l, y.ino ≠ i → y ∈ updateInode i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findInode] at h; simp only [updateInode]; split at h
    · rename_i z; cases h; have z' : p.ino = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findInode]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.ino ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findInode]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List Ext4Inode) (h : findInode i l = none) : ∀ r ∈ l, r.ino ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findInode] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List Ext4Inode) (h : findInode i l = none) : i ∉ l.map (·.ino) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem fs (i : Nat) (f : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (p : Ext4Inode) (n : NoDupNat (l.map (·.ino))) (e : findInode i l = some p) (q : (f p).orphanSlot = p.orphanSlot) : (updateInode i f l).filterMap (·.orphanSlot) = l.filterMap (·.orphanSlot) := by
  induction l with
  | nil => cases e
  | cons a t ih => simp only [findInode] at e; simp only [updateInode]; split at e
                   · rename_i z; cases e; rw [if_pos z, uo i f t (by have z : p.ino = i := (by simpa using z); rw [← z]; exact n.1)]; simp only [List.filterMap_cons, q]
                   · rename_i z; rw [if_neg z]; simp only [List.filterMap_cons, ih n.2 e]
theorem fn (i : Nat) (f : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (p : Ext4Inode) (n : NoDupNat (l.map (·.ino))) (e : findInode i l = some p) (q : (f p).orphanSlot = none) : ((updateInode i f l).filterMap (·.orphanSlot)).Sublist (l.filterMap (·.orphanSlot)) := by
  induction l with
  | nil => cases e
  | cons a t ih => simp only [findInode] at e; simp only [updateInode]; split at e
                   · rename_i z; cases e; rw [if_pos z, uo i f t (by have z : p.ino = i := (by simpa using z); rw [← z]; exact n.1)]; simp only [List.filterMap_cons, q]; split
                     · exact List.Sublist.refl _
                     · exact List.sublist_cons_self _ _
                   · rename_i z; rw [if_neg z]; simp only [List.filterMap_cons]; split
                     · exact ih n.2 e
                     · exact (ih n.2 e).cons₂ _
theorem fw (i b : Nat) (f : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (p : Ext4Inode) (n0 : NoDupNat (l.map (·.ino))) (e : findInode i l = some p) (o : p.orphanSlot = none) (q : (f p).orphanSlot = some b) (g : b ∉ l.filterMap (·.orphanSlot)) (n : NoDupNat (l.filterMap (·.orphanSlot))) : NoDupNat ((updateInode i f l).filterMap (·.orphanSlot)) ∧ ∀ x ∈ (updateInode i f l).filterMap (·.orphanSlot), x = b ∨ x ∈ l.filterMap (·.orphanSlot) := by
  induction l with
  | nil => cases e
  | cons a t ih =>
    simp only [findInode] at e; simp only [updateInode]; split at e
    · rename_i z; cases e; rw [if_pos z, uo i f t (by have z : p.ino = i := (by simpa using z); rw [← z]; exact n0.1)]; simp only [List.filterMap_cons, o] at g n; simp only [List.filterMap_cons, q, o]
      exact ⟨⟨g, n⟩, fun x m => List.mem_cons.1 m⟩
    · rename_i z; rw [if_neg z]; rcases r : a.orphanSlot with _ | k
      · simp only [List.filterMap_cons, r] at g n ⊢; exact ih n0.2 e g n
      · simp only [List.filterMap_cons, r, List.mem_cons, not_or] at g n ⊢; obtain ⟨i1, i2⟩ := ih n0.2 e g.2 n.2
        exact ⟨⟨fun m => (i2 k m).elim (fun q => g.1 q.symm) n.1, i1⟩, fun x m => m.elim (fun q => Or.inr (Or.inl q)) fun q => (i2 x q).imp id Or.inr⟩
theorem om (b : Nat) (l : List Ext4Inode) (h : slotInUse b l = false) : b ∉ l.filterMap (·.orphanSlot) := by
  induction l with
  | nil => intro m; cases m
  | cons a t ih =>
    simp only [slotInUse, Bool.or_eq_false_iff] at h; intro m; obtain ⟨x, x1, x2⟩ := List.mem_filterMap.1 m
    rcases List.mem_cons.1 x1 with r | r
    · rw [r] at x2; have k := h.1; rw [x2] at k; simp at k
    · exact ih h.2 (List.mem_filterMap.2 ⟨x, r, x2⟩)
def B (m : Nat) (L : List Nat) (nd : Ext4Inode) : Prop := nd.ino > 0 ∧ (nd.inOrphanList = true ↔ nd.ino ∈ L) ∧ (nd.inOrphanList = true ↔ nd.orphanSlot.isSome = true) ∧ (∀ sl, nd.orphanSlot = some sl → sl < m) ∧ (nd.unlinked = true → nd.iSize = 0 ∧ nd.diskBlocks = 0 ∧ nd.nlink = 0 ∧ nd.inOrphanList = false ∧ nd.orphanSlot = none)
def K (s : Ext4OrphanState) : Prop := ValidOrphan s ∧ ∀ i ∈ s.orphanList, i ∈ s.inodes.map (·.ino)
theorem up (s : Ext4OrphanState) (h : K s) (i : Nat) (p : Ext4Inode) (e : findInode i s.inodes = some p) (f : Ext4Inode → Ext4Inode) (hk : (f p).ino = p.ino) (L : List Nat) (n1 : NoDupNat L) (n2 : NoDupNat ((updateInode i f s.inodes).filterMap (·.orphanSlot))) (v : B s.maxSlots L (f p)) (g : ∀ x, x ≠ i → (x ∈ L ↔ x ∈ s.orphanList)) (r : Bool) (a b c : Nat) : K ⟨s.maxSlots, updateInode i f s.inodes, L, r, a, b, c⟩ := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hL⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, -⟩ := ku i f _ p e h1 hk
  refine ⟨⟨by (try dsimp only); rw [a2]; exact h1, n1, n2, fun x m => ?_⟩, fun x m => ?_⟩
  · rcases a3 x m with q | q
    · rw [q]; exact v
    · obtain ⟨b1, b2, b3⟩ := h4 x q.1; exact ⟨b1, b2.trans (g _ q.2).symm, b3⟩
  · (try dsimp only); rw [a2]; by_cases z : x = i
    · rw [z]; exact List.mem_map.2 ⟨p, a1, a0⟩
    · exact hL x ((g x z).1 m)
theorem sk (s : Ext4OrphanState) (o : OrphanOp) (hh : K s) : K (stepOrphan s o) := by
  have ⟨h, hL⟩ := hh; have ⟨h1, h2, h3, h4⟩ := h
  have W : ∀ i p, findInode i s.inodes = some p → B s.maxSlots s.orphanList p ∧ p.ino = i := fun i p e => by have k := (ku i id _ p e h1 rfl).1; exact ⟨h4 p k.1, k.2⟩
  cases o with
  | createInode i a b c =>
    simp only [stepOrphan]; split
    · exact hh
    · rename_i z; simp only [Bool.or_eq_true, not_or] at z; have g := gk _ _ (oi _ (Bool.eq_false_iff.2 z.2)); have y : i ≠ 0 := by simpa using z.1.2
      refine ⟨⟨⟨g, h1⟩, h2, by (try dsimp only); rw [List.filterMap_cons]; exact h3, fun x m => ?_⟩, fun x m => List.mem_cons_of_mem _ (hL x m)⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; exact ⟨Nat.pos_of_ne_zero y, ⟨fun k => (by cases k), fun k => absurd (hL i k) g⟩, ⟨fun k => (by cases k), fun k => (by cases k)⟩, fun sl k => (by cases k), fun k => (by cases k)⟩
      · exact h4 x m
  | orphanAdd i r sl =>
    simp only [stepOrphan]; split
    · exact hh
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z; split
      · exact hh
      · rename_i p e; obtain ⟨⟨b1, b2, b3, b4, b5⟩, a0⟩ := W i p e; split
        · exact hh
        · rename_i y; simp only [Bool.or_eq_true, not_or] at y; have u : p.orphanSlot = none := oi _ (Bool.eq_false_iff.2 fun k => y.1 (b3.2 k))
          exact up s hh i p e _ (by rfl) (i :: s.orphanList) ⟨fun m => y.1 (b2.2 (by rw [a0]; exact m)), h2⟩ (fw i sl _ _ p h1 e u (by rfl) (om _ _ (Bool.eq_false_iff.2 z.2)) h3).1 ⟨b1, ⟨fun _ => by (try dsimp only); rw [a0]; exact List.mem_cons_self, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, fun t k => (by cases k; omega), fun k => absurd k y.2⟩ (fun x n => ⟨fun m => (List.mem_cons.1 m).resolve_left n, List.mem_cons_of_mem _⟩) _ _ _ _
  | orphanDel i =>
    simp only [stepOrphan]; split
    · exact hh
    · split
      · exact hh
      · rename_i p e; obtain ⟨⟨b1, b2, b3, b4, b5⟩, a0⟩ := W i p e; split
        · exact hh
        · rename_i y; have y : p.inOrphanList = true := by simpa using y
          exact up s hh i p e _ (by rfl) _ (ns _ _ h2 List.filter_sublist) (ns _ _ h3 (fn i _ _ p h1 e (by rfl))) ⟨b1, ⟨fun k => (by cases k), fun k => by have := (List.mem_filter.1 k).2; simp [a0] at this⟩, ⟨fun k => (by cases k), fun k => (by cases k)⟩, fun t k => (by cases k), fun k => by have := (b5 k).2.2.2.1; rw [y] at this; cases this⟩ (fun x n => ⟨fun m => (List.mem_filter.1 m).1, fun m => List.mem_filter.2 ⟨m, by simpa using n⟩⟩) _ _ _ _
  | crashAndStartRecovery =>
    simp only [stepOrphan]; split <;> exact hh
  | finishRecovery =>
    simp only [stepOrphan]; split <;> exact hh
  | recoverStep =>
    simp only [stepOrphan]; split
    · exact hh
    · split
      · exact hh
      · rename_i i t hs; have h2 := h2; have hL := hL; rw [hs] at h2 hL
        have G : ∀ x, x ≠ i → (x ∈ t ↔ x ∈ s.orphanList) := fun x n => by rw [hs]; exact ⟨List.mem_cons_of_mem _, fun m => (List.mem_cons.1 m).resolve_left n⟩
        split
        · rename_i e; refine ⟨⟨h1, h2.2, h3, fun x m => ?_⟩, fun x m => hL x (List.mem_cons_of_mem _ m)⟩
          obtain ⟨b1, b2, b3⟩ := h4 x m; exact ⟨b1, b2.trans (G _ (gn _ _ e x m)).symm, b3⟩
        · rename_i p e; obtain ⟨⟨b1, b2, b3, b4, b5⟩, a0⟩ := W i p e
          have y : p.inOrphanList = true := b2.2 (by rw [a0, hs]; exact List.mem_cons_self)
          have y2 : p.unlinked = true → False := fun k => by have := (b5 k).2.2.2.1; rw [y] at this; cases this
          split
          · split
            · have := up s hh i p e (fun x => { x with iSize := 0, diskBlocks := 0, truncated := true }) rfl s.orphanList (by rw [hs]; exact h2) (by rw [fs i _ _ p h1 e rfl]; exact h3) ⟨b1, b2, b3, b4, fun k => (y2 k).elim⟩ (fun _ _ => Iff.rfl) s.recoveryPhase (s.truncatedCount + 1) s.unlinkedCount s.rejectCount
              first | exact this | (rw [hs] at this; exact this)
            · exact up s hh i p e _ (by rfl) t h2.2 (ns _ _ h3 (fn i _ _ p h1 e (by rfl))) ⟨b1, ⟨fun k => (by cases k), fun k => absurd (by rw [← a0]; exact k) h2.1⟩, ⟨fun k => (by cases k), fun k => (by cases k)⟩, fun t k => (by cases k), fun k => (y2 k).elim⟩ G _ _ _ _
          · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at z
            exact up s hh i p e _ (by rfl) t h2.2 (ns _ _ h3 (fn i _ _ p h1 e (by rfl))) ⟨b1, ⟨fun k => (by cases k), fun k => absurd (by rw [← a0]; exact k) h2.1⟩, ⟨fun k => (by cases k), fun k => (by cases k)⟩, fun t k => (by cases k), fun k => ⟨by (try dsimp only); omega, by (try dsimp only); omega, by simpa using k, rfl, rfl⟩⟩ G _ _ _ _
theorem V (l : List OrphanOp) (s : Ext4OrphanState) (h : K s) : ValidOrphan (runOrphan s l) := by
  induction l generalizing s with
  | nil => exact h.1
  | cons o r ih => exact ih _ (sk s o h)
--nostep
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
--nohint fs
--nohint fn
--nohint fw
--nohint om
--nohint B
--nohint K
--nohint up
--nohint sk
--nohint V



theorem run_ok (ops : List OrphanOp) (s : Ext4OrphanState) (h : ValidOrphan s) (hf : False) : ValidOrphan (runOrphan s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact V _ _ ⟨⟨trivial, trivial, trivial, fun x m => (by cases m)⟩, fun x m => (by cases m)⟩
  · grind [ValidOrphan, stepOrphan, NoDupNat, findInode, updateInode, slotInUse, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidOrphan, stepOrphan, NoDupNat, findInode, updateInode, slotInUse, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidOrphan, stepOrphan, NoDupNat, findInode, updateInode, slotInUse, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · (simp_all [NoDupNat, findInode, updateInode, slotInUse, initOrphan, stepOrphan, runOrphan, ValidOrphan, orphanWitness, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · grind [ValidOrphan, stepOrphan, NoDupNat, findInode, updateInode, slotInUse, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · (simp_all [NoDupNat, findInode, updateInode, slotInUse, initOrphan, stepOrphan, runOrphan, ValidOrphan, orphanWitness, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, slotInUse, initOrphan, stepOrphan, runOrphan, ValidOrphan, orphanWitness, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, slotInUse, initOrphan, stepOrphan, runOrphan, ValidOrphan, orphanWitness, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, slotInUse, initOrphan, stepOrphan, runOrphan, ValidOrphan, orphanWitness, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, slotInUse, initOrphan, stepOrphan, runOrphan, ValidOrphan, orphanWitness, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidOrphan, stepOrphan, Option.isSome, NoDupNat, findInode, updateInode, slotInUse, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk] <;> grind [NoDupNat, findInode, updateInode, slotInUse, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, slotInUse_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, slotInUse_app_or, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
