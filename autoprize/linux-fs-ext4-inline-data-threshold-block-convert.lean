/-
  AutoPrize (autoprize.org), problem linux-fs-ext4-inline-data-threshold-block-convert
  Accepted 2026-12-31, proof id 61230, first solver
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
theorem sumConverted_findInode_le (k : Nat) (l : List Ext4Inode) (e : Ext4Inode) (h : findInode k l = some e) : (e.convertedCount) ≤ sumConverted l := by
  induction l <;> first | grind [findInode, sumConverted] | grind (splits := 20) [findInode, sumConverted, Option.isSome]
theorem sumConverted_append (l m : List Ext4Inode) : sumConverted (l ++ m) = sumConverted l + sumConverted m := by
  induction l <;> first | grind [sumConverted] | grind (splits := 20) [sumConverted, Option.isSome]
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
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumConverted_app_add  (l m : List Ext4Inode) : sumConverted  (l ++ m) = sumConverted  l + sumConverted  m := by
  induction l <;> first | grind [sumConverted] | grind (splits := 20) [sumConverted, Option.isSome]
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
theorem sumConverted_findInode_fle  (k0 : Nat) (l0 : List Ext4Inode) (e0 : Ext4Inode) (h : findInode k0 l0 = some e0) : e0.convertedCount ≤ sumConverted l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [sumConverted]; omega
    · have := ih h; simp only [sumConverted]; omega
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
theorem sumConverted_updateInode_ym_hh  (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (e : Ext4Inode) (hn : (l.map (·.ino)).Nodup) (hm : e ∈ l) (hk : e.ino = ino0) : sumConverted  (updateInode ino0 fn0 l) + sumConverted  [e] = sumConverted  l + sumConverted  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateInode, sumConverted, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ino = ino0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateInode, sumConverted, c] at *; omega
theorem sumConverted_updateInode_NoDupNat_yp_hh  (ino0 : Nat) (fn0 : Ext4Inode → Ext4Inode) (l : List Ext4Inode) (e : Ext4Inode) (hn : NoDupNat (l.map (·.ino))) (hm : e ∈ l) (hk : e.ino = ino0) : sumConverted  (updateInode ino0 fn0 l) + sumConverted  [e] = sumConverted  l + sumConverted  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumConverted_updateInode_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumConverted_updateInode_NoDupNat_yp_hh => sumConverted  (updateInode ino0 fn0 l), e ∈ l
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
theorem sumConverted_ml_hh  (l : List Ext4Inode) (e : Ext4Inode) (h : e ∈ l) : sumConverted  [e] ≤ sumConverted  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumConverted]; omega
                    · have := ih g; simp only [sumConverted] at *; omega
grind_pattern sumConverted_ml_hh => sumConverted  l, e ∈ l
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
theorem mf (l : List Ext4Inode) (h : NoDupNat (l.map (·.ino))) (d : Ext4Inode) (m : d ∈ l) : findInode d.ino l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [findInode]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem ini (n : Nat) (l : List Nat) (h : n > 0) (g : NoDupNat l) : ValidExt4Inline (initExt4Inline n l) := by
  refine ⟨h, ?_, ?_, fun x m => ?_⟩
  · have : (initExt4Inline n l).inodes.map (·.ino) = l := by simp only [initExt4Inline]; rw [List.map_map]; exact List.map_id l
    rw [this]; exact g
  · simp only [initExt4Inline]; clear g; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, sumConverted, ← ih]
  · obtain ⟨y, -, q⟩ := List.mem_map.1 m; rw [← q]; exact ⟨rfl, fun _ => ⟨Nat.zero_le _, rfl, rfl, rfl⟩, fun k => (by cases k)⟩
def Q (j : Nat) (s : Ext4InlineState) : Prop := NoDupNat (s.inodes.map (·.ino)) ∧ ∃ i, findInode j s.inodes = some i ∧ i.inlineFlag = false
theorem pr (l : List Ext4Inode) (j k : Nat) (p : Ext4Inode) (f : Ext4Inode → Ext4Inode) (n : NoDupNat (l.map (·.ino))) (h : ∃ i, findInode j l = some i ∧ i.inlineFlag = false) (e : findInode k l = some p) (hk : (f p).ino = p.ino) (g : p.inlineFlag = false → (f p).inlineFlag = false) : NoDupNat ((updateInode k f l).map (·.ino)) ∧ ∃ i, findInode j (updateInode k f l) = some i ∧ i.inlineFlag = false := by
  obtain ⟨i, i1, i2⟩ := h; obtain ⟨-, a2, -, -, a5, -, a7⟩ := ku k f l p e n hk; have n' : NoDupNat ((updateInode k f l).map (·.ino)) := by rw [a2]; exact n
  refine ⟨n', ?_⟩; by_cases z : j = k
  · rw [z] at i1 ⊢; rw [e] at i1; cases i1; exact ⟨_, a5, g i2⟩
  · have b := (ku j id l i i1 n rfl).1; have := mf _ n' i (a7 i b.1 (by rw [b.2]; exact z)); rw [b.2] at this; exact ⟨i, this, i2⟩
theorem qs (j : Nat) (s : Ext4InlineState) (o : Ext4InlineOp) (h : Q j s) : Q j (stepExt4Inline s o) := by
  cases o with
  | appendBytes k d =>
    simp only [stepExt4Inline]; split
    · exact h
    · rename_i p e; split
      · rename_i z; split
        · exact pr _ _ _ p _ h.1 h.2 e (by rfl) (fun q => q)
        · exact pr _ _ _ p _ h.1 h.2 e (by rfl) (fun _ => rfl)
      · exact pr _ _ _ p _ h.1 h.2 e (by rfl) (fun q => q)
  | convertToBlock k =>
    simp only [stepExt4Inline]; split
    · exact h
    · rename_i p e; split
      · exact h
      · exact pr _ _ _ p _ h.1 h.2 e (by rfl) (fun _ => rfl)
  | truncateTo k d =>
    simp only [stepExt4Inline]; split
    · exact h
    · rename_i p e; split
      · exact h
      · split
        · exact pr _ _ _ p _ h.1 h.2 e (by rfl) (fun q => q)
        · exact pr _ _ _ p _ h.1 h.2 e (by rfl) (fun q => q)
theorem qr (j : Nat) (l : List Ext4InlineOp) (s : Ext4InlineState) (h : Q j s) : Q j (runExt4Inline s l) := by
  induction l generalizing s with
  | nil => exact h
  | cons o r ih => exact ih _ (qs j s o h)
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint mf
--nohint ini
--nohint Q
--nohint pr
--nohint qs
--nohint qr


set_option maxHeartbeats 0 in
theorem step_ok (s : Ext4InlineState) (op : Ext4InlineOp) (h : ValidExt4Inline s) : ValidExt4Inline (stepExt4Inline s op) := by
  simp only [ValidExt4Inline] at h
  cases op <;> (try simp only [stepExt4Inline]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidExt4Inline]); (repeat' apply And.intro)))
  · omega
  · grind [NoDupNat, findInode, updateInode, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [findInode, updateInode, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, sumConverted_app_add, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · grind [findInode, updateInode, logicalData, findInode_mem, findInode_none, findInode_isNone, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · omega
  · grind [NoDupNat, findInode, updateInode, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [findInode, updateInode, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, sumConverted_app_add, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · grind [findInode, updateInode, logicalData, findInode_mem, findInode_none, findInode_isNone, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · omega
  · grind [NoDupNat, findInode, updateInode, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [findInode, updateInode, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, sumConverted_app_add, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · grind [findInode, updateInode, logicalData, findInode_mem, findInode_none, findInode_isNone, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · omega
  · grind [NoDupNat, findInode, updateInode, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [findInode, updateInode, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, sumConverted_app_add, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · grind [findInode, updateInode, logicalData, findInode_mem, findInode_none, findInode_isNone, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · omega
  · grind [NoDupNat, findInode, updateInode, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [findInode, updateInode, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, sumConverted_app_add, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · grind [findInode, updateInode, logicalData, findInode_mem, findInode_none, findInode_isNone, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · omega
  · grind [NoDupNat, findInode, updateInode, findInode_mem, findInode_none, findInode_isNone, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [findInode, updateInode, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, sumConverted_app_add, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
  · grind [findInode, updateInode, logicalData, findInode_mem, findInode_none, findInode_isNone, updateInode_len_le, updateInode_len_eq, findInode_gs, findInode_gn, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, findInode_pk]
theorem run_ok (ops : List Ext4InlineOp) : ∀ s, ValidExt4Inline s → ValidExt4Inline (runExt4Inline s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b; exact run_ok _ _ (ini _ _ a b)
  · grind [ValidExt4Inline, stepExt4Inline, NoDupNat, findInode, updateInode, logicalData, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumConverted_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidExt4Inline, stepExt4Inline, NoDupNat, findInode, updateInode, logicalData, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumConverted_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · (simp_all [NoDupNat, findInode, updateInode, logicalData, sumConverted, initExt4Inline, stepExt4Inline, runExt4Inline, ValidExt4Inline, ext4InlineWitness, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumConverted_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, logicalData, sumConverted, initExt4Inline, stepExt4Inline, runExt4Inline, ValidExt4Inline, ext4InlineWitness, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumConverted_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · grind [ValidExt4Inline, stepExt4Inline, NoDupNat, findInode, updateInode, logicalData, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumConverted_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidExt4Inline, stepExt4Inline, NoDupNat, findInode, updateInode, logicalData, sumConverted, findInode_mem, findInode_none, findInode_isNone, sumConverted_findInode_le, sumConverted_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumConverted_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumConverted_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · rename_i h e q; exact (qr _ _ _ ⟨h.2.1, _, e, q⟩).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
