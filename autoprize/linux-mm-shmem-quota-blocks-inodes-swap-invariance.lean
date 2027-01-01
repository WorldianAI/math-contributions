/-
  AutoPrize (autoprize.org), problem linux-mm-shmem-quota-blocks-inodes-swap-invariance
  Accepted 2026-12-31, proof id 61202, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findInode_mem (k : Nat) (l : List ShmemInode) (e : ShmemInode) (h : findInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_none (k : Nat) (l : List ShmemInode) (h : findInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_isNone (k : Nat) (l : List ShmemInode) (h : (findInode k l).isSome = false) : findInode k l = none := by
  induction l <;> first | grind [findInode, Option.isSome] | grind (splits := 20) [findInode, Option.isSome, Option.isSome]
theorem sumRam_findInode_le (k : Nat) (l : List ShmemInode) (e : ShmemInode) (h : findInode k l = some e) : (e.ramPages) ≤ sumRam l := by
  induction l <;> first | grind [findInode, sumRam] | grind (splits := 20) [findInode, sumRam, Option.isSome]
theorem sumSwapped_findInode_le (k : Nat) (l : List ShmemInode) (e : ShmemInode) (h : findInode k l = some e) : (e.swappedPages) ≤ sumSwapped l := by
  induction l <;> first | grind [findInode, sumSwapped] | grind (splits := 20) [findInode, sumSwapped, Option.isSome]
theorem sumRam_append (l m : List ShmemInode) : sumRam (l ++ m) = sumRam l + sumRam m := by
  induction l <;> first | grind [sumRam] | grind (splits := 20) [sumRam, Option.isSome]
theorem sumSwapped_append (l m : List ShmemInode) : sumSwapped (l ++ m) = sumSwapped l + sumSwapped m := by
  induction l <;> first | grind [sumSwapped] | grind (splits := 20) [sumSwapped, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateInode_len_le (ino : Nat) (fn : ShmemInode → ShmemInode) (l : List ShmemInode) : (updateInode ino fn l).length ≤ l.length := by
  induction l <;> first | grind [updateInode] | grind (splits := 20) [updateInode, Option.isSome]
theorem updateInode_len_eq (ino : Nat) (fn : ShmemInode → ShmemInode) (l : List ShmemInode) : (updateInode ino fn l).length = l.length := by
  induction l <;> first | grind [updateInode] | grind (splits := 20) [updateInode, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findInode_gs (ino : Nat) (l : List ShmemInode) (x : ShmemInode) (h : findInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (ino : Nat) (l : List ShmemInode) (h : findInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem sumRam_app_add  (l m : List ShmemInode) : sumRam  (l ++ m) = sumRam  l + sumRam  m := by
  induction l <;> first | grind [sumRam] | grind (splits := 20) [sumRam, Option.isSome]
theorem sumSwapped_app_add  (l m : List ShmemInode) : sumSwapped  (l ++ m) = sumSwapped  l + sumSwapped  m := by
  induction l <;> first | grind [sumSwapped] | grind (splits := 20) [sumSwapped, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_ino_ap_id (a : ShmemInode) (l : List ShmemInode) (h : NoDupNat (l.map (·.ino))) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupNat ((l ++ [a]).map (·.ino)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateInode_ino_s_hh (ino : Nat) (fn : ShmemInode → ShmemInode) (l : List ShmemInode) (hf_fn : ∀ x, (fn x).ino = x.ino) : ((updateInode ino fn l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updateInode]
  | cons a0 t ih =>
    simp only [updateInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_ino_updateInode_id (ino : Nat) (fn : ShmemInode → ShmemInode) (l : List ShmemInode) (hf_fn : ∀ x, (fn x).ino = x.ino) (h : NoDupNat (l.map (·.ino))) : NoDupNat ((updateInode ino fn l).map (·.ino)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateInode_ino_s_hh ino fn l hf_fn)
theorem sumRam_findInode_fle  (k0 : Nat) (l0 : List ShmemInode) (e0 : ShmemInode) (h : findInode k0 l0 = some e0) : e0.ramPages ≤ sumRam l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [sumRam]; omega
    · have := ih h; simp only [sumRam]; omega
theorem sumSwapped_findInode_fle  (k0 : Nat) (l0 : List ShmemInode) (e0 : ShmemInode) (h : findInode k0 l0 = some e0) : e0.swappedPages ≤ sumSwapped l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [sumSwapped]; omega
    · have := ih h; simp only [sumSwapped]; omega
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
theorem NoDupNat_ShmemInode_ino_uq_hh (l : List ShmemInode) (hn : NoDupNat (l.map (·.ino))) (x y : ShmemInode) (hx : x ∈ l) (hy : y ∈ l) (e : x.ino = y.ino) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_ShmemInode_ino_ax_hh (l : List ShmemInode) (a : ShmemInode) (hn : NoDupNat (l.map (·.ino))) (h : ∀ y ∈ l, y.ino ≠ a.ino) : NoDupNat ((l ++ [a]).map (·.ino)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateInode_yw (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (x : ShmemInode) (h : x ∈ updateInode ino0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateInode] at h
  | cons a0 t ih => simp only [updateInode] at h; grind
theorem updateInode_yz_hh (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (h : ∀ y ∈ l, y.ino ≠ ino0) : updateInode ino0 fn0 l = l := by
  induction l with
  | nil => simp [updateInode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateInode, *]
theorem updateInode_ino_yk_hh (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : (l.map (·.ino)).Nodup) (x : ShmemInode) (h : x ∈ updateInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateInode] at h
  | cons a0 t ih => have hz := updateInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateInode] at h; grind
theorem sumRam_updateInode_ym_hh  (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (e : ShmemInode) (hn : (l.map (·.ino)).Nodup) (hm : e ∈ l) (hk : e.ino = ino0) : sumRam  (updateInode ino0 fn0 l) + sumRam  [e] = sumRam  l + sumRam  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateInode, sumRam, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ino = ino0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateInode, sumRam, c] at *; omega
theorem sumRam_updateInode_NoDupNat_yp_hh  (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (e : ShmemInode) (hn : NoDupNat (l.map (·.ino))) (hm : e ∈ l) (hk : e.ino = ino0) : sumRam  (updateInode ino0 fn0 l) + sumRam  [e] = sumRam  l + sumRam  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumRam_updateInode_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumRam_updateInode_NoDupNat_yp_hh => sumRam  (updateInode ino0 fn0 l), e ∈ l
theorem sumSwapped_updateInode_ym_hh  (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (e : ShmemInode) (hn : (l.map (·.ino)).Nodup) (hm : e ∈ l) (hk : e.ino = ino0) : sumSwapped  (updateInode ino0 fn0 l) + sumSwapped  [e] = sumSwapped  l + sumSwapped  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateInode, sumSwapped, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ino = ino0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateInode, sumSwapped, c] at *; omega
theorem sumSwapped_updateInode_NoDupNat_yp_hh  (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (e : ShmemInode) (hn : NoDupNat (l.map (·.ino))) (hm : e ∈ l) (hk : e.ino = ino0) : sumSwapped  (updateInode ino0 fn0 l) + sumSwapped  [e] = sumSwapped  l + sumSwapped  [fn0 e] := by
  rw [NoDupNat_n_hh] at hn; exact sumSwapped_updateInode_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumSwapped_updateInode_NoDupNat_yp_hh => sumSwapped  (updateInode ino0 fn0 l), e ∈ l
theorem updateInode_findInode_fs (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (hf : ∀ y, (fn0 y).ino = y.ino) : findInode ino0 (updateInode ino0 fn0 l) = (findInode ino0 l).map fn0 := by
  induction l with
  | nil => simp [updateInode, findInode]
  | cons a0 t ih => by_cases c : a0.ino = ino0 <;> simp [updateInode, findInode, c, hf, ih]
theorem updateInode_findInode_fo (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (j : Nat) (hf : ∀ y, (fn0 y).ino = y.ino) (hj : j ≠ ino0) : findInode j (updateInode ino0 fn0 l) = findInode j l := by
  induction l with
  | nil => simp [updateInode, findInode]
  | cons a0 t ih => by_cases c : a0.ino = ino0 <;> by_cases c2 : a0.ino = j <;> first | (simp [updateInode, findInode, c, c2, hf, ih]; done) | (simp [updateInode, findInode, c, c2, hf, ih] <;> simp_all; done) | grind [updateInode, findInode]
theorem updateInode_NoDupNat_yi_hh (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (y : ShmemInode) (hn : NoDupNat (l.map (·.ino))) (h : y ∈ l) : (y ∈ updateInode ino0 fn0 l ∧ y.ino ≠ ino0) ∨ (fn0 y ∈ updateInode ino0 fn0 l ∧ y.ino = ino0) := by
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
theorem updateInode_NoDupNat_ye_hh (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (e x : ShmemInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupNat (l.map (·.ino))) (hm : e ∈ l) (hk : e.ino = ino0) (h : x ∈ updateInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateInode_ino_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_ShmemInode_ino_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateInode_NoDupNat_ye_hh => x ∈ updateInode ino0 fn0 l, e ∈ l
theorem updateInode_NoDupNat_yk (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupNat (l.map (·.ino))) (x : ShmemInode) (h : x ∈ updateInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateInode_ino_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findInode_pk_hh (ino0 : Nat) (l : List ShmemInode) (e : ShmemInode) (h : findInode ino0 l = some e) : e ∈ l ∧ (e.ino == ino0) := by
  induction l generalizing e with
  | nil => simp [findInode] at h
  | cons a0 t ih => first | grind [findInode] | (simp only [findInode] at h; (repeat' split at h) <;> grind)
grind_pattern findInode_pk_hh => findInode ino0 l, some e
theorem findInode_pk (ino0 : Nat) (l : List ShmemInode) (e : ShmemInode) (h : findInode ino0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findInode] at h
  | cons a0 t ih => first | grind [findInode] | (simp only [findInode] at h; (repeat' split at h) <;> grind)
theorem sumRam_ml_hh  (l : List ShmemInode) (e : ShmemInode) (h : e ∈ l) : sumRam  [e] ≤ sumRam  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRam]; omega
                    · have := ih g; simp only [sumRam] at *; omega
grind_pattern sumRam_ml_hh => sumRam  l, e ∈ l
theorem sumSwapped_ml_hh  (l : List ShmemInode) (e : ShmemInode) (h : e ∈ l) : sumSwapped  [e] ≤ sumSwapped  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumSwapped]; omega
                    · have := ih g; simp only [sumSwapped] at *; omega
grind_pattern sumSwapped_ml_hh => sumSwapped  l, e ∈ l
theorem updateInode_mp_hh (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) : updateInode ino0 fn0 l = l.map (fun y => (if y.ino == ino0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateInode, List.map_cons, ih]
theorem updateInode_mp_e_hh (ino0 : Nat) (fn0 : ShmemInode → ShmemInode) (l : List ShmemInode) (x : ShmemInode) (h : x ∈ updateInode ino0 fn0 l) : ∃ y ∈ l, x = (if y.ino == ino0 then fn0 y else y) := by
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
def cn (g : ShmemInode → Nat) : List ShmemInode → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : ShmemInode → Nat) (l : List ShmemInode) (x : ShmemInode) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : ShmemInode → ShmemInode) (l : List ShmemInode) (h : i ∉ l.map (·.ino)) : updateInode i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateInode]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : ShmemInode → ShmemInode) (l : List ShmemInode) (p : ShmemInode) (h : findInode i l = some p) (n : NoDupNat (l.map (·.ino))) (hk : (f p).ino = p.ino) : (p ∈ l ∧ p.ino = i) ∧ (updateInode i f l).map (·.ino) = l.map (·.ino) ∧ (∀ x ∈ updateInode i f l, x = f p ∨ (x ∈ l ∧ x.ino ≠ i)) ∧ (∀ g : ShmemInode → Nat, cn g (updateInode i f l) + g p = cn g l + g (f p)) ∧ findInode i (updateInode i f l) = some (f p) ∧ f p ∈ updateInode i f l ∧ ∀ y ∈ l, y.ino ≠ i → y ∈ updateInode i f l := by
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
theorem gn (i : Nat) (l : List ShmemInode) (h : findInode i l = none) : ∀ r ∈ l, r.ino ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findInode] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List ShmemInode) (h : findInode i l = none) : i ∉ l.map (·.ino) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem s1 (l : List ShmemInode) : sumRam l = cn (fun x => x.ramPages) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumRam, cn, ih]
theorem s2 (l : List ShmemInode) : sumSwapped l = cn (fun x => x.swappedPages) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [sumSwapped, cn, ih]
theorem ff (i : Nat) (l : List ShmemInode) (h : i ∉ l.map (·.ino)) : l.filter (·.ino != i) = l := List.filter_eq_self.2 fun x m => by simp only [bne_iff_ne, ne_eq]; exact fun e => h (List.mem_map.2 ⟨x, m, e⟩)
theorem fr (i : Nat) (l : List ShmemInode) (p : ShmemInode) (e : findInode i l = some p) (h : NoDupNat (l.map (·.ino))) : (l.filter (·.ino != i)).length + 1 = l.length ∧ ∀ g : ShmemInode → Nat, cn g (l.filter (·.ino != i)) + g p = cn g l := by
  induction l with
  | nil => cases e
  | cons a t ih =>
    simp only [findInode] at e; split at e
    · rename_i z; have z : a.ino = i := by simpa using z
      cases e; rw [List.filter_cons, if_neg (by simp [z]), ff i t (by rw [← z]; exact h.1)]; exact ⟨rfl, fun g => by simp only [cn]; omega⟩
    · rename_i z; have z : a.ino ≠ i := by simpa using z
      rw [List.filter_cons, if_pos (by simp [z])]; obtain ⟨a1, a2⟩ := ih e h.2; exact ⟨congrArg (· + 1) a1, fun g => by have := a2 g; simp only [cn]; omega⟩
theorem fo (i : Nat) (l : List ShmemInode) : findInode i (l.filter (·.ino != i)) = none := by
  induction l with
  | nil => rfl
  | cons a t ih => by_cases z : a.ino = i
                   · rw [List.filter_cons, if_neg (by simp [z])]; exact ih
                   · rw [List.filter_cons, if_pos (by simp [z])]; simp only [findInode]; rw [if_neg (by simpa using z)]; exact ih
theorem up (s : ShmemSb) (h : ValidShmem s) (i : Nat) (p : ShmemInode) (e : findInode i s.inodes = some p) (f : ShmemInode → ShmemInode) (hk : (f p).ino = p.ino) (R S U : Nat) (E : p.ramPages ≤ s.totalRam → p.swappedPages ≤ s.totalSwapped → R + p.ramPages = s.totalRam + (f p).ramPages ∧ S + p.swappedPages = s.totalSwapped + (f p).swappedPages ∧ U = R + S ∧ U ≤ s.maxBlocks) (a b c d : Nat) : ValidShmem ⟨s.maxBlocks, U, R, S, s.maxInodes, s.freeInodes, updateInode i f s.inodes, s.nextIno, a, b, c, d⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ p e h1 hk
  have L : (updateInode i f s.inodes).length = s.inodes.length := by have := congrArg List.length a2; simpa using this
  have c1 := a4 (fun x => x.ramPages); have c2 := a4 (fun x => x.swappedPages); obtain ⟨-, l⟩ := fr _ _ _ e h1; have l1 := l (fun x => x.ramPages); have l2 := l (fun x => x.swappedPages)
  rw [s1] at h3; rw [s2] at h4; (try dsimp only at c1 c2 l1 l2); obtain ⟨e1, e2, e3, e4⟩ := E (by omega) (by omega)
  refine ⟨by rw [a2]; exact h1, fun x m => ?_, by rw [s1]; (try dsimp only); omega, by rw [s2]; (try dsimp only); omega, e3, e4, by (try dsimp only); omega⟩
  rcases a3 x m with q | q
  · rw [q, hk]; exact h2 p a1
  · exact h2 x q.1
theorem step_ok (s : ShmemSb) (o : ShmemOp) (h : ValidShmem s) : ValidShmem (stepShmem s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases o with
  | createInode =>
    simp only [stepShmem]; split
    · exact h
    · rename_i z; have z : s.freeInodes ≠ 0 := by simpa using z
      refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (fun m => by obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := h2 x m; (try dsimp only at q); omega), fun x m => ?_, by (try dsimp only); rw [s1, ca, ← s1]; exact h3, by (try dsimp only); rw [s2, ca, ← s2]; exact h4, h5, h6, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
      rcases List.mem_append.1 m with m | m
      · exact Nat.lt_succ_of_lt (h2 x m)
      · rw [List.mem_singleton.1 m]; exact Nat.lt_succ_self _
  | allocPage i =>
    simp only [stepShmem]; split
    · exact h
    · split
      · exact h
      · rename_i p e; exact up s h i p e _ (by rfl) _ _ _ (fun u v => by (try dsimp only); omega) _ _ _ _
  | swapOut i =>
    simp only [stepShmem]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; have z : p.ramPages ≠ 0 := by simpa using z
        exact up s h i p e _ (by rfl) _ _ _ (fun u v => by (try dsimp only); omega) _ _ _ _
  | swapIn i =>
    simp only [stepShmem]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; have z : p.swappedPages ≠ 0 := by simpa using z
        exact up s h i p e _ (by rfl) _ _ _ (fun u v => by (try dsimp only); omega) _ _ _ _
  | truncatePage i b =>
    simp only [stepShmem]; split
    · exact h
    · rename_i p e; split
      · split
        · exact h
        · rename_i z; have z : p.swappedPages ≠ 0 := by simpa using z
          exact up s h i p e _ (by rfl) _ _ _ (fun u v => by (try dsimp only); omega) _ _ _ _
      · split
        · exact h
        · rename_i z; have z : p.ramPages ≠ 0 := by simpa using z
          exact up s h i p e _ (by rfl) _ _ _ (fun u v => by (try dsimp only); omega) _ _ _ _
  | evictInode i =>
    simp only [stepShmem]; split
    · exact h
    · rename_i p e; obtain ⟨l0, l⟩ := fr _ _ _ e h1; have l1 := l (fun x => x.ramPages); have l2 := l (fun x => x.swappedPages); rw [s1] at h3; rw [s2] at h4; (try dsimp only at l1 l2)
      exact ⟨ns _ _ h1 (List.filter_sublist.map _), fun x m => h2 x (List.mem_filter.1 m).1, by rw [s1]; (try dsimp only); omega, by rw [s2]; (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega⟩
theorem ini (a b : Nat) : ValidShmem (initShmem a b) := ⟨trivial, fun x m => (by cases m), rfl, rfl, rfl, Nat.zero_le _, Nat.zero_add _⟩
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
--nohint s1
--nohint s2
--nohint ff
--nohint fr
--nohint fo
--nohint up
--nohint ini



theorem run_ok (ops : List ShmemOp) : ∀ s, ValidShmem s → ValidShmem (runShmem s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxBlocks maxInodes : Nat) : ValidShmem (initShmem maxBlocks maxInodes) := by
  first | (simp [ValidShmem, initShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done) | grind [ValidShmem, initShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk] | (simp [ValidShmem, initShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; omega)
theorem reach_ok (maxBlocks maxInodes : Nat) (ops : List ShmemOp) : ValidShmem (runShmem (initShmem maxBlocks maxInodes) ops) := run_ok ops _ (init_ok maxBlocks maxInodes)
grind_pattern reach_ok => runShmem (initShmem maxBlocks maxInodes) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidShmem, initShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done) | grind [ValidShmem, initShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk] | (simp [ValidShmem, initShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; omega))
  · (simp_all [NoDupNat, findInode, updateInode, sumRam, sumSwapped, initShmem, stepShmem, runShmem, ValidShmem, shmemWitness, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, sumRam, sumSwapped, initShmem, stepShmem, runShmem, ValidShmem, shmemWitness, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, sumRam, sumSwapped, initShmem, stepShmem, runShmem, ValidShmem, shmemWitness, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, sumRam, sumSwapped, initShmem, stepShmem, runShmem, ValidShmem, shmemWitness, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, sumRam, sumSwapped, initShmem, stepShmem, runShmem, ValidShmem, shmemWitness, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · (simp_all [NoDupNat, findInode, updateInode, sumRam, sumSwapped, initShmem, stepShmem, runShmem, ValidShmem, shmemWitness, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · grind [ValidShmem, stepShmem, NoDupNat, findInode, updateInode, sumRam, sumSwapped, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]
  · (simp_all [NoDupNat, findInode, updateInode, sumRam, sumSwapped, initShmem, stepShmem, runShmem, ValidShmem, shmemWitness, findInode_mem, findInode_none, findInode_isNone, sumRam_findInode_le, sumSwapped_findInode_le, sumRam_append, sumSwapped_append, NoDupNat_append, updateInode_len_le, updateInode_len_eq, NoDupNat_app, NoDupNat_cat, findInode_gs, findInode_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, sumRam_app_add, sumSwapped_app_add, NoDupNat_ino_ap_id, NoDupNat_ino_updateInode_id, sumRam_findInode_fle, sumSwapped_findInode_fle, updateInode_yw, updateInode_findInode_fs, updateInode_findInode_fo, updateInode_NoDupNat_yk, findInode_pk]; done)
  · rename_i h e; simp only [stepShmem, e]; exact fo _ _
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
