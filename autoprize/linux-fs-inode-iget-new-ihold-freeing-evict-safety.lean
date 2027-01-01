/-
  AutoPrize (autoprize.org), problem linux-fs-inode-iget-new-ihold-freeing-evict-safety
  Accepted 2026-12-31, proof id 60000, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findInode_mem (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_none (k : Nat) (l : List VfsInode) (h : findInode k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_isNone (k : Nat) (l : List VfsInode) (h : (findInode k l).isSome = false) : findInode k l = none := by
  induction l <;> first | grind [findInode, Option.isSome] | grind (splits := 20) [findInode, Option.isSome, Option.isSome]
theorem findInode_uniq (l : List VfsInode) (e : VfsInode) (hn : NoDupInos l) (h : e ∈ l) : findInode e.ino l = some e := by
  induction l <;> first | grind [findInode, NoDupInos] | grind (splits := 20) [findInode, NoDupInos, Option.isSome]
theorem updInode_mem (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (x : VfsInode) (h : x ∈ updInode k fn l) : x ∈ l ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_same (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) : findInode k (updInode k fn l) = (findInode k l).map fn := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_other (k j : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findInode j (updInode k fn l) = findInode j l := by
  induction l <;> first | grind [findInode, updInode] | grind (splits := 20) [findInode, updInode, Option.isSome]
theorem updInode_memk (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (x : VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (hn : NoDupInos l) (h : x ∈ updInode k fn l) : (x ∈ l ∧ x.ino ≠ k) ∨ ∃ e, findInode k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findInode, updInode, NoDupInos, updInode_mem, findInode_mem] | grind (splits := 20) [findInode, updInode, NoDupInos, updInode_mem, findInode_mem, Option.isSome]
theorem sumInodeRefs_updInode (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : sumInodeRefs (updInode k fn l) + (e.refCount) = sumInodeRefs l + ((fn e).refCount) := by
  induction l <;> first | grind [findInode, updInode, sumInodeRefs] | grind (splits := 20) [findInode, updInode, sumInodeRefs, Option.isSome]
theorem sumInodeDirty_updInode (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : sumInodeDirty (updInode k fn l) + (e.dirtyPages) = sumInodeDirty l + ((fn e).dirtyPages) := by
  induction l <;> first | grind [findInode, updInode, sumInodeDirty] | grind (splits := 20) [findInode, updInode, sumInodeDirty, Option.isSome]
theorem sumInodeRefs_findInode_le (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : (e.refCount) ≤ sumInodeRefs l := by
  induction l <;> first | grind [findInode, sumInodeRefs] | grind (splits := 20) [findInode, sumInodeRefs, Option.isSome]
theorem sumInodeDirty_findInode_le (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : (e.dirtyPages) ≤ sumInodeDirty l := by
  induction l <;> first | grind [findInode, sumInodeDirty] | grind (splits := 20) [findInode, sumInodeDirty, Option.isSome]
theorem updInode_length (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) : (updInode k fn l).length = l.length := by
  induction l <;> first | grind [updInode] | grind (splits := 20) [updInode, Option.isSome]
theorem NoDupInos_updInode (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ e, (fn e).ino = e.ino) (h : NoDupInos l) : NoDupInos (updInode k fn l) := by
  induction l <;> first | grind [updInode, NoDupInos, findInode_mem, updInode_mem] | grind (splits := 20) [updInode, NoDupInos, findInode_mem, updInode_mem, Option.isSome]
theorem sumInodeRefs_append (l m : List VfsInode) : sumInodeRefs (l ++ m) = sumInodeRefs l + sumInodeRefs m := by
  induction l <;> first | grind [sumInodeRefs] | grind (splits := 20) [sumInodeRefs, Option.isSome]
theorem sumInodeDirty_append (l m : List VfsInode) : sumInodeDirty (l ++ m) = sumInodeDirty l + sumInodeDirty m := by
  induction l <;> first | grind [sumInodeDirty] | grind (splits := 20) [sumInodeDirty, Option.isSome]
theorem NoDupInos_append (l : List VfsInode) (a : VfsInode) (h : NoDupInos l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupInos (l ++ [a]) := by
  induction l <;> first | grind [NoDupInos] | grind (splits := 20) [NoDupInos, Option.isSome]
theorem NoDupInos_cat_ino (l m : List VfsInode) : NoDupInos (l ++ m) ↔ NoDupInos l ∧ NoDupInos m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ino ≠ y.ino := by
  induction l <;> first | grind [NoDupInos] | grind (splits := 20) [NoDupInos, Option.isSome]
theorem findInode_gs (ino : Nat) (l : List VfsInode) (x : VfsInode) (h : findInode ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem findInode_gn (ino : Nat) (l : List VfsInode) (h : findInode ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findInode] | grind (splits := 20) [findInode, Option.isSome]
theorem countInodePhase_app_add (ph : InodePhase) (l m : List VfsInode) : countInodePhase ph (l ++ m) = countInodePhase ph l + countInodePhase ph m := by
  induction l <;> first | grind [countInodePhase] | grind (splits := 20) [countInodePhase, Option.isSome]
theorem sumInodeRefs_app_add  (l m : List VfsInode) : sumInodeRefs  (l ++ m) = sumInodeRefs  l + sumInodeRefs  m := by
  induction l <;> first | grind [sumInodeRefs] | grind (splits := 20) [sumInodeRefs, Option.isSome]
theorem sumInodeDirty_app_add  (l m : List VfsInode) : sumInodeDirty  (l ++ m) = sumInodeDirty  l + sumInodeDirty  m := by
  induction l <;> first | grind [sumInodeDirty] | grind (splits := 20) [sumInodeDirty, Option.isSome]
theorem countInodePhase_updInode (ph : InodePhase) (k : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : countInodePhase ph (updInode k fn l) + ((if e.phase == ph then 1 else 0)) = countInodePhase ph l + ((if (fn e).phase == ph then 1 else 0)) := by
  induction l <;> first | grind [findInode, updInode, countInodePhase] | grind (splits := 20) [findInode, updInode, countInodePhase, Option.isSome]
theorem countInodePhase_findInode_ge (ph : InodePhase) (k : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : ((if e.phase == ph then 1 else 0)) ≤ countInodePhase ph l := by
  induction l <;> first | grind [findInode, countInodePhase] | grind (splits := 20) [findInode, countInodePhase, Option.isSome]
theorem NoDupInos_n_hh (l : List VfsInode) : (NoDupInos l) ↔ (l.map (·.ino)).Nodup := by
  induction l with
  | nil => simp [NoDupInos]
  | cons a0 t ih => simp only [NoDupInos, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupInos_ap_id (a : VfsInode) (l : List VfsInode) (h : NoDupInos l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupInos (l ++ [a]) := by
  rw [NoDupInos_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updInode_ino_s_hh (ino : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf_fn : ∀ x, (fn x).ino = x.ino) : ((updInode ino fn l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updInode]
  | cons a0 t ih =>
    simp only [updInode, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupInos_updInode_id (ino : Nat) (fn : VfsInode → VfsInode) (l : List VfsInode) (hf_fn : ∀ x, (fn x).ino = x.ino) (h : NoDupInos l) : NoDupInos (updInode ino fn l) := by
  rw [NoDupInos_n_hh] at h ⊢; exact h.sublist (updInode_ino_s_hh ino fn l hf_fn)
theorem countInodePhase_findInode_fle (ph : InodePhase) (k0 : Nat) (l0 : List VfsInode) (e0 : VfsInode) (h : findInode k0 l0 = some e0) : (if e0.phase == ph then 1 else 0) ≤ countInodePhase ph l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [countInodePhase]; omega
    · have := ih h; simp only [countInodePhase]; omega
theorem sumInodeRefs_findInode_fle  (k0 : Nat) (l0 : List VfsInode) (e0 : VfsInode) (h : findInode k0 l0 = some e0) : e0.refCount ≤ sumInodeRefs l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [sumInodeRefs]; omega
    · have := ih h; simp only [sumInodeRefs]; omega
theorem sumInodeDirty_findInode_fle  (k0 : Nat) (l0 : List VfsInode) (e0 : VfsInode) (h : findInode k0 l0 = some e0) : e0.dirtyPages ≤ sumInodeDirty l0 := by
  induction l0 with
  | nil => simp [findInode] at h
  | cons a0 t0 ih =>
    simp only [findInode] at h; split at h
    · cases h; simp only [sumInodeDirty]; omega
    · have := ih h; simp only [sumInodeDirty]; omega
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
theorem NoDupInos_VfsInode_ino_uq_hh (l : List VfsInode) (hn : NoDupInos l) (x y : VfsInode) (hx : x ∈ l) (hy : y ∈ l) (e : x.ino = y.ino) : x = y := by
  rw [NoDupInos_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updInode_yw (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (x : VfsInode) (h : x ∈ updInode ino0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updInode] at h
  | cons a0 t ih => simp only [updInode] at h; grind
theorem updInode_yz_hh (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (h : ∀ y ∈ l, y.ino ≠ ino0) : updInode ino0 fn0 l = l := by
  induction l with
  | nil => simp [updInode]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updInode, *]
theorem updInode_ino_yk_hh (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : (l.map (·.ino)).Nodup) (x : VfsInode) (h : x ∈ updInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updInode] at h
  | cons a0 t ih => have hz := updInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updInode] at h; grind
theorem countInodePhase_updInode_ym_hh (ph0 : InodePhase) (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (hn : (l.map (·.ino)).Nodup) (hm : e ∈ l) (hk : e.ino = ino0) : countInodePhase ph0 (updInode ino0 fn0 l) + countInodePhase ph0 [e] = countInodePhase ph0 l + countInodePhase ph0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updInode, countInodePhase, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ino = ino0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updInode, countInodePhase, c] at *; omega
theorem countInodePhase_updInode_NoDupInos_yp_hh (ph0 : InodePhase) (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (hn : NoDupInos l) (hm : e ∈ l) (hk : e.ino = ino0) : countInodePhase ph0 (updInode ino0 fn0 l) + countInodePhase ph0 [e] = countInodePhase ph0 l + countInodePhase ph0 [fn0 e] := by
  rw [NoDupInos_n_hh] at hn; exact countInodePhase_updInode_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countInodePhase_updInode_NoDupInos_yp_hh => countInodePhase ph0 (updInode ino0 fn0 l), e ∈ l
theorem sumInodeRefs_updInode_ym_hh  (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (hn : (l.map (·.ino)).Nodup) (hm : e ∈ l) (hk : e.ino = ino0) : sumInodeRefs  (updInode ino0 fn0 l) + sumInodeRefs  [e] = sumInodeRefs  l + sumInodeRefs  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updInode, sumInodeRefs, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ino = ino0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updInode, sumInodeRefs, c] at *; omega
theorem sumInodeRefs_updInode_NoDupInos_yp_hh  (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (hn : NoDupInos l) (hm : e ∈ l) (hk : e.ino = ino0) : sumInodeRefs  (updInode ino0 fn0 l) + sumInodeRefs  [e] = sumInodeRefs  l + sumInodeRefs  [fn0 e] := by
  rw [NoDupInos_n_hh] at hn; exact sumInodeRefs_updInode_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumInodeRefs_updInode_NoDupInos_yp_hh => sumInodeRefs  (updInode ino0 fn0 l), e ∈ l
theorem sumInodeDirty_updInode_ym_hh  (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (hn : (l.map (·.ino)).Nodup) (hm : e ∈ l) (hk : e.ino = ino0) : sumInodeDirty  (updInode ino0 fn0 l) + sumInodeDirty  [e] = sumInodeDirty  l + sumInodeDirty  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updInode_yz_hh ino0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updInode, sumInodeDirty, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ino = ino0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updInode, sumInodeDirty, c] at *; omega
theorem sumInodeDirty_updInode_NoDupInos_yp_hh  (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (e : VfsInode) (hn : NoDupInos l) (hm : e ∈ l) (hk : e.ino = ino0) : sumInodeDirty  (updInode ino0 fn0 l) + sumInodeDirty  [e] = sumInodeDirty  l + sumInodeDirty  [fn0 e] := by
  rw [NoDupInos_n_hh] at hn; exact sumInodeDirty_updInode_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumInodeDirty_updInode_NoDupInos_yp_hh => sumInodeDirty  (updInode ino0 fn0 l), e ∈ l
theorem updInode_NoDupInos_ye_hh (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (e x : VfsInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupInos l) (hm : e ∈ l) (hk : e.ino = ino0) (h : x ∈ updInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupInos_n_hh] at q
  rcases updInode_ino_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupInos_VfsInode_ino_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updInode_NoDupInos_ye_hh => x ∈ updInode ino0 fn0 l, e ∈ l
theorem updInode_NoDupInos_yk (ino0 : Nat) (fn0 : VfsInode → VfsInode) (l : List VfsInode) (hf : ∀ y, (fn0 y).ino = y.ino) (hn : NoDupInos l) (x : VfsInode) (h : x ∈ updInode ino0 fn0 l) : (x ∈ l ∧ x.ino ≠ ino0) ∨ ∃ y ∈ l, y.ino = ino0 ∧ x = fn0 y := by
  rw [NoDupInos_n_hh] at hn; exact updInode_ino_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findInode_pk_hh (ino0 : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode ino0 l = some e) : e ∈ l ∧ (e.ino == ino0) := by
  induction l generalizing e with
  | nil => simp [findInode] at h
  | cons a0 t ih => first | grind [findInode] | (simp only [findInode] at h; (repeat' split at h) <;> grind)
grind_pattern findInode_pk_hh => findInode ino0 l, some e
theorem findInode_pk (ino0 : Nat) (l : List VfsInode) (e : VfsInode) (h : findInode ino0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findInode] at h
  | cons a0 t ih => first | grind [findInode] | (simp only [findInode] at h; (repeat' split at h) <;> grind)
theorem countInodePhase_ml_hh (ph0 : InodePhase) (l : List VfsInode) (e : VfsInode) (h : e ∈ l) : countInodePhase ph0 [e] ≤ countInodePhase ph0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countInodePhase]; omega
                    · have := ih g; simp only [countInodePhase] at *; omega
grind_pattern countInodePhase_ml_hh => countInodePhase ph0 l, e ∈ l
theorem sumInodeRefs_ml_hh  (l : List VfsInode) (e : VfsInode) (h : e ∈ l) : sumInodeRefs  [e] ≤ sumInodeRefs  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumInodeRefs]; omega
                    · have := ih g; simp only [sumInodeRefs] at *; omega
grind_pattern sumInodeRefs_ml_hh => sumInodeRefs  l, e ∈ l
theorem sumInodeDirty_ml_hh  (l : List VfsInode) (e : VfsInode) (h : e ∈ l) : sumInodeDirty  [e] ≤ sumInodeDirty  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumInodeDirty]; omega
                    · have := ih g; simp only [sumInodeDirty] at *; omega
grind_pattern sumInodeDirty_ml_hh => sumInodeDirty  l, e ∈ l
--auto

theorem foz (j k : Nat) (f : VfsInode → VfsInode) (hf : ∀ x, (f x).ino = x.ino) (l : List VfsInode) (h : j ≠ k) : findInode j (updInode k f l) = findInode j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updInode]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.ino == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findInode, hf, if_neg z]
                   · simp only [findInode, ih]
theorem fqz (k : Nat) (f : VfsInode → VfsInode) (hf : ∀ x, (f x).ino = x.ino) (l : List VfsInode) (e : VfsInode) (h : findInode k l = some e) : findInode k (updInode k f l) = some (f e) := by
  induction l with
  | nil => simp [findInode] at h
  | cons a t ih => simp only [findInode] at h; simp only [updInode]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findInode, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findInode, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fmz (k : Nat) (l : List VfsInode) (v : VfsInode) (h : findInode k l = some v) : v ∈ l ∧ v.ino = k := by
  induction l with
  | nil => simp [findInode] at h
  | cons a t ih => simp only [findInode] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem apz (k : Nat) (a v : VfsInode) (l : List VfsInode) (h : findInode k l = some v) : findInode k (l ++ [a]) = some v := by
  induction l with
  | nil => simp [findInode] at h
  | cons b t ih => simp only [List.cons_append, findInode] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem fzz (s : InodeCacheState) (op : InodeCacheOp) (k : Nat) (v : VfsInode) (hv : ValidInodeCache s) (hp : v.phase = InodePhase.iEvicted) (h : findInode k s.inodes = some v) : findInode k (stepInodeCache s op).inodes = some v := by
  have hm := fmz _ _ _ h
  cases op <;> simp only [stepInodeCache] <;> (repeat' split) <;> first | exact h | exact apz _ _ _ _ h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findInode]; split <;> simp_all; done) | (simp only [ValidInodeCache] at hv; grind [findInode])
--nohint fmz
--nohint apz
--nohint fzz

set_option maxHeartbeats 0 in
theorem step_ok (s : InodeCacheState) (op : InodeCacheOp) (h : ValidInodeCache s) : ValidInodeCache (stepInodeCache s op) := by
  have hv0 := h
  simp only [ValidInodeCache] at h
  cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidInodeCache]); (repeat' apply And.intro)))
  · grind [findInode, findInode_mem, findInode_none, findInode_isNone, findInode_gs, findInode_gn, findInode_pk]
  · grind [findInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, findInode_pk]
  · grind [findInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, findInode_gs, findInode_gn, countInodePhase_app_add, findInode_pk]
  · grind [findInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, findInode_gs, findInode_gn, countInodePhase_app_add, findInode_pk]
  · grind [findInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, findInode_gs, findInode_gn, countInodePhase_app_add, findInode_pk]
  · grind [findInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, findInode_gs, findInode_gn, countInodePhase_app_add, findInode_pk]
  · grind [findInode, findInode_mem, findInode_none, findInode_isNone, findInode_gs, findInode_gn, findInode_pk]
  · omega
  · grind [findInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, sumInodeRefs_findInode_le, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, findInode_pk]
  · grind [findInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, sumInodeDirty_findInode_le, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, findInode_pk]
  · grind [findInode, findInode_mem, findInode_none, findInode_isNone, findInode_gs, findInode_gn, findInode_pk]
  · grind [findInode, updInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInos_updInode, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, NoDupInos_updInode_id, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · omega
  · grind [findInode, updInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeRefs_updInode, sumInodeRefs_findInode_le, updInode_length, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeDirty_updInode, sumInodeDirty_findInode_le, updInode_length, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · grind [findInode, updInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInos_updInode, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, NoDupInos_updInode_id, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · omega
  · grind [findInode, updInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeRefs_updInode, sumInodeRefs_findInode_le, updInode_length, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeDirty_updInode, sumInodeDirty_findInode_le, updInode_length, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · grind [findInode, updInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInos_updInode, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, NoDupInos_updInode_id, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · omega
  · grind [findInode, updInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeRefs_updInode, sumInodeRefs_findInode_le, updInode_length, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeDirty_updInode, sumInodeDirty_findInode_le, updInode_length, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · grind [findInode, updInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInos_updInode, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, NoDupInos_updInode_id, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · omega
  · grind [findInode, updInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeRefs_updInode, sumInodeRefs_findInode_le, updInode_length, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeDirty_updInode, sumInodeDirty_findInode_le, updInode_length, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · grind [findInode, updInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInos_updInode, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, NoDupInos_updInode_id, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · omega
  · grind [findInode, updInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeRefs_updInode, sumInodeRefs_findInode_le, updInode_length, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeDirty_updInode, sumInodeDirty_findInode_le, updInode_length, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · grind [findInode, updInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInos_updInode, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, NoDupInos_updInode_id, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · omega
  · grind [findInode, updInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeRefs_updInode, sumInodeRefs_findInode_le, updInode_length, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeDirty_updInode, sumInodeDirty_findInode_le, updInode_length, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · grind [findInode, updInode, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, updInode_length, NoDupInos_updInode, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, NoDupInos_ap_id, NoDupInos_updInode_id, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, countInodePhase_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, countInodePhase_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
  · omega
  · grind [findInode, updInode, sumInodeRefs, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeRefs_updInode, sumInodeRefs_findInode_le, updInode_length, sumInodeRefs_append, findInode_gs, findInode_gn, sumInodeRefs_app_add, sumInodeRefs_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, sumInodeDirty, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, sumInodeDirty_updInode, sumInodeDirty_findInode_le, updInode_length, sumInodeDirty_append, findInode_gs, findInode_gn, sumInodeDirty_app_add, sumInodeDirty_findInode_fle, updInode_yw, findInode_pk]
  · grind [findInode, updInode, findInode_mem, findInode_none, findInode_isNone, updInode_mem, updInode_same, updInode_other, updInode_length, findInode_gs, findInode_gn, updInode_yw, findInode_pk]
theorem run_ok (ops : List InodeCacheOp) : ∀ s, ValidInodeCache s → ValidInodeCache (runInodeCache s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidInodeCache (initInodeCache ) := by
  first | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]; done) | grind [ValidInodeCache, initInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk] | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]; omega)
theorem reach_ok  (ops : List InodeCacheOp) : ValidInodeCache (runInodeCache (initInodeCache ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runInodeCache (initInodeCache ) ops

theorem fzr (k : Nat) (v : VfsInode) (hp : v.phase = InodePhase.iEvicted) (ops : List InodeCacheOp) : ∀ s : InodeCacheState, ValidInodeCache s → findInode k s.inodes = some v → findInode k (runInodeCache s ops).inodes = some v := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o r ih => intro s hv h; exact ih _ (step_ok s o hv) (fzz s o k v hv hp h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]; done) | grind [ValidInodeCache, initInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk] | (simp [ValidInodeCache, initInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]; omega))
  · grind [ValidInodeCache, stepInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · grind [ValidInodeCache, stepInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · (simp_all [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, initInodeCache, stepInodeCache, runInodeCache, NoDupInos, ValidInodeCache, inodeCacheWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]; done)
  · (simp_all [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, initInodeCache, stepInodeCache, runInodeCache, NoDupInos, ValidInodeCache, inodeCacheWitnessTrace, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]; done)
  · grind [ValidInodeCache, stepInodeCache, findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]
  · rename_i A0 A1 A2 A3 A4 A5 A6
    exact fzr _ _ A6 A1 A0 A4 A5
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepInodeCache]) <;> (repeat' split) <;> first | rfl | grind [findInode, updInode, countInodePhase, sumInodeRefs, sumInodeDirty, NoDupInos, findInode_mem, findInode_none, findInode_isNone, findInode_uniq, updInode_mem, updInode_same, updInode_other, updInode_memk, sumInodeRefs_updInode, sumInodeDirty_updInode, sumInodeRefs_findInode_le, sumInodeDirty_findInode_le, updInode_length, NoDupInos_updInode, sumInodeRefs_append, sumInodeDirty_append, NoDupInos_append, NoDupInos_cat_ino, findInode_gs, findInode_gn, countInodePhase_app_add, sumInodeRefs_app_add, sumInodeDirty_app_add, countInodePhase_updInode, countInodePhase_findInode_ge, NoDupInos_ap_id, NoDupInos_updInode_id, countInodePhase_findInode_fle, sumInodeRefs_findInode_fle, sumInodeDirty_findInode_fle, updInode_yw, updInode_NoDupInos_yk, findInode_pk]))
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
  · decide +kernel
