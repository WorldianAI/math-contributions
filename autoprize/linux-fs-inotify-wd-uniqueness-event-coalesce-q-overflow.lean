/-
  AutoPrize (autoprize.org), problem linux-fs-inotify-wd-uniqueness-event-coalesce-q-overflow
  Accepted 2026-12-31, proof id 60058, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findWatchByWd_mem (k : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatchByWd k l = some e) : e ∈ l ∧ e.wd = k := by
  induction l <;> first | grind [findWatchByWd] | grind (splits := 20) [findWatchByWd, Option.isSome]
theorem findWatchByWd_none (k : Nat) (l : List InotifyWatch) (h : findWatchByWd k l = none) : ∀ e ∈ l, e.wd ≠ k := by
  induction l <;> first | grind [findWatchByWd] | grind (splits := 20) [findWatchByWd, Option.isSome]
theorem findWatchByWd_isNone (k : Nat) (l : List InotifyWatch) (h : (findWatchByWd k l).isSome = false) : findWatchByWd k l = none := by
  induction l <;> first | grind [findWatchByWd, Option.isSome] | grind (splits := 20) [findWatchByWd, Option.isSome, Option.isSome]
theorem findWatchByWd_uniq (l : List InotifyWatch) (e : InotifyWatch) (hn : NoDupWds l) (h : e ∈ l) : findWatchByWd e.wd l = some e := by
  induction l <;> first | grind [findWatchByWd, NoDupWds] | grind (splits := 20) [findWatchByWd, NoDupWds, Option.isSome]
theorem remWatchByWd_len (k : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatchByWd k l = some e) : (remWatchByWd k l).length + 1 = l.length := by
  induction l <;> first | grind [findWatchByWd, remWatchByWd] | grind (splits := 20) [findWatchByWd, remWatchByWd, Option.isSome]
theorem findWatchByInode_mem (k : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatchByInode k l = some e) : e ∈ l ∧ e.inodeId = k := by
  induction l <;> first | grind [findWatchByInode] | grind (splits := 20) [findWatchByInode, Option.isSome]
theorem findWatchByInode_none (k : Nat) (l : List InotifyWatch) (h : findWatchByInode k l = none) : ∀ e ∈ l, e.inodeId ≠ k := by
  induction l <;> first | grind [findWatchByInode] | grind (splits := 20) [findWatchByInode, Option.isSome]
theorem findWatchByInode_isNone (k : Nat) (l : List InotifyWatch) (h : (findWatchByInode k l).isSome = false) : findWatchByInode k l = none := by
  induction l <;> first | grind [findWatchByInode, Option.isSome] | grind (splits := 20) [findWatchByInode, Option.isSome, Option.isSome]
theorem findWatchByInode_uniq (l : List InotifyWatch) (e : InotifyWatch) (hn : NoDupInodes l) (h : e ∈ l) : findWatchByInode e.inodeId l = some e := by
  induction l <;> first | grind [findWatchByInode, NoDupInodes] | grind (splits := 20) [findWatchByInode, NoDupInodes, Option.isSome]
theorem remWatchByWd_mem (k : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ remWatchByWd k l) : x ∈ l := by
  induction l <;> first | grind [remWatchByWd] | grind (splits := 20) [remWatchByWd, Option.isSome]
theorem NoDupWds_remWatchByWd (k : Nat) (l : List InotifyWatch) (h : NoDupWds l) : NoDupWds (remWatchByWd k l) := by
  induction l <;> first | grind [remWatchByWd, NoDupWds, remWatchByWd_mem] | grind (splits := 20) [remWatchByWd, NoDupWds, remWatchByWd_mem, Option.isSome]
theorem remWatchByWd_ne (k : Nat) (l : List InotifyWatch) (x : InotifyWatch) (hn : NoDupWds l) (h : x ∈ remWatchByWd k l) : x.wd ≠ k := by
  induction l <;> first | grind [remWatchByWd, NoDupWds, remWatchByWd_mem] | grind (splits := 20) [remWatchByWd, NoDupWds, remWatchByWd_mem, Option.isSome]
theorem NoDupInodes_remWatchByWd (k : Nat) (l : List InotifyWatch) (h : NoDupInodes l) : NoDupInodes (remWatchByWd k l) := by
  induction l <;> first | grind [remWatchByWd, NoDupInodes, remWatchByWd_mem] | grind (splits := 20) [remWatchByWd, NoDupInodes, remWatchByWd_mem, Option.isSome]
theorem countOverflow_append (l m : List InotifyEvent) : countOverflow (l ++ m) = countOverflow l + countOverflow m := by
  induction l <;> first | grind [countOverflow] | grind (splits := 20) [countOverflow, Option.isSome]
theorem NoDupWds_append (l : List InotifyWatch) (a : InotifyWatch) (h : NoDupWds l) (h2 : ∀ x ∈ l, x.wd ≠ a.wd) : NoDupWds (l ++ [a]) := by
  induction l <;> first | grind [NoDupWds] | grind (splits := 20) [NoDupWds, Option.isSome]
theorem NoDupInodes_append (l : List InotifyWatch) (a : InotifyWatch) (h : NoDupInodes l) (h2 : ∀ x ∈ l, x.inodeId ≠ a.inodeId) : NoDupInodes (l ++ [a]) := by
  induction l <;> first | grind [NoDupInodes] | grind (splits := 20) [NoDupInodes, Option.isSome]
theorem updWatchMask_len_le (ino mask : Nat) (l : List InotifyWatch) : (updWatchMask ino mask l).length ≤ l.length := by
  induction l <;> first | grind [updWatchMask] | grind (splits := 20) [updWatchMask, Option.isSome]
theorem updWatchMask_len_eq (ino mask : Nat) (l : List InotifyWatch) : (updWatchMask ino mask l).length = l.length := by
  induction l <;> first | grind [updWatchMask] | grind (splits := 20) [updWatchMask, Option.isSome]
theorem updWatchMask_key (ino mask : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ updWatchMask ino mask l) : ∃ y ∈ l, y.inodeId = x.inodeId := by
  induction l <;> first | grind [updWatchMask] | grind (splits := 20) [updWatchMask, Option.isSome]
theorem NoDupInodes_updWatchMask_p (ino mask : Nat) (l : List InotifyWatch) (h : NoDupInodes l) : NoDupInodes (updWatchMask ino mask l) := by
  induction l <;> first | grind [updWatchMask, NoDupInodes, updWatchMask_key] | grind (splits := 20) [updWatchMask, NoDupInodes, updWatchMask_key, Option.isSome]
theorem NoDupInodes_cat_inodeId (l m : List InotifyWatch) : NoDupInodes (l ++ m) ↔ NoDupInodes l ∧ NoDupInodes m ∧ ∀ x ∈ l, ∀ y ∈ m, x.inodeId ≠ y.inodeId := by
  induction l <;> first | grind [NoDupInodes] | grind (splits := 20) [NoDupInodes, Option.isSome]
theorem findWatchByWd_gs (wd : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : findWatchByWd wd l = some x) : x ∈ l ∧ (x.wd == wd) := by
  induction l <;> first | grind [findWatchByWd] | grind (splits := 20) [findWatchByWd, Option.isSome]
theorem findWatchByWd_gn (wd : Nat) (l : List InotifyWatch) (h : findWatchByWd wd l = none) : ∀ x ∈ l, ¬(x.wd == wd) := by
  induction l <;> first | grind [findWatchByWd] | grind (splits := 20) [findWatchByWd, Option.isSome]
theorem findWatchByInode_gs (ino : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : findWatchByInode ino l = some x) : x ∈ l ∧ (x.inodeId == ino) := by
  induction l <;> first | grind [findWatchByInode] | grind (splits := 20) [findWatchByInode, Option.isSome]
theorem findWatchByInode_gn (ino : Nat) (l : List InotifyWatch) (h : findWatchByInode ino l = none) : ∀ x ∈ l, ¬(x.inodeId == ino) := by
  induction l <;> first | grind [findWatchByInode] | grind (splits := 20) [findWatchByInode, Option.isSome]
theorem remWatchByWd_gm (wd : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ remWatchByWd wd l) : x ∈ l := by
  induction l <;> first | grind [remWatchByWd] | grind (splits := 20) [remWatchByWd, Option.isSome]
theorem remWatchByWd_gk (wd : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ l) (hc : ¬(x.wd == wd)) : x ∈ remWatchByWd wd l := by
  induction l <;> first | grind [remWatchByWd] | grind (splits := 20) [remWatchByWd, Option.isSome]
theorem remWatchByWd_findWatchByWd_gl (wd : Nat) (l : List InotifyWatch) (h : (findWatchByWd wd l).isSome = true) : (remWatchByWd wd l).length + 1 = l.length := by
  induction l <;> first | grind [remWatchByWd, findWatchByWd, Option.isSome] | grind (splits := 20) [remWatchByWd, findWatchByWd, Option.isSome, Option.isSome]
theorem countOverflow_app_add  (l m : List InotifyEvent) : countOverflow  (l ++ m) = countOverflow  l + countOverflow  m := by
  induction l <;> first | grind [countOverflow] | grind (splits := 20) [countOverflow, Option.isSome]
theorem remWatchByWd_idn (k : Nat) (l : List InotifyWatch) (h : ∀ e ∈ l, e.wd ≠ k) : remWatchByWd k l = l := by
  induction l <;> first | grind [remWatchByWd] | grind (splits := 20) [remWatchByWd, Option.isSome]
theorem remWatchByWd_findWatchByWd_l (k : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : NoDupWds l) (h2 : findWatchByWd k l = some e) : (remWatchByWd k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupWds, remWatchByWd, findWatchByWd, remWatchByWd_idn] | grind (splits := 20) [NoDupWds, remWatchByWd, findWatchByWd, remWatchByWd_idn, Option.isSome]
theorem NoDupWds_n_hh (l : List InotifyWatch) : (NoDupWds l) ↔ (l.map (·.wd)).Nodup := by
  induction l with
  | nil => simp [NoDupWds]
  | cons a0 t ih => simp only [NoDupWds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupInodes_n_hh (l : List InotifyWatch) : (NoDupInodes l) ↔ (l.map (·.inodeId)).Nodup := by
  induction l with
  | nil => simp [NoDupInodes]
  | cons a0 t ih => simp only [NoDupInodes, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupWds_ap_id (a : InotifyWatch) (l : List InotifyWatch) (h : NoDupWds l) (h2 : ∀ x ∈ l, x.wd ≠ a.wd) : NoDupWds (l ++ [a]) := by
  rw [NoDupWds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updWatchMask_wd_s_hh (ino mask : Nat) (l : List InotifyWatch) : ((updWatchMask ino mask l).map (·.wd)).Sublist (l.map (·.wd)) := by
  induction l with
  | nil => simp [updWatchMask]
  | cons a0 t ih =>
    simp only [updWatchMask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupWds_updWatchMask_id (ino mask : Nat) (l : List InotifyWatch) (h : NoDupWds l) : NoDupWds (updWatchMask ino mask l) := by
  rw [NoDupWds_n_hh] at h ⊢; exact h.sublist (updWatchMask_wd_s_hh ino mask l)
theorem remWatchByWd_wd_s_hh (wd : Nat) (l : List InotifyWatch) : ((remWatchByWd wd l).map (·.wd)).Sublist (l.map (·.wd)) := by
  induction l with
  | nil => simp [remWatchByWd]
  | cons a0 t ih =>
    simp only [remWatchByWd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupWds_remWatchByWd_id (wd : Nat) (l : List InotifyWatch) (h : NoDupWds l) : NoDupWds (remWatchByWd wd l) := by
  rw [NoDupWds_n_hh] at h ⊢; exact h.sublist (remWatchByWd_wd_s_hh wd l)
theorem NoDupInodes_ap_id (a : InotifyWatch) (l : List InotifyWatch) (h : NoDupInodes l) (h2 : ∀ x ∈ l, x.inodeId ≠ a.inodeId) : NoDupInodes (l ++ [a]) := by
  rw [NoDupInodes_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updWatchMask_inodeId_s_hh (ino mask : Nat) (l : List InotifyWatch) : ((updWatchMask ino mask l).map (·.inodeId)).Sublist (l.map (·.inodeId)) := by
  induction l with
  | nil => simp [updWatchMask]
  | cons a0 t ih =>
    simp only [updWatchMask, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupInodes_updWatchMask_id (ino mask : Nat) (l : List InotifyWatch) (h : NoDupInodes l) : NoDupInodes (updWatchMask ino mask l) := by
  rw [NoDupInodes_n_hh] at h ⊢; exact h.sublist (updWatchMask_inodeId_s_hh ino mask l)
theorem remWatchByWd_inodeId_s_hh (wd : Nat) (l : List InotifyWatch) : ((remWatchByWd wd l).map (·.inodeId)).Sublist (l.map (·.inodeId)) := by
  induction l with
  | nil => simp [remWatchByWd]
  | cons a0 t ih =>
    simp only [remWatchByWd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupInodes_remWatchByWd_id (wd : Nat) (l : List InotifyWatch) (h : NoDupInodes l) : NoDupInodes (remWatchByWd wd l) := by
  rw [NoDupInodes_n_hh] at h ⊢; exact h.sublist (remWatchByWd_inodeId_s_hh wd l)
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
theorem NoDupWds_InotifyWatch_wd_uq_hh (l : List InotifyWatch) (hn : NoDupWds l) (x y : InotifyWatch) (hx : x ∈ l) (hy : y ∈ l) (e : x.wd = y.wd) : x = y := by
  rw [NoDupWds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupInodes_InotifyWatch_inodeId_uq_hh (l : List InotifyWatch) (hn : NoDupInodes l) (x y : InotifyWatch) (hx : x ∈ l) (hy : y ∈ l) (e : x.inodeId = y.inodeId) : x = y := by
  rw [NoDupInodes_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updWatchMask_yw (ino0 mask0 : Nat) (l : List InotifyWatch) (x : InotifyWatch) (h : x ∈ updWatchMask ino0 mask0 l) : x ∈ l ∨ ∃ y ∈ l, y.inodeId = ino0 ∧ x = (fun w1 : InotifyWatch => { w1 with mask := mask0 }) y := by
  induction l with
  | nil => simp [updWatchMask] at h
  | cons a0 t ih => simp only [updWatchMask] at h; grind
theorem updWatchMask_yz_hh (ino0 mask0 : Nat) (l : List InotifyWatch) (h : ∀ y ∈ l, y.inodeId ≠ ino0) : updWatchMask ino0 mask0 l = l := by
  induction l with
  | nil => simp [updWatchMask]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updWatchMask, *]
theorem updWatchMask_inodeId_yk_hh (ino0 mask0 : Nat) (l : List InotifyWatch) (hf : ∀ y, ((fun w1 : InotifyWatch => { w1 with mask := mask0 }) y).inodeId = y.inodeId) (hn : (l.map (·.inodeId)).Nodup) (x : InotifyWatch) (h : x ∈ updWatchMask ino0 mask0 l) : (x ∈ l ∧ x.inodeId ≠ ino0) ∨ ∃ y ∈ l, y.inodeId = ino0 ∧ x = (fun w1 : InotifyWatch => { w1 with mask := mask0 }) y := by
  induction l with
  | nil => simp [updWatchMask] at h
  | cons a0 t ih => have hz := updWatchMask_yz_hh ino0 mask0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updWatchMask] at h; grind
theorem updWatchMask_findWatchByInode_fs (ino0 mask0 : Nat) (l : List InotifyWatch) (hf : ∀ y, ((fun w1 : InotifyWatch => { w1 with mask := mask0 }) y).inodeId = y.inodeId) : findWatchByInode ino0 (updWatchMask ino0 mask0 l) = (findWatchByInode ino0 l).map (fun w1 : InotifyWatch => { w1 with mask := mask0 }) := by
  induction l with
  | nil => simp [updWatchMask, findWatchByInode]
  | cons a0 t ih => by_cases c : a0.inodeId = ino0 <;> simp [updWatchMask, findWatchByInode, c, hf, ih]
theorem updWatchMask_findWatchByInode_fo (ino0 mask0 : Nat) (l : List InotifyWatch) (j : Nat) (hf : ∀ y, ((fun w1 : InotifyWatch => { w1 with mask := mask0 }) y).inodeId = y.inodeId) (hj : j ≠ ino0) : findWatchByInode j (updWatchMask ino0 mask0 l) = findWatchByInode j l := by
  induction l with
  | nil => simp [updWatchMask, findWatchByInode]
  | cons a0 t ih => by_cases c : a0.inodeId = ino0 <;> by_cases c2 : a0.inodeId = j <;> first | (simp [updWatchMask, findWatchByInode, c, c2, hf, ih]; done) | (simp [updWatchMask, findWatchByInode, c, c2, hf, ih] <;> simp_all; done) | grind [updWatchMask, findWatchByInode]
theorem updWatchMask_NoDupInodes_yi_hh (ino0 mask0 : Nat) (l : List InotifyWatch) (y : InotifyWatch) (hn : NoDupInodes l) (h : y ∈ l) : (y ∈ updWatchMask ino0 mask0 l ∧ y.inodeId ≠ ino0) ∨ ((fun w1 : InotifyWatch => { w1 with mask := mask0 }) y ∈ updWatchMask ino0 mask0 l ∧ y.inodeId = ino0) := by
  rw [NoDupInodes_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updWatchMask_yz_hh ino0 mask0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.inodeId = ino0
      · exact Or.inr ⟨by simp [updWatchMask, c], c⟩
      · exact Or.inl ⟨by simp [updWatchMask, c], c⟩
    · by_cases c : a0.inodeId = ino0
      · have e : y.inodeId ≠ ino0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updWatchMask, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updWatchMask, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updWatchMask, c, q.1], q.2⟩
grind_pattern updWatchMask_NoDupInodes_yi_hh => updWatchMask ino0 mask0 l, y ∈ l
theorem updWatchMask_NoDupInodes_ye_hh (ino0 mask0 : Nat) (l : List InotifyWatch) (e x : InotifyWatch) (hf : ∀ y, ((fun w1 : InotifyWatch => { w1 with mask := mask0 }) y).inodeId = y.inodeId) (hn : NoDupInodes l) (hm : e ∈ l) (hk : e.inodeId = ino0) (h : x ∈ updWatchMask ino0 mask0 l) : (x ∈ l ∧ x.inodeId ≠ ino0) ∨ x = (fun w1 : InotifyWatch => { w1 with mask := mask0 }) e := by
  have q := hn; rw [NoDupInodes_n_hh] at q
  rcases updWatchMask_inodeId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupInodes_InotifyWatch_inodeId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updWatchMask_NoDupInodes_ye_hh => x ∈ updWatchMask ino0 mask0 l, e ∈ l
theorem updWatchMask_NoDupInodes_yk (ino0 mask0 : Nat) (l : List InotifyWatch) (hf : ∀ y, ((fun w1 : InotifyWatch => { w1 with mask := mask0 }) y).inodeId = y.inodeId) (hn : NoDupInodes l) (x : InotifyWatch) (h : x ∈ updWatchMask ino0 mask0 l) : (x ∈ l ∧ x.inodeId ≠ ino0) ∨ ∃ y ∈ l, y.inodeId = ino0 ∧ x = (fun w1 : InotifyWatch => { w1 with mask := mask0 }) y := by
  rw [NoDupInodes_n_hh] at hn; exact updWatchMask_inodeId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findWatchByWd_pk_hh (wd0 : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatchByWd wd0 l = some e) : e ∈ l ∧ (e.wd == wd0) := by
  induction l generalizing e with
  | nil => simp [findWatchByWd] at h
  | cons a0 t ih => first | grind [findWatchByWd] | (simp only [findWatchByWd] at h; (repeat' split at h) <;> grind)
grind_pattern findWatchByWd_pk_hh => findWatchByWd wd0 l, some e
theorem findWatchByWd_pk (wd0 : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatchByWd wd0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findWatchByWd] at h
  | cons a0 t ih => first | grind [findWatchByWd] | (simp only [findWatchByWd] at h; (repeat' split at h) <;> grind)
theorem findWatchByInode_pk_hh (ino0 : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatchByInode ino0 l = some e) : e ∈ l ∧ (e.inodeId == ino0) := by
  induction l generalizing e with
  | nil => simp [findWatchByInode] at h
  | cons a0 t ih => first | grind [findWatchByInode] | (simp only [findWatchByInode] at h; (repeat' split at h) <;> grind)
grind_pattern findWatchByInode_pk_hh => findWatchByInode ino0 l, some e
theorem findWatchByInode_pk (ino0 : Nat) (l : List InotifyWatch) (e : InotifyWatch) (h : findWatchByInode ino0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findWatchByInode] at h
  | cons a0 t ih => first | grind [findWatchByInode] | (simp only [findWatchByInode] at h; (repeat' split at h) <;> grind)
theorem countOverflow_ml_hh  (l : List InotifyEvent) (e : InotifyEvent) (h : e ∈ l) : countOverflow  [e] ≤ countOverflow  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countOverflow]; omega
                    · have := ih g; simp only [countOverflow] at *; omega
grind_pattern countOverflow_ml_hh => countOverflow  l, e ∈ l
theorem remWatchByWd_rz_hh (wd0 : Nat) (l : List InotifyWatch) (h : ∀ y ∈ l, y.wd ≠ wd0) : remWatchByWd wd0 l = l := by
  induction l with
  | nil => simp [remWatchByWd]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [remWatchByWd, *]
theorem remWatchByWd_rk_hh (wd0 : Nat) (l : List InotifyWatch) (hn : (l.map (·.wd)).Nodup) (x : InotifyWatch) : x ∈ remWatchByWd wd0 l ↔ x ∈ l ∧ x.wd ≠ wd0 := by
  induction l with
  | nil => simp [remWatchByWd]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := remWatchByWd_rz_hh wd0 t; have hm : ∀ y ∈ t, y.wd ≠ a0.wd := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.wd = wd0
    · have w := hz (by rw [← c]; exact hm); simp [remWatchByWd, c, w]; grind
    · simp [remWatchByWd, c, i]; grind
theorem List_length_remWatchByWd_rm_hh  (wd0 : Nat) (l : List InotifyWatch) (e : InotifyWatch) (hn : (l.map (·.wd)).Nodup) (hm : e ∈ l) (hk : e.wd = wd0) : List.length  (remWatchByWd wd0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := remWatchByWd_rz_hh wd0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [remWatchByWd, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.wd = wd0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [remWatchByWd, List.length_cons, c] at *; omega
theorem remWatchByWd_NoDupWds_ri (wd0 : Nat) (l : List InotifyWatch) (hn : NoDupWds l) (x : InotifyWatch) (h : x ∈ remWatchByWd wd0 l) : x ∈ l ∧ x.wd ≠ wd0 := by
  rw [NoDupWds_n_hh] at hn; exact (remWatchByWd_rk_hh _ l hn x).1 h
theorem List_length_remWatchByWd_NoDupWds_rp_hh  (wd0 : Nat) (l : List InotifyWatch) (e : InotifyWatch) (hn : NoDupWds l) (hm : e ∈ l) (hk : e.wd = wd0) : List.length  (remWatchByWd wd0 l) + List.length  [e] = List.length  l := by
  rw [NoDupWds_n_hh] at hn; exact List_length_remWatchByWd_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_remWatchByWd_NoDupWds_rp_hh => List.length  (remWatchByWd wd0 l), e ∈ l
theorem NoDupWds_pw_hh (l : List InotifyWatch) : NoDupWds l ↔ l.Pairwise (fun uu vv => uu.wd ≠ vv.wd) := by
  induction l with
  | nil => simp [NoDupWds]
  | cons a t ih => first | (simp only [NoDupWds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupWds]
    | cons c u =>
      simp only [NoDupWds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupWds_sl_hh (l m : List InotifyWatch) (h : m.Sublist l) (h2 : NoDupWds l) : NoDupWds m := by
  rw [NoDupWds_pw_hh] at *; exact h2.sublist h
theorem NoDupWds_tail_sq (l : List InotifyWatch) (h : NoDupWds l) : NoDupWds l.tail := NoDupWds_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupWds_dropLast_sq (l : List InotifyWatch) (h : NoDupWds l) : NoDupWds l.dropLast := NoDupWds_sl_hh _ _ (List.dropLast_sublist _) h
theorem NoDupInodes_pw_hh (l : List InotifyWatch) : NoDupInodes l ↔ l.Pairwise (fun uu vv => uu.inodeId ≠ vv.inodeId) := by
  induction l with
  | nil => simp [NoDupInodes]
  | cons a t ih => first | (simp only [NoDupInodes, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupInodes]
    | cons c u =>
      simp only [NoDupInodes] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupInodes_sl_hh (l m : List InotifyWatch) (h : m.Sublist l) (h2 : NoDupInodes l) : NoDupInodes m := by
  rw [NoDupInodes_pw_hh] at *; exact h2.sublist h
theorem NoDupInodes_tail_sq (l : List InotifyWatch) (h : NoDupInodes l) : NoDupInodes l.tail := NoDupInodes_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupInodes_dropLast_sq (l : List InotifyWatch) (h : NoDupInodes l) : NoDupInodes l.dropLast := NoDupInodes_sl_hh _ _ (List.dropLast_sublist _) h
theorem remWatchByWd_sb_hh (wd0 : Nat) (l : List InotifyWatch) : (remWatchByWd wd0 l).Sublist l := by
  induction l with
  | nil => simp [remWatchByWd]
  | cons a0 t ih => simp only [remWatchByWd]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupWds_remWatchByWd_sq (wd0 : Nat) (l : List InotifyWatch) (h : NoDupWds l) : NoDupWds (remWatchByWd wd0 l) := NoDupWds_sl_hh _ _ (remWatchByWd_sb_hh wd0 l) h
theorem NoDupInodes_remWatchByWd_sq (wd0 : Nat) (l : List InotifyWatch) (h : NoDupInodes l) : NoDupInodes (remWatchByWd wd0 l) := NoDupInodes_sl_hh _ _ (remWatchByWd_sb_hh wd0 l) h
--auto
theorem dl (l : List InotifyEvent) : countOverflow (dropOldest l) ≤ countOverflow l ∧ (l ≠ [] → (dropOldest l).length + 1 = l.length ∧ countOverflow l ≤ countOverflow (dropOldest l) + 1) := by
  induction l with
  | nil => simp [dropOldest, countOverflow]
  | cons a t ih => cases t with
    | nil => simp [dropOldest, countOverflow]; split <;> omega
    | cons b u => have := ih.2 (by simp); have := ih.1; simp only [dropOldest, countOverflow, List.length_cons] at *; refine ⟨by omega, fun _ => by omega⟩
theorem d2 (n : Nat) (l : List InotifyEvent) (h : l.length ≤ n + countOverflow l) (h2 : 1 ≤ n) : (dropOldest l).length ≤ n + countOverflow (dropOldest l) := by
  cases l with
  | nil => simp [dropOldest]
  | cons a t => have := (dl (a :: t)).2 (by simp); omega
--nohint dl
--nohint d2

set_option maxHeartbeats 0 in
theorem step_ok (s : InotifyState) (op : InotifyOp) (h : ValidInotify s) : ValidInotify (stepInotify s op) := by
  simp only [ValidInotify] at h
  cases op <;> (try simp only [stepInotify]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidInotify]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [findWatchByInode, updWatchMask, NoDupWds, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, NoDupWds_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, findWatchByInode_gs, findWatchByInode_gn, NoDupWds_ap_id, NoDupWds_updWatchMask_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, findWatchByInode_pk, NoDupWds_tail_sq, NoDupWds_dropLast_sq]
  · grind [findWatchByInode, updWatchMask, NoDupInodes, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByInode_gs, findWatchByInode_gn, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByInode_pk, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq]
  · grind [findWatchByInode, updWatchMask, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, findWatchByInode_gs, findWatchByInode_gn, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, findWatchByInode_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [findWatchByInode, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_gs, findWatchByInode_gn, findWatchByInode_pk]
  · grind [findWatchByInode, NoDupWds, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, NoDupWds_append, findWatchByInode_gs, findWatchByInode_gn, NoDupWds_ap_id, findWatchByInode_pk, NoDupWds_tail_sq, NoDupWds_dropLast_sq]
  · grind [findWatchByInode, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_gs, findWatchByInode_gn, findWatchByInode_pk]
  · grind [findWatchByInode, NoDupInodes, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, NoDupInodes_append, NoDupInodes_cat_inodeId, findWatchByInode_gs, findWatchByInode_gn, NoDupInodes_ap_id, findWatchByInode_pk, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq]
  · grind [findWatchByInode, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_gs, findWatchByInode_gn, findWatchByInode_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [remWatchByWd, NoDupWds, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupWds_append, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_idn, NoDupWds_ap_id, NoDupWds_remWatchByWd_id, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupWds_remWatchByWd_sq]
  · grind [remWatchByWd, NoDupInodes, remWatchByWd_mem, NoDupInodes_remWatchByWd, NoDupInodes_append, NoDupInodes_cat_inodeId, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_idn, NoDupInodes_ap_id, NoDupInodes_remWatchByWd_id, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupInodes_remWatchByWd_sq]
  · grind [remWatchByWd, remWatchByWd_mem, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_idn]
  · omega
  · omega
  · omega
  · omega
  · grind [findWatchByWd, NoDupWds, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, NoDupWds_append, findWatchByWd_gs, findWatchByWd_gn, NoDupWds_ap_id, findWatchByWd_pk, NoDupWds_tail_sq, NoDupWds_dropLast_sq]
  · grind [findWatchByWd, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, NoDupInodes_append, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, NoDupInodes_ap_id, findWatchByWd_pk, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq]
  · grind [findWatchByWd, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_gs, findWatchByWd_gn, findWatchByWd_pk]
  · grind [findWatchByWd, countOverflow, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, countOverflow_append, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, findWatchByWd_pk]
  · grind [findWatchByWd, countOverflow, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, countOverflow_append, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, findWatchByWd_pk]
  · omega
  · omega
  · grind [findWatchByWd, countOverflow, NoDupWds, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, countOverflow_append, NoDupWds_append, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, NoDupWds_ap_id, findWatchByWd_pk, NoDupWds_tail_sq, NoDupWds_dropLast_sq]
  · grind [findWatchByWd, countOverflow, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, countOverflow_append, NoDupInodes_append, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, NoDupInodes_ap_id, findWatchByWd_pk, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq]
  · grind [findWatchByWd, countOverflow, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, countOverflow_append, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, findWatchByWd_pk]
  · grind [inQOverflowMask, overflowEvent, findWatchByWd, countOverflow, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, countOverflow_append, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, findWatchByWd_pk]
  · grind [inQOverflowMask, overflowEvent, findWatchByWd, countOverflow, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, countOverflow_append, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, findWatchByWd_pk]
  · assumption
  · omega
  · grind [findWatchByWd, NoDupWds, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, NoDupWds_append, findWatchByWd_gs, findWatchByWd_gn, NoDupWds_ap_id, findWatchByWd_pk, NoDupWds_tail_sq, NoDupWds_dropLast_sq]
  · grind [findWatchByWd, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, NoDupInodes_append, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, NoDupInodes_ap_id, findWatchByWd_pk, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq]
  · grind [findWatchByWd, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_gs, findWatchByWd_gn, findWatchByWd_pk]
  · grind [findWatchByWd, countOverflow, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, countOverflow_append, findWatchByWd_gs, findWatchByWd_gn, countOverflow_app_add, findWatchByWd_pk]
  · assumption
  · omega
  · omega
  · grind [NoDupWds, NoDupWds_append, NoDupWds_ap_id, NoDupWds_tail_sq, NoDupWds_dropLast_sq]
  · grind [NoDupInodes, NoDupInodes_append, NoDupInodes_cat_inodeId, NoDupInodes_ap_id, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq]
  · grind []
  · exact Nat.le_trans (dl _).1 h.2.2.2.2.2.1
  · exact d2 _ _ h.2.2.2.2.2.2 h.1
theorem run_ok (ops : List InotifyOp) : ∀ s, ValidInotify s → ValidInotify (runInotify s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidInotify, initInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]; done) | grind [ValidInotify, initInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq] | (simp [ValidInotify, initInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]; omega))
  · (simp_all [inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, initInotify, stepInotify, runInotify, NoDupWds, NoDupInodes, ValidInotify, inotifyWitnessTrace, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]; done)
  · grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]
  · grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]
  · grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]
  · ((try simp only [stepInotify]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq])
  · grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]
  · ((try simp only [stepInotify]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq])
  · ((try simp only [stepInotify]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq])
  · ((try simp only [stepInotify]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq])
  · ((try simp only [stepInotify]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq])
  · grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq]
  · ((try simp only [stepInotify]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidInotify, stepInotify, inQOverflowMask, overflowEvent, findWatchByWd, findWatchByInode, updWatchMask, remWatchByWd, countOverflow, dropOldest, NoDupWds, NoDupInodes, findWatchByWd_mem, findWatchByWd_none, findWatchByWd_isNone, findWatchByWd_uniq, remWatchByWd_len, findWatchByInode_mem, findWatchByInode_none, findWatchByInode_isNone, findWatchByInode_uniq, remWatchByWd_mem, NoDupWds_remWatchByWd, remWatchByWd_ne, NoDupInodes_remWatchByWd, countOverflow_append, NoDupWds_append, NoDupInodes_append, updWatchMask_len_le, updWatchMask_len_eq, updWatchMask_key, NoDupInodes_updWatchMask_p, NoDupInodes_cat_inodeId, findWatchByWd_gs, findWatchByWd_gn, findWatchByInode_gs, findWatchByInode_gn, remWatchByWd_gm, remWatchByWd_gk, remWatchByWd_findWatchByWd_gl, countOverflow_app_add, remWatchByWd_idn, remWatchByWd_findWatchByWd_l, NoDupWds_ap_id, NoDupWds_updWatchMask_id, NoDupWds_remWatchByWd_id, NoDupInodes_ap_id, NoDupInodes_updWatchMask_id, NoDupInodes_remWatchByWd_id, updWatchMask_yw, updWatchMask_findWatchByInode_fs, updWatchMask_findWatchByInode_fo, updWatchMask_NoDupInodes_yk, findWatchByWd_pk, findWatchByInode_pk, remWatchByWd_NoDupWds_ri, NoDupWds_tail_sq, NoDupWds_dropLast_sq, NoDupInodes_tail_sq, NoDupInodes_dropLast_sq, NoDupWds_remWatchByWd_sq, NoDupInodes_remWatchByWd_sq])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
