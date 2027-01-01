/-
  AutoPrize (autoprize.org), problem linux-fs-ocfs2-dlm-lock-compat-convert-queue-master-excl
  Accepted 2026-12-31, proof id 60140, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findLock_mem (k : Nat) (l : List DlmLock) (e : DlmLock) (h : findLock k l = some e) : e ∈ l ∧ e.lockId = k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_none (k : Nat) (l : List DlmLock) (h : findLock k l = none) : ∀ e ∈ l, e.lockId ≠ k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_isNone (k : Nat) (l : List DlmLock) (h : (findLock k l).isSome = false) : findLock k l = none := by
  induction l <;> first | grind [findLock, Option.isSome] | grind (splits := 20) [findLock, Option.isSome, Option.isSome]
theorem findLock_uniq (l : List DlmLock) (e : DlmLock) (hn : NoDupLockIds l) (h : e ∈ l) : findLock e.lockId l = some e := by
  induction l <;> first | grind [findLock, NoDupLockIds] | grind (splits := 20) [findLock, NoDupLockIds, Option.isSome]
theorem removeLock_len (k : Nat) (l : List DlmLock) (e : DlmLock) (h : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l <;> first | grind [findLock, removeLock] | grind (splits := 20) [findLock, removeLock, Option.isSome]
theorem removeLock_mem (k : Nat) (l : List DlmLock) (x : DlmLock) (h : x ∈ removeLock k l) : x ∈ l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem NoDupLockIds_removeLock (k : Nat) (l : List DlmLock) (h : NoDupLockIds l) : NoDupLockIds (removeLock k l) := by
  induction l <;> first | grind [removeLock, NoDupLockIds, removeLock_mem] | grind (splits := 20) [removeLock, NoDupLockIds, removeLock_mem, Option.isSome]
theorem removeLock_ne (k : Nat) (l : List DlmLock) (x : DlmLock) (hn : NoDupLockIds l) (h : x ∈ removeLock k l) : x.lockId ≠ k := by
  induction l <;> first | grind [removeLock, NoDupLockIds, removeLock_mem] | grind (splits := 20) [removeLock, NoDupLockIds, removeLock_mem, Option.isSome]
theorem NoDupLockIds_append (l : List DlmLock) (a : DlmLock) (h : NoDupLockIds l) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupLockIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupLockIds] | grind (splits := 20) [NoDupLockIds, Option.isSome]
theorem NoDupLockIds_cat_lockId (l m : List DlmLock) : NoDupLockIds (l ++ m) ↔ NoDupLockIds l ∧ NoDupLockIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.lockId ≠ y.lockId := by
  induction l <;> first | grind [NoDupLockIds] | grind (splits := 20) [NoDupLockIds, Option.isSome]
theorem findLock_gs (lid : Nat) (l : List DlmLock) (x : DlmLock) (h : findLock lid l = some x) : x ∈ l ∧ (x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_gn (lid : Nat) (l : List DlmLock) (h : findLock lid l = none) : ∀ x ∈ l, ¬(x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem removeLock_gm (lid : Nat) (l : List DlmLock) (x : DlmLock) (h : x ∈ removeLock lid l) : x ∈ l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_gk (lid : Nat) (l : List DlmLock) (x : DlmLock) (h : x ∈ l) (hc : ¬(x.lockId == lid)) : x ∈ removeLock lid l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_findLock_gl (lid : Nat) (l : List DlmLock) (h : (findLock lid l).isSome = true) : (removeLock lid l).length + 1 = l.length := by
  induction l <;> first | grind [removeLock, findLock, Option.isSome] | grind (splits := 20) [removeLock, findLock, Option.isSome, Option.isSome]
theorem compatWithAll_ga (m : LockMode) (l : List DlmLock) : compatWithAll m l = true ↔ ∀ x ∈ l, (modeCompat m x.grantedMode) := by
  induction l <;> first | grind [compatWithAll] | grind (splits := 20) [compatWithAll, Option.isSome]
theorem removeLock_idn (k : Nat) (l : List DlmLock) (h : ∀ e ∈ l, e.lockId ≠ k) : removeLock k l = l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_findLock_l (k : Nat) (l : List DlmLock) (e : DlmLock) (h : NoDupLockIds l) (h2 : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupLockIds, removeLock, findLock, removeLock_idn] | grind (splits := 20) [NoDupLockIds, removeLock, findLock, removeLock_idn, Option.isSome]
theorem NoDupLockIds_n_hh (l : List DlmLock) : (NoDupLockIds l) ↔ (l.map (·.lockId)).Nodup := by
  induction l with
  | nil => simp [NoDupLockIds]
  | cons a0 t ih => simp only [NoDupLockIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupLockIds_ap_id (a : DlmLock) (l : List DlmLock) (h : NoDupLockIds l) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupLockIds (l ++ [a]) := by
  rw [NoDupLockIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeLock_lockId_s_hh (lid : Nat) (l : List DlmLock) : ((removeLock lid l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih =>
    simp only [removeLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLockIds_removeLock_id (lid : Nat) (l : List DlmLock) (h : NoDupLockIds l) : NoDupLockIds (removeLock lid l) := by
  rw [NoDupLockIds_n_hh] at h ⊢; exact h.sublist (removeLock_lockId_s_hh lid l)
theorem removeLock_grantedMode_s_hh (lid : Nat) (l : List DlmLock) : ((removeLock lid l).map (·.grantedMode)).Sublist (l.map (·.grantedMode)) := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih =>
    simp only [removeLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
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
theorem NoDupLockIds_DlmLock_lockId_uq_hh (l : List DlmLock) (hn : NoDupLockIds l) (x y : DlmLock) (hx : x ∈ l) (hy : y ∈ l) (e : x.lockId = y.lockId) : x = y := by
  rw [NoDupLockIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findLock_pk_hh (lid0 : Nat) (l : List DlmLock) (e : DlmLock) (h : findLock lid0 l = some e) : e ∈ l ∧ (e.lockId == lid0) := by
  induction l generalizing e with
  | nil => simp [findLock] at h
  | cons a0 t ih => first | grind [findLock] | (simp only [findLock] at h; (repeat' split at h) <;> grind)
grind_pattern findLock_pk_hh => findLock lid0 l, some e
theorem findLock_pk (lid0 : Nat) (l : List DlmLock) (e : DlmLock) (h : findLock lid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findLock] at h
  | cons a0 t ih => first | grind [findLock] | (simp only [findLock] at h; (repeat' split at h) <;> grind)
theorem removeLock_rz_hh (lid0 : Nat) (l : List DlmLock) (h : ∀ y ∈ l, y.lockId ≠ lid0) : removeLock lid0 l = l := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeLock, *]
theorem removeLock_rk_hh (lid0 : Nat) (l : List DlmLock) (hn : (l.map (·.lockId)).Nodup) (x : DlmLock) : x ∈ removeLock lid0 l ↔ x ∈ l ∧ x.lockId ≠ lid0 := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeLock_rz_hh lid0 t; have hm : ∀ y ∈ t, y.lockId ≠ a0.lockId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.lockId = lid0
    · have w := hz (by rw [← c]; exact hm); simp [removeLock, c, w]; grind
    · simp [removeLock, c, i]; grind
theorem List_length_removeLock_rm_hh  (lid0 : Nat) (l : List DlmLock) (e : DlmLock) (hn : (l.map (·.lockId)).Nodup) (hm : e ∈ l) (hk : e.lockId = lid0) : List.length  (removeLock lid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeLock_rz_hh lid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeLock, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.lockId = lid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeLock, List.length_cons, c] at *; omega
theorem removeLock_NoDupLockIds_ri (lid0 : Nat) (l : List DlmLock) (hn : NoDupLockIds l) (x : DlmLock) (h : x ∈ removeLock lid0 l) : x ∈ l ∧ x.lockId ≠ lid0 := by
  rw [NoDupLockIds_n_hh] at hn; exact (removeLock_rk_hh _ l hn x).1 h
theorem List_length_removeLock_NoDupLockIds_rp_hh  (lid0 : Nat) (l : List DlmLock) (e : DlmLock) (hn : NoDupLockIds l) (hm : e ∈ l) (hk : e.lockId = lid0) : List.length  (removeLock lid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupLockIds_n_hh] at hn; exact List_length_removeLock_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeLock_NoDupLockIds_rp_hh => List.length  (removeLock lid0 l), e ∈ l
theorem NoDupLockIds_pw_hh (l : List DlmLock) : NoDupLockIds l ↔ l.Pairwise (fun uu vv => uu.lockId ≠ vv.lockId) := by
  induction l with
  | nil => simp [NoDupLockIds]
  | cons a t ih => first | (simp only [NoDupLockIds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupLockIds]
    | cons c u =>
      simp only [NoDupLockIds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupLockIds_sl_hh (l m : List DlmLock) (h : m.Sublist l) (h2 : NoDupLockIds l) : NoDupLockIds m := by
  rw [NoDupLockIds_pw_hh] at *; exact h2.sublist h
theorem NoDupLockIds_tail_sq (l : List DlmLock) (h : NoDupLockIds l) : NoDupLockIds l.tail := NoDupLockIds_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupLockIds_dropLast_sq (l : List DlmLock) (h : NoDupLockIds l) : NoDupLockIds l.dropLast := NoDupLockIds_sl_hh _ _ (List.dropLast_sublist _) h
theorem PairwiseCompat_pw_hh (l : List DlmLock) : PairwiseCompat l ↔ l.Pairwise (fun uu vv => modeCompat uu.grantedMode vv.grantedMode = true) := by
  induction l with
  | nil => simp [PairwiseCompat]
  | cons a t ih => first | (simp only [PairwiseCompat, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [PairwiseCompat]
    | cons c u =>
      simp only [PairwiseCompat] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem PairwiseCompat_sl_hh (l m : List DlmLock) (h : m.Sublist l) (h2 : PairwiseCompat l) : PairwiseCompat m := by
  rw [PairwiseCompat_pw_hh] at *; exact h2.sublist h
theorem PairwiseCompat_tail_sq (l : List DlmLock) (h : PairwiseCompat l) : PairwiseCompat l.tail := PairwiseCompat_sl_hh _ _ (List.tail_sublist _) h
theorem PairwiseCompat_dropLast_sq (l : List DlmLock) (h : PairwiseCompat l) : PairwiseCompat l.dropLast := PairwiseCompat_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeLock_sb_hh (lid0 : Nat) (l : List DlmLock) : (removeLock lid0 l).Sublist l := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih => simp only [removeLock]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupLockIds_removeLock_sq (lid0 : Nat) (l : List DlmLock) (h : NoDupLockIds l) : NoDupLockIds (removeLock lid0 l) := NoDupLockIds_sl_hh _ _ (removeLock_sb_hh lid0 l) h
theorem PairwiseCompat_removeLock_sq (lid0 : Nat) (l : List DlmLock) (h : PairwiseCompat l) : PairwiseCompat (removeLock lid0 l) := PairwiseCompat_sl_hh _ _ (removeLock_sb_hh lid0 l) h
--auto
def MC (a b : LockMode) : Prop := modeCompat a b = true
theorem ms (a b : LockMode) (h : MC a b) : MC b a := by cases a <;> cases b <;> first | exact h | rfl
theorem pc (l : List DlmLock) : PairwiseCompat l ↔ (l.map (fun x => x.grantedMode)).Pairwise MC := by
  induction l with
  | nil => simp [PairwiseCompat]
  | cons a t ih => simp only [PairwiseCompat, List.map_cons, List.pairwise_cons, ih, List.forall_mem_map]; exact Iff.rfl
theorem cw (m : LockMode) (l : List DlmLock) (h : compatWithAll m l = true) : ∀ x ∈ l, MC m x.grantedMode := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [compatWithAll, Bool.and_eq_true] at h; intro x hx; rcases List.mem_cons.1 hx with g | g
                   · rw [g]; exact h.1
                   · exact ih h.2 x g
theorem rp (k : Nat) (l : List DlmLock) (c : DlmLock) (h : findLock k l = some c) : l.Perm (c :: removeLock k l) := by
  induction l with
  | nil => simp [findLock] at h
  | cons a t ih => simp only [findLock] at h; simp only [removeLock]; split at h
                   · rename_i d; cases h; rw [if_pos d]
                   · rename_i d; rw [if_neg d]; exact ((ih h).cons a).trans (List.Perm.swap _ _ _)
theorem rs (k : Nat) (l : List DlmLock) : (removeLock k l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeLock]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons a
theorem ad (g r : List DlmLock) (l : DlmLock) (h : PairwiseCompat (g ++ r)) (c : ∀ x ∈ g ++ r, MC l.grantedMode x.grantedMode) : PairwiseCompat (g ++ [l] ++ r) := by
  rw [pc] at h ⊢
  have p : (g ++ [l] ++ r).Perm (l :: (g ++ r)) := by rw [List.append_assoc]; exact List.perm_middle
  refine ((p.map _).pairwise_iff (fun {x y} q => ms x y q)).2 ?_
  rw [List.map_cons, List.pairwise_cons]; refine ⟨fun x hx => ?_, h⟩; obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; rw [← y2]; exact c y y1
theorem pw (l : List DlmLock) (h : PairwiseCompat l) (a b : DlmLock) (ha : a ∈ l) (hb : b ∈ l) (n : a.lockId ≠ b.lockId) : MC a.grantedMode b.grantedMode := by
  induction l with
  | nil => simp at ha
  | cons c t ih => rcases List.mem_cons.1 ha with p | p <;> rcases List.mem_cons.1 hb with q | q
                   · rw [p, q] at n; exact absurd rfl n
                   · rw [p]; exact h.1 b q
                   · rw [q]; exact ms _ _ (h.1 a p)
                   · exact ih h.2 p q
--nohint MC
--nohint ms
--nohint pc
--nohint cw
--nohint rp
--nohint rs
--nohint ad
--nohint pw

set_option maxHeartbeats 0 in
theorem step_ok (s : DlmLockres) (op : DlmOp) (h : ValidDlm s) : ValidDlm (stepDlm s op) := by
  simp only [ValidDlm] at h
  cases op <;> (try simp only [stepDlm]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDlm]); (repeat' apply And.intro)))
  · grind [findLock, lockExists, compatWithAll, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, NoDupLockIds_ap_id, findLock_pk, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq]
  · rename_i c; simp at c; refine ad _ _ _ h.2.1 (fun x hx => ?_); rw [c.1.1, List.append_nil] at hx; exact cw _ _ c.2 x hx
  · grind [findLock, lockExists, compatWithAll, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [findLock, lockExists, compatWithAll, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [findLock, lockExists, compatWithAll, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [findLock, lockExists, compatWithAll, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, NoDupLockIds_ap_id, findLock_pk, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq]
  · grind [findLock, lockExists, compatWithAll, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq]
  · grind [findLock, lockExists, compatWithAll, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [findLock, lockExists, compatWithAll, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [findLock, lockExists, compatWithAll, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [findLock, removeLock, NoDupLockIds, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, NoDupLockIds_removeLock_sq]
  · rename_i k m _ _ l e; have q := h.2.1; have p := rp _ _ _ e; rw [pc] at q ⊢
    refine (List.Perm.pairwise_iff (fun {x y} q => ms x y q) ?_).1 q
    have a : (s.granted ++ s.converting).Perm (removeLock k s.granted ++ s.converting ++ [l]) := (p.append_right s.converting).trans (List.perm_append_singleton _ _).symm
    have b := a.map (fun x : DlmLock => x.grantedMode); rw [← List.append_assoc]; simpa using b
  · grind [findLock, removeLock, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, removeLock_idn, findLock_pk]
  · grind [findLock, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [findLock, findLock_mem, findLock_none, findLock_isNone, findLock_gs, findLock_gn, findLock_pk]
  · grind [removeLock, NoDupLockIds, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, removeLock_gm, removeLock_gk, removeLock_idn, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, NoDupLockIds_removeLock_sq]
  · have q := h.2.1; rw [pc] at q ⊢; exact q.sublist (((rs _ _).append (rs _ _)).map _)
  · grind [removeLock, removeLock_mem, removeLock_gm, removeLock_gk, removeLock_idn]
  · grind [removeLock, removeLock_mem, removeLock_gm, removeLock_gk, removeLock_idn]
  · grind [removeLock, removeLock_mem, removeLock_gm, removeLock_gk, removeLock_idn]
  · (simp_all [Option.isSome] <;> grind [compatWithAll, NoDupLockIds, findLock_uniq, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, NoDupLockIds_removeLock_sq])
  · have q := h.2.1; rename_i e _ _ _ c; rw [e] at q
    refine ad _ _ _ ?_ (cw _ _ c); rw [pc] at q ⊢; exact q.sublist (((List.Sublist.refl _).append (List.sublist_cons_self _ _)).map _)
  · grind [compatWithAll]
  · grind [compatWithAll]
  · grind [compatWithAll]
  · grind [compatWithAll, NoDupLockIds, NoDupLockIds_append, NoDupLockIds_cat_lockId, NoDupLockIds_ap_id, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq]
  · rename_i e _ _ _ _ _ _ _ c; refine ad _ _ _ h.2.1 (fun x hx => ?_); rw [e, List.append_nil] at hx; exact cw _ _ c x hx
  · grind [compatWithAll]
  · grind [compatWithAll]
  · grind [compatWithAll]
theorem run_ok (ops : List DlmOp) : ∀ s, ValidDlm s → ValidDlm (runDlm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (masterNode : Nat) : ValidDlm (initDlm masterNode) := by
  first | (simp [ValidDlm, initDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]; done) | grind [ValidDlm, initDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq] | (simp [ValidDlm, initDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]; omega)
theorem reach_ok (masterNode : Nat) (ops : List DlmOp) : ValidDlm (runDlm (initDlm masterNode) ops) := run_ok ops _ (init_ok masterNode)
grind_pattern reach_ok => runDlm (initDlm masterNode) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDlm, initDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]; done) | grind [ValidDlm, initDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq] | (simp [ValidDlm, initDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]; omega))
  · rename_i s a b v ha hb n e; have q := pw _ v.2.1 a b ha hb n; rw [e] at q; revert q; cases b.grantedMode <;> simp [MC, modeCompat]
  · grind [ValidDlm, stepDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]
  · (simp_all [modeCompat, findLock, removeLock, lockExists, compatWithAll, initDlm, stepDlm, runDlm, NoDupLockIds, PairwiseCompat, ValidDlm, dlmWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]; done)
  · (simp_all [modeCompat, findLock, removeLock, lockExists, compatWithAll, initDlm, stepDlm, runDlm, NoDupLockIds, PairwiseCompat, ValidDlm, dlmWitnessTrace, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]; done)
  · grind [ValidDlm, stepDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]
  · grind [ValidDlm, stepDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]
  · grind [ValidDlm, stepDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]
  · grind [ValidDlm, stepDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]
  · grind [ValidDlm, stepDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]
  · grind [ValidDlm, stepDlm, modeCompat, findLock, removeLock, lockExists, compatWithAll, NoDupLockIds, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, findLock_uniq, removeLock_len, removeLock_mem, NoDupLockIds_removeLock, removeLock_ne, NoDupLockIds_append, NoDupLockIds_cat_lockId, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, compatWithAll_ga, removeLock_idn, removeLock_findLock_l, NoDupLockIds_ap_id, NoDupLockIds_removeLock_id, findLock_pk, removeLock_NoDupLockIds_ri, NoDupLockIds_tail_sq, NoDupLockIds_dropLast_sq, PairwiseCompat_tail_sq, PairwiseCompat_dropLast_sq, NoDupLockIds_removeLock_sq, PairwiseCompat_removeLock_sq]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
