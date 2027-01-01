/-
  AutoPrize (autoprize.org), problem linux-net-xt-connlimit-prefix-cap-fsm
  Accepted 2026-12-31, proof id 60009, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeCid_mem (k : Nat) (l : List ConnEntry) (x : ConnEntry) (h : x ∈ removeCid k l) : x ∈ l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_f (k : Nat) (l : List Nat) (h : hasId k l = false) : k ∉ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app (k : Nat) (l m : List Nat) : hasId k (l ++ m) = (hasId k l || hasId k m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem filterUnexpired_len_le (now : Nat) (l : List ConnEntry) : (filterUnexpired now l).length ≤ l.length := by
  induction l <;> first | grind [filterUnexpired] | grind (splits := 20) [filterUnexpired, Option.isSome]
theorem filterUnexpired_sub (now : Nat) (l : List ConnEntry) (x : ConnEntry) (h : x ∈ filterUnexpired now l) : x ∈ l := by
  induction l <;> first | grind [filterUnexpired] | grind (splits := 20) [filterUnexpired, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem allUnexpired_cat (k : Nat) (l m : List ConnEntry) : allUnexpired k (l ++ m) ↔ allUnexpired k l ∧ allUnexpired k m := by
  induction l <;> first | grind [allUnexpired] | grind (splits := 20) [allUnexpired, Option.isSome]
theorem allUnexpired_removeCid_p (k : Nat) (q : Nat) (l : List ConnEntry) (h : allUnexpired k l) : allUnexpired k (removeCid q l) := by
  induction l <;> first | grind [allUnexpired, removeCid] | grind (splits := 20) [allUnexpired, removeCid, Option.isSome]
theorem allUnexpired_filterUnexpired_p (k : Nat) (q : Nat) (l : List ConnEntry) (h : allUnexpired k l) : allUnexpired k (filterUnexpired q l) := by
  induction l <;> first | grind [allUnexpired, filterUnexpired] | grind (splits := 20) [allUnexpired, filterUnexpired, Option.isSome]
theorem allUnexpired_ge_expiry (k : Nat) (l : List ConnEntry) (e : ConnEntry) (h : allUnexpired k l) (hm : e ∈ l) : k ≤ e.expiry := by
  induction l <;> first | grind [allUnexpired] | grind (splits := 20) [allUnexpired, Option.isSome]
theorem removeCid_gm (cid : Nat) (l : List ConnEntry) (x : ConnEntry) (h : x ∈ removeCid cid l) : x ∈ l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem removeCid_gk (cid : Nat) (l : List ConnEntry) (x : ConnEntry) (h : x ∈ l) (hc : ¬(x.cid == cid)) : x ∈ removeCid cid l := by
  induction l <;> first | grind [removeCid] | grind (splits := 20) [removeCid, Option.isSome]
theorem allUnexpired_gp (now : Nat) (l : List ConnEntry) : allUnexpired now l ↔ ∀ x ∈ l, (now < x.expiry) := by
  induction l <;> first | grind [allUnexpired] | grind (splits := 20) [allUnexpired, Option.isSome]
theorem filterUnexpired_gm (now : Nat) (l : List ConnEntry) (x : ConnEntry) (h : x ∈ filterUnexpired now l) : x ∈ l := by
  induction l <;> first | grind [filterUnexpired] | grind (splits := 20) [filterUnexpired, Option.isSome]
theorem filterUnexpired_gi (now : Nat) (l : List ConnEntry) (x : ConnEntry) : x ∈ filterUnexpired now l ↔ x ∈ l ∧ (now < x.expiry) := by
  induction l <;> first | grind [filterUnexpired] | grind (splits := 20) [filterUnexpired, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem countPrefix_app_add (k : Nat) (l m : List ConnEntry) : countPrefix k (l ++ m) = countPrefix k l + countPrefix k m := by
  induction l <;> first | grind [countPrefix] | grind (splits := 20) [countPrefix, Option.isSome]
theorem countExpired_app_add (now : Nat) (l m : List ConnEntry) : countExpired now (l ++ m) = countExpired now l + countExpired now m := by
  induction l <;> first | grind [countExpired] | grind (splits := 20) [countExpired, Option.isSome]
theorem countUnexpiredPrefix_app_add (now k : Nat) (l m : List ConnEntry) : countUnexpiredPrefix now k (l ++ m) = countUnexpiredPrefix now k l + countUnexpiredPrefix now k m := by
  induction l <;> first | grind [countUnexpiredPrefix] | grind (splits := 20) [countUnexpiredPrefix, Option.isSome]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
theorem connIds_i_hh (l : List ConnEntry) : connIds l = l.map (·.cid) := by
  induction l <;> simp_all [connIds]
theorem noDupNat_connIds_ap_id (a : ConnEntry) (l : List ConnEntry) (h : noDupNat (connIds l)) (h2 : ∀ x ∈ l, x.cid ≠ a.cid) : noDupNat (connIds (l ++ [a])) := by
  rw [connIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeCid_cid_s_hh (cid : Nat) (l : List ConnEntry) : ((removeCid cid l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [removeCid]
  | cons a0 t ih =>
    simp only [removeCid, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_connIds_removeCid_id (cid : Nat) (l : List ConnEntry) (h : noDupNat (connIds l)) : noDupNat (connIds (removeCid cid l)) := by
  rw [connIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (removeCid_cid_s_hh cid l)
theorem filterUnexpired_cid_s_hh (now : Nat) (l : List ConnEntry) : ((filterUnexpired now l).map (·.cid)).Sublist (l.map (·.cid)) := by
  induction l with
  | nil => simp [filterUnexpired]
  | cons a0 t ih =>
    simp only [filterUnexpired, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_connIds_filterUnexpired_id (now : Nat) (l : List ConnEntry) (h : noDupNat (connIds l)) : noDupNat (connIds (filterUnexpired now l)) := by
  rw [connIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (filterUnexpired_cid_s_hh now l)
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
theorem noDupNat_ConnEntry_cid_uq_hh (l : List ConnEntry) (hn : noDupNat (l.map (·.cid))) (x y : ConnEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.cid = y.cid) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_ConnEntry_cid_ax_hh (l : List ConnEntry) (a : ConnEntry) (hn : noDupNat (l.map (·.cid))) (h : ∀ y ∈ l, y.cid ≠ a.cid) : noDupNat ((l ++ [a]).map (·.cid)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem countPrefix_ml_hh (k0 : Nat) (l : List ConnEntry) (e : ConnEntry) (h : e ∈ l) : countPrefix k0 [e] ≤ countPrefix k0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countPrefix]; omega
                    · have := ih g; simp only [countPrefix] at *; omega
grind_pattern countPrefix_ml_hh => countPrefix k0 l, e ∈ l
theorem countExpired_ml_hh (now0 : Nat) (l : List ConnEntry) (e : ConnEntry) (h : e ∈ l) : countExpired now0 [e] ≤ countExpired now0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countExpired]; omega
                    · have := ih g; simp only [countExpired] at *; omega
grind_pattern countExpired_ml_hh => countExpired now0 l, e ∈ l
theorem countUnexpiredPrefix_ml_hh (now0 k0 : Nat) (l : List ConnEntry) (e : ConnEntry) (h : e ∈ l) : countUnexpiredPrefix now0 k0 [e] ≤ countUnexpiredPrefix now0 k0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countUnexpiredPrefix]; omega
                    · have := ih g; simp only [countUnexpiredPrefix] at *; omega
grind_pattern countUnexpiredPrefix_ml_hh => countUnexpiredPrefix now0 k0 l, e ∈ l
theorem removeCid_rz_hh (cid0 : Nat) (l : List ConnEntry) (h : ∀ y ∈ l, y.cid ≠ cid0) : removeCid cid0 l = l := by
  induction l with
  | nil => simp [removeCid]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeCid, *]
theorem removeCid_rk_hh (cid0 : Nat) (l : List ConnEntry) (hn : (l.map (·.cid)).Nodup) (x : ConnEntry) : x ∈ removeCid cid0 l ↔ x ∈ l ∧ x.cid ≠ cid0 := by
  induction l with
  | nil => simp [removeCid]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeCid_rz_hh cid0 t; have hm : ∀ y ∈ t, y.cid ≠ a0.cid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.cid = cid0
    · have w := hz (by rw [← c]; exact hm); simp [removeCid, c, w]; grind
    · simp [removeCid, c, i]; grind
theorem countPrefix_removeCid_rm_hh (k0 : Nat) (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : countPrefix k0 (removeCid cid0 l) + countPrefix k0 [e] = countPrefix k0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeCid_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeCid, countPrefix, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeCid, countPrefix, c] at *; omega
theorem countExpired_removeCid_rm_hh (now0 : Nat) (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : countExpired now0 (removeCid cid0 l) + countExpired now0 [e] = countExpired now0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeCid_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeCid, countExpired, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeCid, countExpired, c] at *; omega
theorem countUnexpiredPrefix_removeCid_rm_hh (now0 k0 : Nat) (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : countUnexpiredPrefix now0 k0 (removeCid cid0 l) + countUnexpiredPrefix now0 k0 [e] = countUnexpiredPrefix now0 k0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeCid_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeCid, countUnexpiredPrefix, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeCid, countUnexpiredPrefix, c] at *; omega
theorem List_length_removeCid_rm_hh  (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : (l.map (·.cid)).Nodup) (hm : e ∈ l) (hk : e.cid = cid0) : List.length  (removeCid cid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeCid_rz_hh cid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeCid, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.cid = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeCid, List.length_cons, c] at *; omega
theorem removeCid_noDupNat_ri (cid0 : Nat) (l : List ConnEntry) (hn : noDupNat (l.map (·.cid))) (x : ConnEntry) (h : x ∈ removeCid cid0 l) : x ∈ l ∧ x.cid ≠ cid0 := by
  rw [noDupNat_n_hh] at hn; exact (removeCid_rk_hh _ l hn x).1 h
theorem countPrefix_removeCid_noDupNat_rp_hh (k0 : Nat) (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : noDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : countPrefix k0 (removeCid cid0 l) + countPrefix k0 [e] = countPrefix k0 l := by
  rw [noDupNat_n_hh] at hn; exact countPrefix_removeCid_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countPrefix_removeCid_noDupNat_rp_hh => countPrefix k0 (removeCid cid0 l), e ∈ l
theorem countExpired_removeCid_noDupNat_rp_hh (now0 : Nat) (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : noDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : countExpired now0 (removeCid cid0 l) + countExpired now0 [e] = countExpired now0 l := by
  rw [noDupNat_n_hh] at hn; exact countExpired_removeCid_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countExpired_removeCid_noDupNat_rp_hh => countExpired now0 (removeCid cid0 l), e ∈ l
theorem countUnexpiredPrefix_removeCid_noDupNat_rp_hh (now0 k0 : Nat) (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : noDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : countUnexpiredPrefix now0 k0 (removeCid cid0 l) + countUnexpiredPrefix now0 k0 [e] = countUnexpiredPrefix now0 k0 l := by
  rw [noDupNat_n_hh] at hn; exact countUnexpiredPrefix_removeCid_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countUnexpiredPrefix_removeCid_noDupNat_rp_hh => countUnexpiredPrefix now0 k0 (removeCid cid0 l), e ∈ l
theorem List_length_removeCid_noDupNat_rp_hh  (cid0 : Nat) (l : List ConnEntry) (e : ConnEntry) (hn : noDupNat (l.map (·.cid))) (hm : e ∈ l) (hk : e.cid = cid0) : List.length  (removeCid cid0 l) + List.length  [e] = List.length  l := by
  rw [noDupNat_n_hh] at hn; exact List_length_removeCid_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeCid_noDupNat_rp_hh => List.length  (removeCid cid0 l), e ∈ l
theorem countPrefix_removeCid_lx_hh (k1 : Nat) (cid0 : Nat) (l : List ConnEntry) : countPrefix k1 (removeCid cid0 l) ≤ countPrefix k1 l := by
  induction l with
  | nil => simp [removeCid, countPrefix]
  | cons a0 t ih => simp only [removeCid, countPrefix]; (repeat' split) <;> simp_all [countPrefix] <;> omega
grind_pattern countPrefix_removeCid_lx_hh => countPrefix k1 (removeCid cid0 l)
theorem countPrefix_filterUnexpired_lx_hh (k1 : Nat) (now0 : Nat) (l : List ConnEntry) : countPrefix k1 (filterUnexpired now0 l) ≤ countPrefix k1 l := by
  induction l with
  | nil => simp [filterUnexpired, countPrefix]
  | cons a0 t ih => simp only [filterUnexpired, countPrefix]; (repeat' split) <;> simp_all [countPrefix] <;> omega
grind_pattern countPrefix_filterUnexpired_lx_hh => countPrefix k1 (filterUnexpired now0 l)
theorem countExpired_filterUnexpired_cc_hh (now0 : Nat) (l : List ConnEntry) : (filterUnexpired now0 l).length + countExpired now0 l = l.length := by
  induction l with
  | nil => simp [filterUnexpired, countExpired]
  | cons a0 t ih => simp only [filterUnexpired, countExpired]; (repeat' split) <;> simp_all [countExpired] <;> omega
grind_pattern countExpired_filterUnexpired_cc_hh => (filterUnexpired now0 l).length
--auto
theorem cu (now k : Nat) (l : List ConnEntry) : countPrefix k (filterUnexpired now l) = countUnexpiredPrefix now k l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [filterUnexpired, countUnexpiredPrefix]; split <;> grind [countPrefix]
theorem hc (k : Nat) (l : List ConnEntry) (h : hasId k (connIds l) = true) : (removeCid k l).length + 1 = l.length := by
  induction l with
  | nil => simp [connIds, hasId] at h
  | cons a t ih => simp only [connIds, hasId] at h; simp only [removeCid]; grind
--nohint cu


set_option maxHeartbeats 0 in
theorem step_ok (s : ConnlimitState) (op : ConnlimitOp) (h : ValidConnlimit s) : ValidConnlimit (stepConnlimit s op) := by
  simp only [ValidConnlimit] at h
  cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidConnlimit]); (repeat' apply And.intro)))
  · omega
  · grind [hasId, connIds, countPrefix, hasId_iff, hasId_f, hasId_app, hasId_mt, hasId_app_or, countPrefix_app_add]
  · grind [hasId, noDupNat, connIds, countPrefix, hasId_iff, hasId_f, hasId_app, noDupNat_cat, hasId_mt, hasId_app_or, countPrefix_app_add, noDupNat_connIds_ap_id]
  · grind [hasId, connIds, countPrefix, hasId_iff, hasId_f, hasId_app, hasId_mt, hasId_app_or, countPrefix_app_add]
  · grind [hasId, connIds, countPrefix, allUnexpired, hasId_iff, hasId_f, hasId_app, allUnexpired_cat, allUnexpired_ge_expiry, allUnexpired_gp, hasId_mt, hasId_app_or, countPrefix_app_add]
  · grind [hasId, connIds, countPrefix, hasId_iff, hasId_f, hasId_app, hasId_mt, hasId_app_or, countPrefix_app_add]
  · grind [hasId, connIds, countPrefix, hasId_iff, hasId_f, hasId_app, hasId_mt, hasId_app_or, countPrefix_app_add]
  · omega
  · grind [hasId, noDupNat, connIds, removeCid, removeCid_mem, hasId_iff, hasId_f, hasId_app, noDupNat_cat, removeCid_gm, removeCid_gk, hasId_mt, hasId_app_or, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, removeCid_noDupNat_ri, hc]
  · grind [hasId, connIds, removeCid, allUnexpired, removeCid_mem, hasId_iff, hasId_f, hasId_app, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, hasId_mt, hasId_app_or, hc]
  · grind [hasId, connIds, removeCid, countPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, removeCid_gm, removeCid_gk, hasId_mt, hasId_app_or, countPrefix_app_add, hc]
  · grind [hasId, connIds, removeCid, removeCid_mem, hasId_iff, hasId_f, hasId_app, removeCid_gm, removeCid_gk, hasId_mt, hasId_app_or, hc]
  · omega
  · grind [noDupNat, connIds, filterUnexpired, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, filterUnexpired_gm, filterUnexpired_gi, noDupNat_connIds_ap_id, noDupNat_connIds_filterUnexpired_id]
  · grind [allUnexpired, filterUnexpired, filterUnexpired_len_le, filterUnexpired_sub, allUnexpired_cat, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi]
  · grind [countPrefix, filterUnexpired, filterUnexpired_len_le, filterUnexpired_sub, filterUnexpired_gm, filterUnexpired_gi, countPrefix_app_add]
  · grind [filterUnexpired, countExpired, filterUnexpired_len_le, filterUnexpired_sub, filterUnexpired_gm, filterUnexpired_gi, countExpired_app_add]
theorem run_ok (ops : List ConnlimitOp) : ∀ s, ValidConnlimit s → ValidConnlimit (runConnlimit s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (limIn : Nat) : ValidConnlimit (initConnlimit limIn) := by
  first | (simp [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]; done) | grind [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc] | (simp [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]; omega)
theorem reach_ok (limIn : Nat) (ops : List ConnlimitOp) : ValidConnlimit (runConnlimit (initConnlimit limIn) ops) := run_ok ops _ (init_ok limIn)
grind_pattern reach_ok => runConnlimit (initConnlimit limIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]; done) | grind [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc] | (simp [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]; omega))
  · grind [ValidConnlimit, stepConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]
  · grind [ValidConnlimit, stepConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]
  · grind [ValidConnlimit, stepConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]
  · grind [ValidConnlimit, stepConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]
  · grind [ValidConnlimit, stepConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]
  · rfl
  · (simp_all [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, initConnlimit, stepConnlimit, runConnlimit, ValidConnlimit, connlimitWitnessOps, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]; done)
  · exact cu _ _ _
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepConnlimit]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]))
  · (with_reducible apply run_ok; first | (simp [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]; done) | grind [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc] | (simp [ValidConnlimit, initConnlimit, hasId, noDupNat, connIds, removeCid, countPrefix, allUnexpired, filterUnexpired, countExpired, countUnexpiredPrefix, removeCid_mem, hasId_iff, hasId_f, hasId_app, filterUnexpired_len_le, filterUnexpired_sub, noDupNat_cat, allUnexpired_cat, allUnexpired_removeCid_p, allUnexpired_filterUnexpired_p, allUnexpired_ge_expiry, removeCid_gm, removeCid_gk, allUnexpired_gp, filterUnexpired_gm, filterUnexpired_gi, hasId_mt, hasId_app_or, countPrefix_app_add, countExpired_app_add, countUnexpiredPrefix_app_add, noDupNat_connIds_ap_id, noDupNat_connIds_removeCid_id, noDupNat_connIds_filterUnexpired_id, removeCid_noDupNat_ri, hc]; omega))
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
