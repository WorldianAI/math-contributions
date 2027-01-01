/-
  AutoPrize (autoprize.org), problem linux-sched-domain-span-subset-disjoint
  Accepted 2026-12-31, proof id 61247, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getDomain_mem (k : Nat) (l : List SchedDomain) (e : SchedDomain) (h : getDomain k l = some e) : e ∈ l ∧ e.did = k := by
  induction l <;> first | grind [getDomain] | grind (splits := 20) [getDomain, Option.isSome]
theorem getDomain_none (k : Nat) (l : List SchedDomain) (h : getDomain k l = none) : ∀ e ∈ l, e.did ≠ k := by
  induction l <;> first | grind [getDomain] | grind (splits := 20) [getDomain, Option.isSome]
theorem getDomain_isNone (k : Nat) (l : List SchedDomain) (h : (getDomain k l).isSome = false) : getDomain k l = none := by
  induction l <;> first | grind [getDomain, Option.isSome] | grind (splits := 20) [getDomain, Option.isSome, Option.isSome]
theorem removeDomain_len (k : Nat) (l : List SchedDomain) (e : SchedDomain) (h : getDomain k l = some e) : (removeDomain k l).length + 1 = l.length := by
  induction l <;> first | grind [getDomain, removeDomain] | grind (splits := 20) [getDomain, removeDomain, Option.isSome]
theorem removeDomain_mem (k : Nat) (l : List SchedDomain) (x : SchedDomain) (h : x ∈ removeDomain k l) : x ∈ l := by
  induction l <;> first | grind [removeDomain] | grind (splits := 20) [removeDomain, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setDomain_len_le (did : Nat) (f : SchedDomain → SchedDomain) (l : List SchedDomain) : (setDomain did f l).length ≤ l.length := by
  induction l <;> first | grind [setDomain] | grind (splits := 20) [setDomain, Option.isSome]
theorem setDomain_len_eq (did : Nat) (f : SchedDomain → SchedDomain) (l : List SchedDomain) : (setDomain did f l).length = l.length := by
  induction l <;> first | grind [setDomain] | grind (splits := 20) [setDomain, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getDomain_gs (did : Nat) (l : List SchedDomain) (x : SchedDomain) (h : getDomain did l = some x) : x ∈ l ∧ (x.did == did) := by
  induction l <;> first | grind [getDomain] | grind (splits := 20) [getDomain, Option.isSome]
theorem getDomain_gn (did : Nat) (l : List SchedDomain) (h : getDomain did l = none) : ∀ x ∈ l, ¬(x.did == did) := by
  induction l <;> first | grind [getDomain] | grind (splits := 20) [getDomain, Option.isSome]
theorem removeDomain_gm (did : Nat) (l : List SchedDomain) (x : SchedDomain) (h : x ∈ removeDomain did l) : x ∈ l := by
  induction l <;> first | grind [removeDomain] | grind (splits := 20) [removeDomain, Option.isSome]
theorem removeDomain_gk (did : Nat) (l : List SchedDomain) (x : SchedDomain) (h : x ∈ l) (hc : ¬(x.did == did)) : x ∈ removeDomain did l := by
  induction l <;> first | grind [removeDomain] | grind (splits := 20) [removeDomain, Option.isSome]
theorem removeDomain_getDomain_gl (did : Nat) (l : List SchedDomain) (h : (getDomain did l).isSome = true) : (removeDomain did l).length + 1 = l.length := by
  induction l <;> first | grind [removeDomain, getDomain, Option.isSome] | grind (splits := 20) [removeDomain, getDomain, Option.isSome, Option.isSome]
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
theorem noDupBool_n_hh (l : List Nat) : (noDupBool l = true) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupBool]
  | cons a0 t ih => first | (simp only [noDupBool, List.nodup_cons, ih]; done) | grind [noDupBool, List.nodup_cons]
theorem NoDupNat_gid_ap_id (a : SchedGroup) (l : List SchedGroup) (h : NoDupNat (l.map (·.gid))) (h2 : ∀ x ∈ l, x.gid ≠ a.gid) : NoDupNat ((l ++ [a]).map (·.gid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem NoDupNat_did_ap_id (a : SchedDomain) (l : List SchedDomain) (h : NoDupNat (l.map (·.did))) (h2 : ∀ x ∈ l, x.did ≠ a.did) : NoDupNat ((l ++ [a]).map (·.did)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setDomain_did_s_hh (did : Nat) (f : SchedDomain → SchedDomain) (l : List SchedDomain) (hf_f : ∀ x, (f x).did = x.did) : ((setDomain did f l).map (·.did)).Sublist (l.map (·.did)) := by
  induction l with
  | nil => simp [setDomain]
  | cons a0 t ih =>
    simp only [setDomain, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_did_setDomain_id (did : Nat) (f : SchedDomain → SchedDomain) (l : List SchedDomain) (hf_f : ∀ x, (f x).did = x.did) (h : NoDupNat (l.map (·.did))) : NoDupNat ((setDomain did f l).map (·.did)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setDomain_did_s_hh did f l hf_f)
theorem removeDomain_did_s_hh (did : Nat) (l : List SchedDomain) : ((removeDomain did l).map (·.did)).Sublist (l.map (·.did)) := by
  induction l with
  | nil => simp [removeDomain]
  | cons a0 t ih =>
    simp only [removeDomain, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_did_removeDomain_id (did : Nat) (l : List SchedDomain) (h : NoDupNat (l.map (·.did))) : NoDupNat ((removeDomain did l).map (·.did)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeDomain_did_s_hh did l)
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
theorem NoDupNat_SchedGroup_gid_uq_hh (l : List SchedGroup) (hn : NoDupNat (l.map (·.gid))) (x y : SchedGroup) (hx : x ∈ l) (hy : y ∈ l) (e : x.gid = y.gid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SchedGroup_gid_ax_hh (l : List SchedGroup) (a : SchedGroup) (hn : NoDupNat (l.map (·.gid))) (h : ∀ y ∈ l, y.gid ≠ a.gid) : NoDupNat ((l ++ [a]).map (·.gid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem noDupBool_SchedGroup_gid_uq_hh (l : List SchedGroup) (hn : noDupBool (l.map (·.gid)) = true) (x y : SchedGroup) (hx : x ∈ l) (hy : y ∈ l) (e : x.gid = y.gid) : x = y := by
  rw [noDupBool_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupBool_SchedGroup_gid_ax_hh (l : List SchedGroup) (a : SchedGroup) (hn : noDupBool (l.map (·.gid)) = true) (h : ∀ y ∈ l, y.gid ≠ a.gid) : noDupBool ((l ++ [a]).map (·.gid)) = true := by
  rw [noDupBool_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_SchedDomain_did_uq_hh (l : List SchedDomain) (hn : NoDupNat (l.map (·.did))) (x y : SchedDomain) (hx : x ∈ l) (hy : y ∈ l) (e : x.did = y.did) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SchedDomain_did_ax_hh (l : List SchedDomain) (a : SchedDomain) (hn : NoDupNat (l.map (·.did))) (h : ∀ y ∈ l, y.did ≠ a.did) : NoDupNat ((l ++ [a]).map (·.did)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem noDupBool_SchedDomain_did_uq_hh (l : List SchedDomain) (hn : noDupBool (l.map (·.did)) = true) (x y : SchedDomain) (hx : x ∈ l) (hy : y ∈ l) (e : x.did = y.did) : x = y := by
  rw [noDupBool_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupBool_SchedDomain_did_ax_hh (l : List SchedDomain) (a : SchedDomain) (hn : noDupBool (l.map (·.did)) = true) (h : ∀ y ∈ l, y.did ≠ a.did) : noDupBool ((l ++ [a]).map (·.did)) = true := by
  rw [noDupBool_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setDomain_yw (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (x : SchedDomain) (h : x ∈ setDomain did0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.did = did0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setDomain] at h
  | cons a0 t ih => simp only [setDomain] at h; grind
theorem setDomain_yz_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (h : ∀ y ∈ l, y.did ≠ did0) : setDomain did0 f0 l = l := by
  induction l with
  | nil => simp [setDomain]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setDomain, *]
theorem setDomain_did_yk_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (hf : ∀ y, (f0 y).did = y.did) (hn : (l.map (·.did)).Nodup) (x : SchedDomain) (h : x ∈ setDomain did0 f0 l) : (x ∈ l ∧ x.did ≠ did0) ∨ ∃ y ∈ l, y.did = did0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setDomain] at h
  | cons a0 t ih => have hz := setDomain_yz_hh did0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setDomain] at h; grind
theorem setDomain_getDomain_fs (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (hf : ∀ y, (f0 y).did = y.did) : getDomain did0 (setDomain did0 f0 l) = (getDomain did0 l).map f0 := by
  induction l with
  | nil => simp [setDomain, getDomain]
  | cons a0 t ih => by_cases c : a0.did = did0 <;> simp [setDomain, getDomain, c, hf, ih]
theorem setDomain_getDomain_fo (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (j : Nat) (hf : ∀ y, (f0 y).did = y.did) (hj : j ≠ did0) : getDomain j (setDomain did0 f0 l) = getDomain j l := by
  induction l with
  | nil => simp [setDomain, getDomain]
  | cons a0 t ih => by_cases c : a0.did = did0 <;> by_cases c2 : a0.did = j <;> first | (simp [setDomain, getDomain, c, c2, hf, ih]; done) | (simp [setDomain, getDomain, c, c2, hf, ih] <;> simp_all; done) | grind [setDomain, getDomain]
theorem setDomain_NoDupNat_yi_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (y : SchedDomain) (hn : NoDupNat (l.map (·.did))) (h : y ∈ l) : (y ∈ setDomain did0 f0 l ∧ y.did ≠ did0) ∨ (f0 y ∈ setDomain did0 f0 l ∧ y.did = did0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setDomain_yz_hh did0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.did = did0
      · exact Or.inr ⟨by simp [setDomain, c], c⟩
      · exact Or.inl ⟨by simp [setDomain, c], c⟩
    · by_cases c : a0.did = did0
      · have e : y.did ≠ did0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setDomain, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setDomain, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setDomain, c, q.1], q.2⟩
grind_pattern setDomain_NoDupNat_yi_hh => setDomain did0 f0 l, y ∈ l
theorem setDomain_noDupBool_yi_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (y : SchedDomain) (hn : noDupBool (l.map (·.did)) = true) (h : y ∈ l) : (y ∈ setDomain did0 f0 l ∧ y.did ≠ did0) ∨ (f0 y ∈ setDomain did0 f0 l ∧ y.did = did0) := by
  rw [noDupBool_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setDomain_yz_hh did0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.did = did0
      · exact Or.inr ⟨by simp [setDomain, c], c⟩
      · exact Or.inl ⟨by simp [setDomain, c], c⟩
    · by_cases c : a0.did = did0
      · have e : y.did ≠ did0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setDomain, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setDomain, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setDomain, c, q.1], q.2⟩
grind_pattern setDomain_noDupBool_yi_hh => setDomain did0 f0 l, y ∈ l
theorem setDomain_NoDupNat_ye_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (e x : SchedDomain) (hf : ∀ y, (f0 y).did = y.did) (hn : NoDupNat (l.map (·.did))) (hm : e ∈ l) (hk : e.did = did0) (h : x ∈ setDomain did0 f0 l) : (x ∈ l ∧ x.did ≠ did0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setDomain_did_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_SchedDomain_did_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setDomain_NoDupNat_ye_hh => x ∈ setDomain did0 f0 l, e ∈ l
theorem setDomain_noDupBool_ye_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (e x : SchedDomain) (hf : ∀ y, (f0 y).did = y.did) (hn : noDupBool (l.map (·.did)) = true) (hm : e ∈ l) (hk : e.did = did0) (h : x ∈ setDomain did0 f0 l) : (x ∈ l ∧ x.did ≠ did0) ∨ x = f0 e := by
  have q := hn; rw [noDupBool_n_hh] at q
  rcases setDomain_did_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupBool_SchedDomain_did_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setDomain_noDupBool_ye_hh => x ∈ setDomain did0 f0 l, e ∈ l
theorem setDomain_NoDupNat_yk (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (hf : ∀ y, (f0 y).did = y.did) (hn : NoDupNat (l.map (·.did))) (x : SchedDomain) (h : x ∈ setDomain did0 f0 l) : (x ∈ l ∧ x.did ≠ did0) ∨ ∃ y ∈ l, y.did = did0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setDomain_did_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem setDomain_noDupBool_yk (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (hf : ∀ y, (f0 y).did = y.did) (hn : noDupBool (l.map (·.did)) = true) (x : SchedDomain) (h : x ∈ setDomain did0 f0 l) : (x ∈ l ∧ x.did ≠ did0) ∨ ∃ y ∈ l, y.did = did0 ∧ x = f0 y := by
  rw [noDupBool_n_hh] at hn; exact setDomain_did_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getDomain_pk_hh (did0 : Nat) (l : List SchedDomain) (e : SchedDomain) (h : getDomain did0 l = some e) : e ∈ l ∧ (e.did == did0) := by
  induction l generalizing e with
  | nil => simp [getDomain] at h
  | cons a0 t ih => first | grind [getDomain] | (simp only [getDomain] at h; (repeat' split at h) <;> grind)
grind_pattern getDomain_pk_hh => getDomain did0 l, some e
theorem getDomain_pk (did0 : Nat) (l : List SchedDomain) (e : SchedDomain) (h : getDomain did0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getDomain] at h
  | cons a0 t ih => first | grind [getDomain] | (simp only [getDomain] at h; (repeat' split at h) <;> grind)
theorem setDomain_mp_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) : setDomain did0 f0 l = l.map (fun y => (if y.did == did0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setDomain, List.map_cons, ih]
theorem setDomain_mp_e_hh (did0 : Nat) (f0 : SchedDomain → SchedDomain) (l : List SchedDomain) (x : SchedDomain) (h : x ∈ setDomain did0 f0 l) : ∃ y ∈ l, x = (if y.did == did0 then f0 y else y) := by
  rw [setDomain_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setDomain_mp_e_hh => x ∈ setDomain did0 f0 l
theorem removeDomain_rz_hh (did0 : Nat) (l : List SchedDomain) (h : ∀ y ∈ l, y.did ≠ did0) : removeDomain did0 l = l := by
  induction l with
  | nil => simp [removeDomain]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeDomain, *]
theorem removeDomain_rk_hh (did0 : Nat) (l : List SchedDomain) (hn : (l.map (·.did)).Nodup) (x : SchedDomain) : x ∈ removeDomain did0 l ↔ x ∈ l ∧ x.did ≠ did0 := by
  induction l with
  | nil => simp [removeDomain]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeDomain_rz_hh did0 t; have hm : ∀ y ∈ t, y.did ≠ a0.did := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.did = did0
    · have w := hz (by rw [← c]; exact hm); simp [removeDomain, c, w]; grind
    · simp [removeDomain, c, i]; grind
theorem List_length_removeDomain_rm_hh  (did0 : Nat) (l : List SchedDomain) (e : SchedDomain) (hn : (l.map (·.did)).Nodup) (hm : e ∈ l) (hk : e.did = did0) : List.length  (removeDomain did0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeDomain_rz_hh did0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeDomain, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.did = did0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeDomain, List.length_cons, c] at *; omega
theorem removeDomain_NoDupNat_ri (did0 : Nat) (l : List SchedDomain) (hn : NoDupNat (l.map (·.did))) (x : SchedDomain) (h : x ∈ removeDomain did0 l) : x ∈ l ∧ x.did ≠ did0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeDomain_rk_hh _ l hn x).1 h
theorem List_length_removeDomain_NoDupNat_rp_hh  (did0 : Nat) (l : List SchedDomain) (e : SchedDomain) (hn : NoDupNat (l.map (·.did))) (hm : e ∈ l) (hk : e.did = did0) : List.length  (removeDomain did0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeDomain_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeDomain_NoDupNat_rp_hh => List.length  (removeDomain did0 l), e ∈ l
theorem removeDomain_noDupBool_ri (did0 : Nat) (l : List SchedDomain) (hn : noDupBool (l.map (·.did)) = true) (x : SchedDomain) (h : x ∈ removeDomain did0 l) : x ∈ l ∧ x.did ≠ did0 := by
  rw [noDupBool_n_hh] at hn; exact (removeDomain_rk_hh _ l hn x).1 h
theorem List_length_removeDomain_noDupBool_rp_hh  (did0 : Nat) (l : List SchedDomain) (e : SchedDomain) (hn : noDupBool (l.map (·.did)) = true) (hm : e ∈ l) (hk : e.did = did0) : List.length  (removeDomain did0 l) + List.length  [e] = List.length  l := by
  rw [noDupBool_n_hh] at hn; exact List_length_removeDomain_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeDomain_noDupBool_rp_hh => List.length  (removeDomain did0 l), e ∈ l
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
def cn (g : SchedDomain → Nat) : List SchedDomain → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : SchedDomain → Nat) (l : List SchedDomain) (x : SchedDomain) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : SchedDomain → SchedDomain) (l : List SchedDomain) (h : i ∉ l.map (·.did)) : setDomain i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setDomain]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : SchedDomain → SchedDomain) (l : List SchedDomain) (p : SchedDomain) (h : getDomain i l = some p) (n : NoDupNat (l.map (·.did))) (hk : (f p).did = p.did) : (p ∈ l ∧ p.did = i) ∧ (setDomain i f l).map (·.did) = l.map (·.did) ∧ (∀ x ∈ setDomain i f l, x = f p ∨ (x ∈ l ∧ x.did ≠ i)) ∧ (∀ g : SchedDomain → Nat, cn g (setDomain i f l) + g p = cn g l + g (f p)) ∧ getDomain i (setDomain i f l) = some (f p) ∧ f p ∈ setDomain i f l ∧ ∀ y ∈ l, y.did ≠ i → y ∈ setDomain i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getDomain] at h; simp only [setDomain]; split at h
    · rename_i z; cases h; have z' : p.did = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getDomain]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.did ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getDomain]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List SchedDomain) (h : getDomain i l = none) : ∀ r ∈ l, r.did ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getDomain] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List SchedDomain) (h : getDomain i l = none) : i ∉ l.map (·.did) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem mf (l : List SchedDomain) (h : NoDupNat (l.map (·.did))) (d : SchedDomain) (m : d ∈ l) : getDomain d.did l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getDomain]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem rs (i : Nat) (l : List SchedDomain) : (removeDomain i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeDomain]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem an (x : Nat) (l : List Nat) : l.any (· == x) = true ↔ x ∈ l := ⟨fun h => by obtain ⟨y, m, e⟩ := List.any_eq_true.1 h; rw [← (by simpa using e : y = x)]; exact m, fun m => List.any_eq_true.2 ⟨x, m, by simp⟩⟩
theorem sb (l r : List Nat) : listSubsetBool l r = true ↔ ∀ c ∈ l, c ∈ r := by
  unfold listSubsetBool; rw [List.all_eq_true]; exact ⟨fun h c m => (an _ _).1 (h c m), fun h c m => (an _ _).2 (h c m)⟩
theorem dj (l r : List Nat) (h : disjointBool l r = true) : ∀ c ∈ l, c ∉ r := fun c m k => by
  have := List.all_eq_true.1 h c m; rw [(an _ _).2 k] at this; cases this
theorem nb (l : List Nat) (h : noDupBool l = true) : NoDupNat l := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [noDupBool, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨fun m => (by rw [(an _ _).2 m] at h; cases h.1), ih h.2⟩
theorem rk (i : Nat) (l : List SchedDomain) (n : NoDupNat (l.map (·.did))) : (∀ x ∈ removeDomain i l, x ∈ l) ∧ ∀ x ∈ l, x.did ≠ i → x ∈ removeDomain i l := by
  induction l with
  | nil => exact ⟨fun x m => (by cases m), fun x m => (by cases m)⟩
  | cons a t ih =>
    obtain ⟨i1, i2⟩ := ih n.2; simp only [removeDomain]; split
    · rename_i z; have z : a.did = i := by simpa using z
      exact ⟨fun x m => List.mem_cons_of_mem _ m, fun x m q => (List.mem_cons.1 m).resolve_left fun k => q (by rw [k]; exact z)⟩
    · refine ⟨fun x m => ?_, fun x m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (i1 x m)
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (i2 x m q)
def DV (on : List Nat) (l : List SchedDomain) (d : SchedDomain) : Prop :=
    d.span ≠ [] ∧ NoDupNat d.span ∧ (∀ c ∈ d.span, c ∈ on) ∧ NoDupNat (d.groups.map (·.gid)) ∧ (∀ g ∈ d.groups, g.cpus ≠ [] ∧ NoDupNat g.cpus ∧ ∀ c ∈ g.cpus, c ∈ d.span) ∧
    (d.overlaps = false → ∀ g1 ∈ d.groups, ∀ g2 ∈ d.groups, g1.gid ≠ g2.gid → ∀ c ∈ g1.cpus, c ∉ g2.cpus) ∧
    (∀ pid, d.parentId = some pid → ∃ p ∈ l, p.did = pid ∧ d.level < p.level ∧ ∀ c ∈ d.span, c ∈ p.span)
theorem dm (on on' : List Nat) (l l' : List SchedDomain) (d : SchedDomain) (h : DV on l d) (a : ∀ c ∈ on, c ∈ on') (b : ∀ p ∈ l, d.parentId = some p.did → ∃ q ∈ l', q.did = p.did ∧ q.level = p.level ∧ q.span = p.span) : DV on' l' d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, fun c m => a c (h3 c m), h4, h5, h6, fun i e => ?_⟩
  obtain ⟨p, m, p1, p2, p3⟩ := h7 i e; obtain ⟨q, m', q1, q2, q3⟩ := b p m (by rw [p1]; exact e); exact ⟨q, m', q1.trans p1, by rw [q2]; exact p2, by rw [q3]; exact p3⟩
theorem cr (s : SchedTopoState) (h : ValidSchedTopo s) (i lv : Nat) (pr : Option Nat) (sp : List Nat) (ov : Bool) (ng : i ∉ s.domains.map (·.did)) (a : sp ≠ []) (b : NoDupNat sp) (c : ∀ x ∈ sp, x ∈ s.onlineCpus) (d : ∀ j, pr = some j → ∃ p ∈ s.domains, p.did = j ∧ lv < p.level ∧ ∀ c ∈ sp, c ∈ p.span) (n : Nat) : ValidSchedTopo { s with domains := s.domains ++ [⟨i, lv, pr, sp, [], ov⟩], buildCount := n } := by
  obtain ⟨h1, h2, h3⟩ := h; have h3 : ∀ d ∈ s.domains, DV s.onlineCpus s.domains d := h3
  have M : ∀ x ∈ s.domains ++ [⟨i, lv, pr, sp, [], ov⟩], DV s.onlineCpus (s.domains ++ [⟨i, lv, pr, sp, [], ov⟩]) x := fun x m => by
    refine dm _ _ s.domains _ x ?_ (fun _ m => m) (fun p m _ => ⟨p, List.mem_append_left _ m, rfl, rfl, rfl⟩)
    rcases List.mem_append.1 m with m | m
    · exact h3 x m
    · rw [List.mem_singleton.1 m]; exact ⟨a, b, c, trivial, fun g m => (by cases m), fun _ g m => (by cases m), d⟩
  exact ⟨h1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 ng, M⟩
theorem step_ok (s : SchedTopoState) (o : SchedTopoOp) (h : ValidSchedTopo s) : ValidSchedTopo (stepSchedTopo s o) := by
  have ⟨h1, h2, h3⟩ := h; have h3 : ∀ d ∈ s.domains, DV s.onlineCpus s.domains d := h3
  cases o with
  | addOnlineCpu c =>
    simp only [stepSchedTopo]; split
    · exact h
    · rename_i z; rw [an] at z; exact ⟨na _ _ h1 z, h2, fun d m => dm _ _ _ _ d (h3 d m) (fun c m => List.mem_append_left _ m) (fun p m _ => ⟨p, m, rfl, rfl, rfl⟩)⟩
  | createDomain i lv pr sp ov =>
    simp only [stepSchedTopo]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at z; obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z
      have ng := gk _ _ (oi _ (Bool.eq_false_iff.2 z1)); have e0 : sp ≠ [] := fun k => z2 (by rw [k]; rfl)
      cases pr with
      | none => exact cr s h i lv none sp ov ng e0 (nb _ z3) ((sb _ _).1 z4) (fun j k => (by cases k)) _
      | some j =>
        (try dsimp only); split
        · exact h
        · rename_i p e; split
          · exact h
          · rename_i y; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq, decide_eq_false_iff_not, Decidable.not_not] at y
            have k := (ku j id _ p e h2 rfl).1
            exact cr s h i lv (some j) sp ov ng e0 (nb _ z3) ((sb _ _).1 z4) (fun j' q => by cases q; exact ⟨p, k.1, k.2, y.1, (sb _ _).1 y.2⟩) _
  | addGroup i g cs =>
    simp only [stepSchedTopo]; split
    · exact h
    · rename_i d e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at z; obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z
        split
        · exact h
        · rename_i y; obtain ⟨⟨a1, a0⟩, a2, a3, a4, -, a6, a7⟩ := ku i (fun x => { x with groups := x.groups ++ [⟨g, cs⟩] }) _ d e h2 rfl
          have T : ∀ p ∈ s.domains, ∃ q ∈ setDomain i (fun x => { x with groups := x.groups ++ [⟨g, cs⟩] }) s.domains, q.did = p.did ∧ q.level = p.level ∧ q.span = p.span := fun p m => by
            by_cases k : p.did = i
            · have := mf _ h2 p m; rw [k, e] at this; cases this; exact ⟨_, a6, rfl, rfl, rfl⟩
            · exact ⟨p, a7 p m k, rfl, rfl, rfl⟩
          have M : ∀ x ∈ setDomain i (fun x => { x with groups := x.groups ++ [⟨g, cs⟩] }) s.domains, DV s.onlineCpus (setDomain i (fun x => { x with groups := x.groups ++ [⟨g, cs⟩] }) s.domains) x := fun x m => by
            refine dm _ _ s.domains _ x ?_ (fun _ m => m) (fun p m _ => T p m)
            rcases a3 x m with q | q
            · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h3 d a1
              have gn : g ∉ d.groups.map (·.gid) := fun k => by obtain ⟨u, m, q⟩ := List.mem_map.1 k; exact z3 (List.any_eq_true.2 ⟨u, m, by simp [q]⟩)
              have D : d.overlaps = false → ∀ u ∈ d.groups, ∀ c ∈ cs, c ∉ u.cpus := fun ov u m => dj _ _ (Classical.byContradiction fun k => y (by simp only [ov, Bool.not_false, Bool.true_and]; exact List.any_eq_true.2 ⟨u, m, by rw [Bool.eq_false_iff.2 k]; rfl⟩))
              rw [q]; refine ⟨b1, b2, b3, by (try dsimp only); rw [List.map_append]; exact na _ _ b4 gn, fun u m => ?_, fun ov u mu v mv n c m k => ?_, b7⟩
              · rcases List.mem_append.1 m with m | m
                · exact b5 u m
                · rw [List.mem_singleton.1 m]; exact ⟨fun k => z1 (by rw [show cs = [] from k]; rfl), nb _ z2, (sb _ _).1 z4⟩
              · rcases List.mem_append.1 mu with mu | mu <;> rcases List.mem_append.1 mv with mv | mv
                · exact b6 ov u mu v mv n c m k
                · rw [List.mem_singleton.1 mv] at k; exact D ov u mu c k m
                · rw [List.mem_singleton.1 mu] at m; exact D ov v mv c m k
                · exact n (by rw [List.mem_singleton.1 mu, List.mem_singleton.1 mv])
            · exact h3 x q.1
          exact ⟨h1, by (try dsimp only); rw [a2]; exact h2, M⟩
  | detachDomain i =>
    simp only [stepSchedTopo]; split
    · exact h
    · split
      · exact h
      · rename_i z; have R := rk i _ h2; refine ⟨h1, ns _ _ h2 ((rs i _).map _), fun x m => ?_⟩
        refine dm _ _ s.domains _ x (h3 x (R.1 x m)) (fun _ m => m) fun p mp e => ⟨p, R.2 p mp fun k => z (List.any_eq_true.2 ⟨x, R.1 x m, by rw [e, k]; simp⟩), rfl, rfl, rfl⟩
theorem c1 (s : SchedTopoState) (a b c : SchedDomain) (h : ValidSchedTopo s) (ma : a ∈ s.domains) (mb : b ∈ s.domains) (mc : c ∈ s.domains) (e1 : a.parentId = some b.did) (e2 : b.parentId = some c.did) : a.level < c.level ∧ ∀ x ∈ a.span, x ∈ c.span := by
  obtain ⟨h1, h2, h3⟩ := h; have U : ∀ p ∈ s.domains, ∀ q ∈ s.domains, p.did = q.did → p = q := fun p mp q mq k => by have x := mf _ h2 p mp; rw [k, mf _ h2 q mq] at x; cases x; rfl
  obtain ⟨p, mp, p1, p2, p3⟩ := (h3 a ma).2.2.2.2.2.2 _ e1; obtain ⟨q, mq, q1, q2, q3⟩ := (h3 b mb).2.2.2.2.2.2 _ e2
  rw [U p mp b mb p1] at p2 p3; rw [U q mq c mc q1] at q2 q3; exact ⟨Nat.lt_trans p2 q2, fun x m => q3 x (p3 x m)⟩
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
--nohint mf
--nohint rs
--nohint an
--nohint sb
--nohint dj
--nohint nb
--nohint rk
--nohint DV
--nohint dm
--nohint cr
--nohint c1



theorem run_ok (ops : List SchedTopoOp) : ∀ s, ValidSchedTopo s → ValidSchedTopo (runSchedTopo s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSchedTopo (initSchedTopo ) := by
  first | (simp [ValidSchedTopo, initSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]; done) | grind [ValidSchedTopo, initSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri] | (simp [ValidSchedTopo, initSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]; omega)
theorem reach_ok  (ops : List SchedTopoOp) : ValidSchedTopo (runSchedTopo (initSchedTopo ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSchedTopo (initSchedTopo ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSchedTopo, initSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]; done) | grind [ValidSchedTopo, initSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri] | (simp [ValidSchedTopo, initSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]; omega))
  · rename_i h ma mb mc e1 e2; exact (c1 _ _ _ _ h ma mb mc e1 e2).1
  · first | (rename_i h ma mb mc e1 e2; exact (c1 _ _ _ _ h ma mb mc e1 e2).2) | (rename_i h ma mb mc e1 e2 c m; exact (c1 _ _ _ _ h ma mb mc e1 e2).2 c m)
  · grind [ValidSchedTopo, stepSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]
  · grind [ValidSchedTopo, stepSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]
  · grind [ValidSchedTopo, stepSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]
  · grind [ValidSchedTopo, stepSchedTopo, NoDupNat, noDupBool, listSubsetBool, disjointBool, getDomain, setDomain, removeDomain, rejTopo, getDomain_mem, getDomain_none, getDomain_isNone, removeDomain_len, removeDomain_mem, NoDupNat_append, setDomain_len_le, setDomain_len_eq, NoDupNat_app, NoDupNat_cat, getDomain_gs, getDomain_gn, removeDomain_gm, removeDomain_gk, removeDomain_getDomain_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_gid_ap_id, NoDupNat_did_ap_id, NoDupNat_did_setDomain_id, NoDupNat_did_removeDomain_id, setDomain_yw, setDomain_getDomain_fs, setDomain_getDomain_fo, setDomain_NoDupNat_yk, setDomain_noDupBool_yk, getDomain_pk, removeDomain_NoDupNat_ri, removeDomain_noDupBool_ri]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
