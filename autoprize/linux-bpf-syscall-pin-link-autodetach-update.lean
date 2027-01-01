/-
  AutoPrize (autoprize.org), problem linux-bpf-syscall-pin-link-autodetach-update
  Accepted 2026-12-31, proof id 61242, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getProg_mem (k : Nat) (l : List BpfProg) (e : BpfProg) (h : getProg k l = some e) : e ∈ l ∧ e.progId = k := by
  induction l <;> first | grind [getProg] | grind (splits := 20) [getProg, Option.isSome]
theorem getProg_none (k : Nat) (l : List BpfProg) (h : getProg k l = none) : ∀ e ∈ l, e.progId ≠ k := by
  induction l <;> first | grind [getProg] | grind (splits := 20) [getProg, Option.isSome]
theorem getProg_isNone (k : Nat) (l : List BpfProg) (h : (getProg k l).isSome = false) : getProg k l = none := by
  induction l <;> first | grind [getProg, Option.isSome] | grind (splits := 20) [getProg, Option.isSome, Option.isSome]
theorem mapProg_mem (k : Nat) (fn : BpfProg → BpfProg) (l : List BpfProg) (x : BpfProg) (h : x ∈ mapProg k fn l) : x ∈ l ∨ ∃ e, getProg k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getProg, mapProg] | grind (splits := 20) [getProg, mapProg, Option.isSome]
theorem mapProg_same (k : Nat) (fn : BpfProg → BpfProg) (l : List BpfProg) (hf : ∀ e, (fn e).progId = e.progId) : getProg k (mapProg k fn l) = (getProg k l).map fn := by
  induction l <;> first | grind [getProg, mapProg] | grind (splits := 20) [getProg, mapProg, Option.isSome]
theorem mapProg_other (k j : Nat) (fn : BpfProg → BpfProg) (l : List BpfProg) (hf : ∀ e, (fn e).progId = e.progId) (h : j ≠ k) : getProg j (mapProg k fn l) = getProg j l := by
  induction l <;> first | grind [getProg, mapProg] | grind (splits := 20) [getProg, mapProg, Option.isSome]
theorem getLink_mem (k : Nat) (l : List BpfLink) (e : BpfLink) (h : getLink k l = some e) : e ∈ l ∧ e.linkId = k := by
  induction l <;> first | grind [getLink] | grind (splits := 20) [getLink, Option.isSome]
theorem getLink_none (k : Nat) (l : List BpfLink) (h : getLink k l = none) : ∀ e ∈ l, e.linkId ≠ k := by
  induction l <;> first | grind [getLink] | grind (splits := 20) [getLink, Option.isSome]
theorem getLink_isNone (k : Nat) (l : List BpfLink) (h : (getLink k l).isSome = false) : getLink k l = none := by
  induction l <;> first | grind [getLink, Option.isSome] | grind (splits := 20) [getLink, Option.isSome, Option.isSome]
theorem mapLink_mem (k : Nat) (fn : BpfLink → BpfLink) (l : List BpfLink) (x : BpfLink) (h : x ∈ mapLink k fn l) : x ∈ l ∨ ∃ e, getLink k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getLink, mapLink] | grind (splits := 20) [getLink, mapLink, Option.isSome]
theorem mapLink_same (k : Nat) (fn : BpfLink → BpfLink) (l : List BpfLink) (hf : ∀ e, (fn e).linkId = e.linkId) : getLink k (mapLink k fn l) = (getLink k l).map fn := by
  induction l <;> first | grind [getLink, mapLink] | grind (splits := 20) [getLink, mapLink, Option.isSome]
theorem mapLink_other (k j : Nat) (fn : BpfLink → BpfLink) (l : List BpfLink) (hf : ∀ e, (fn e).linkId = e.linkId) (h : j ≠ k) : getLink j (mapLink k fn l) = getLink j l := by
  induction l <;> first | grind [getLink, mapLink] | grind (splits := 20) [getLink, mapLink, Option.isSome]
theorem mapProg_length (k : Nat) (fn : BpfProg → BpfProg) (l : List BpfProg) : (mapProg k fn l).length = l.length := by
  induction l <;> first | grind [mapProg] | grind (splits := 20) [mapProg, Option.isSome]
theorem mapLink_length (k : Nat) (fn : BpfLink → BpfLink) (l : List BpfLink) : (mapLink k fn l).length = l.length := by
  induction l <;> first | grind [mapLink] | grind (splits := 20) [mapLink, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getProg_gs (pid : Nat) (l : List BpfProg) (x : BpfProg) (h : getProg pid l = some x) : x ∈ l ∧ (x.progId == pid) := by
  induction l <;> first | grind [getProg] | grind (splits := 20) [getProg, Option.isSome]
theorem getProg_gn (pid : Nat) (l : List BpfProg) (h : getProg pid l = none) : ∀ x ∈ l, ¬(x.progId == pid) := by
  induction l <;> first | grind [getProg] | grind (splits := 20) [getProg, Option.isSome]
theorem getLink_gs (lid : Nat) (l : List BpfLink) (x : BpfLink) (h : getLink lid l = some x) : x ∈ l ∧ (x.linkId == lid) := by
  induction l <;> first | grind [getLink] | grind (splits := 20) [getLink, Option.isSome]
theorem getLink_gn (lid : Nat) (l : List BpfLink) (h : getLink lid l = none) : ∀ x ∈ l, ¬(x.linkId == lid) := by
  induction l <;> first | grind [getLink] | grind (splits := 20) [getLink, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem attachedLinksFor_app_add (pid : Nat) (l m : List BpfLink) : attachedLinksFor pid (l ++ m) = attachedLinksFor pid l + attachedLinksFor pid m := by
  induction l <;> first | grind [attachedLinksFor] | grind (splits := 20) [attachedLinksFor, Option.isSome]
theorem attachedLinksFor_mapLink (pid : Nat) (k : Nat) (fn : BpfLink → BpfLink) (l : List BpfLink) (e : BpfLink) (h : getLink k l = some e) : attachedLinksFor pid (mapLink k fn l) + ((if e.attached && e.progId == pid then 1 else 0)) = attachedLinksFor pid l + ((if (fn e).attached && (fn e).progId == pid then 1 else 0)) := by
  induction l <;> first | grind [getLink, mapLink, attachedLinksFor] | grind (splits := 20) [getLink, mapLink, attachedLinksFor, Option.isSome]
theorem attachedLinksFor_getLink_ge (pid : Nat) (k : Nat) (l : List BpfLink) (e : BpfLink) (h : getLink k l = some e) : ((if e.attached && e.progId == pid then 1 else 0)) ≤ attachedLinksFor pid l := by
  induction l <;> first | grind [getLink, attachedLinksFor] | grind (splits := 20) [getLink, attachedLinksFor, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_progId_ap_id (a : BpfProg) (l : List BpfProg) (h : NoDupNat (l.map (·.progId))) (h2 : ∀ x ∈ l, x.progId ≠ a.progId) : NoDupNat ((l ++ [a]).map (·.progId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapProg_progId_s_hh (pid : Nat) (f : BpfProg → BpfProg) (l : List BpfProg) (hf_f : ∀ x, (f x).progId = x.progId) : ((mapProg pid f l).map (·.progId)).Sublist (l.map (·.progId)) := by
  induction l with
  | nil => simp [mapProg]
  | cons a0 t ih =>
    simp only [mapProg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_progId_mapProg_id (pid : Nat) (f : BpfProg → BpfProg) (l : List BpfProg) (hf_f : ∀ x, (f x).progId = x.progId) (h : NoDupNat (l.map (·.progId))) : NoDupNat ((mapProg pid f l).map (·.progId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapProg_progId_s_hh pid f l hf_f)
theorem NoDupNat_linkId_ap_id (a : BpfLink) (l : List BpfLink) (h : NoDupNat (l.map (·.linkId))) (h2 : ∀ x ∈ l, x.linkId ≠ a.linkId) : NoDupNat ((l ++ [a]).map (·.linkId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapLink_linkId_s_hh (lid : Nat) (f : BpfLink → BpfLink) (l : List BpfLink) (hf_f : ∀ x, (f x).linkId = x.linkId) : ((mapLink lid f l).map (·.linkId)).Sublist (l.map (·.linkId)) := by
  induction l with
  | nil => simp [mapLink]
  | cons a0 t ih =>
    simp only [mapLink, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_linkId_mapLink_id (lid : Nat) (f : BpfLink → BpfLink) (l : List BpfLink) (hf_f : ∀ x, (f x).linkId = x.linkId) (h : NoDupNat (l.map (·.linkId))) : NoDupNat ((mapLink lid f l).map (·.linkId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapLink_linkId_s_hh lid f l hf_f)
theorem mapLink_progId_s_hh (lid : Nat) (f : BpfLink → BpfLink) (l : List BpfLink) (hf_f : ∀ x, (f x).progId = x.progId) : ((mapLink lid f l).map (·.progId)).Sublist (l.map (·.progId)) := by
  induction l with
  | nil => simp [mapLink]
  | cons a0 t ih =>
    simp only [mapLink, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_progId_mapLink_id (lid : Nat) (f : BpfLink → BpfLink) (l : List BpfLink) (hf_f : ∀ x, (f x).progId = x.progId) (h : NoDupNat (l.map (·.progId))) : NoDupNat ((mapLink lid f l).map (·.progId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapLink_progId_s_hh lid f l hf_f)
theorem attachedLinksFor_getLink_fle (pid : Nat) (k0 : Nat) (l0 : List BpfLink) (e0 : BpfLink) (h : getLink k0 l0 = some e0) : (if e0.attached && e0.progId == pid then 1 else 0) ≤ attachedLinksFor pid l0 := by
  induction l0 with
  | nil => simp [getLink] at h
  | cons a0 t0 ih =>
    simp only [getLink] at h; split at h
    · cases h; simp only [attachedLinksFor]; omega
    · have := ih h; simp only [attachedLinksFor]; omega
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
theorem NoDupNat_BpfProg_progId_uq_hh (l : List BpfProg) (hn : NoDupNat (l.map (·.progId))) (x y : BpfProg) (hx : x ∈ l) (hy : y ∈ l) (e : x.progId = y.progId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BpfProg_progId_ax_hh (l : List BpfProg) (a : BpfProg) (hn : NoDupNat (l.map (·.progId))) (h : ∀ y ∈ l, y.progId ≠ a.progId) : NoDupNat ((l ++ [a]).map (·.progId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_BpfProg_refcnt_uq_hh (l : List BpfProg) (hn : NoDupNat (l.map (·.refcnt))) (x y : BpfProg) (hx : x ∈ l) (hy : y ∈ l) (e : x.refcnt = y.refcnt) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BpfProg_refcnt_ax_hh (l : List BpfProg) (a : BpfProg) (hn : NoDupNat (l.map (·.refcnt))) (h : ∀ y ∈ l, y.refcnt ≠ a.refcnt) : NoDupNat ((l ++ [a]).map (·.refcnt)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_BpfLink_linkId_uq_hh (l : List BpfLink) (hn : NoDupNat (l.map (·.linkId))) (x y : BpfLink) (hx : x ∈ l) (hy : y ∈ l) (e : x.linkId = y.linkId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BpfLink_linkId_ax_hh (l : List BpfLink) (a : BpfLink) (hn : NoDupNat (l.map (·.linkId))) (h : ∀ y ∈ l, y.linkId ≠ a.linkId) : NoDupNat ((l ++ [a]).map (·.linkId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_BpfLink_progId_uq_hh (l : List BpfLink) (hn : NoDupNat (l.map (·.progId))) (x y : BpfLink) (hx : x ∈ l) (hy : y ∈ l) (e : x.progId = y.progId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BpfLink_progId_ax_hh (l : List BpfLink) (a : BpfLink) (hn : NoDupNat (l.map (·.progId))) (h : ∀ y ∈ l, y.progId ≠ a.progId) : NoDupNat ((l ++ [a]).map (·.progId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_BpfLink_refcnt_uq_hh (l : List BpfLink) (hn : NoDupNat (l.map (·.refcnt))) (x y : BpfLink) (hx : x ∈ l) (hy : y ∈ l) (e : x.refcnt = y.refcnt) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_BpfLink_refcnt_ax_hh (l : List BpfLink) (a : BpfLink) (hn : NoDupNat (l.map (·.refcnt))) (h : ∀ y ∈ l, y.refcnt ≠ a.refcnt) : NoDupNat ((l ++ [a]).map (·.refcnt)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapProg_yw (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (x : BpfProg) (h : x ∈ mapProg pid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.progId = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapProg] at h
  | cons a0 t ih => simp only [mapProg] at h; grind
theorem mapProg_yz_hh (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (h : ∀ y ∈ l, y.progId ≠ pid0) : mapProg pid0 f0 l = l := by
  induction l with
  | nil => simp [mapProg]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapProg, *]
theorem mapProg_progId_yk_hh (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (hf : ∀ y, (f0 y).progId = y.progId) (hn : (l.map (·.progId)).Nodup) (x : BpfProg) (h : x ∈ mapProg pid0 f0 l) : (x ∈ l ∧ x.progId ≠ pid0) ∨ ∃ y ∈ l, y.progId = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapProg] at h
  | cons a0 t ih => have hz := mapProg_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapProg] at h; grind
theorem mapProg_getProg_fs (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (hf : ∀ y, (f0 y).progId = y.progId) : getProg pid0 (mapProg pid0 f0 l) = (getProg pid0 l).map f0 := by
  induction l with
  | nil => simp [mapProg, getProg]
  | cons a0 t ih => by_cases c : a0.progId = pid0 <;> simp [mapProg, getProg, c, hf, ih]
theorem mapProg_getProg_fo (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (j : Nat) (hf : ∀ y, (f0 y).progId = y.progId) (hj : j ≠ pid0) : getProg j (mapProg pid0 f0 l) = getProg j l := by
  induction l with
  | nil => simp [mapProg, getProg]
  | cons a0 t ih => by_cases c : a0.progId = pid0 <;> by_cases c2 : a0.progId = j <;> first | (simp [mapProg, getProg, c, c2, hf, ih]; done) | (simp [mapProg, getProg, c, c2, hf, ih] <;> simp_all; done) | grind [mapProg, getProg]
theorem mapProg_NoDupNat_yi_hh (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (y : BpfProg) (hn : NoDupNat (l.map (·.progId))) (h : y ∈ l) : (y ∈ mapProg pid0 f0 l ∧ y.progId ≠ pid0) ∨ (f0 y ∈ mapProg pid0 f0 l ∧ y.progId = pid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapProg_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.progId = pid0
      · exact Or.inr ⟨by simp [mapProg, c], c⟩
      · exact Or.inl ⟨by simp [mapProg, c], c⟩
    · by_cases c : a0.progId = pid0
      · have e : y.progId ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapProg, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapProg, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapProg, c, q.1], q.2⟩
grind_pattern mapProg_NoDupNat_yi_hh => mapProg pid0 f0 l, y ∈ l
theorem mapProg_NoDupNat_ye_hh (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (e x : BpfProg) (hf : ∀ y, (f0 y).progId = y.progId) (hn : NoDupNat (l.map (·.progId))) (hm : e ∈ l) (hk : e.progId = pid0) (h : x ∈ mapProg pid0 f0 l) : (x ∈ l ∧ x.progId ≠ pid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapProg_progId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_BpfProg_progId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapProg_NoDupNat_ye_hh => x ∈ mapProg pid0 f0 l, e ∈ l
theorem mapProg_NoDupNat_yk (pid0 : Nat) (f0 : BpfProg → BpfProg) (l : List BpfProg) (hf : ∀ y, (f0 y).progId = y.progId) (hn : NoDupNat (l.map (·.progId))) (x : BpfProg) (h : x ∈ mapProg pid0 f0 l) : (x ∈ l ∧ x.progId ≠ pid0) ∨ ∃ y ∈ l, y.progId = pid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapProg_progId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem mapLink_yw (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (x : BpfLink) (h : x ∈ mapLink lid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.linkId = lid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapLink] at h
  | cons a0 t ih => simp only [mapLink] at h; grind
theorem mapLink_yz_hh (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (h : ∀ y ∈ l, y.linkId ≠ lid0) : mapLink lid0 f0 l = l := by
  induction l with
  | nil => simp [mapLink]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapLink, *]
theorem mapLink_linkId_yk_hh (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (hf : ∀ y, (f0 y).linkId = y.linkId) (hn : (l.map (·.linkId)).Nodup) (x : BpfLink) (h : x ∈ mapLink lid0 f0 l) : (x ∈ l ∧ x.linkId ≠ lid0) ∨ ∃ y ∈ l, y.linkId = lid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapLink] at h
  | cons a0 t ih => have hz := mapLink_yz_hh lid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapLink] at h; grind
theorem attachedLinksFor_mapLink_ym_hh (pid0 : Nat) (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (e : BpfLink) (hn : (l.map (·.linkId)).Nodup) (hm : e ∈ l) (hk : e.linkId = lid0) : attachedLinksFor pid0 (mapLink lid0 f0 l) + attachedLinksFor pid0 [e] = attachedLinksFor pid0 l + attachedLinksFor pid0 [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := mapLink_yz_hh lid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [mapLink, attachedLinksFor, w, hk]; try omega
    · have := i g; have c : ¬ (a0.linkId = lid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [mapLink, attachedLinksFor, c] at *; omega
theorem attachedLinksFor_mapLink_NoDupNat_yp_hh (pid0 : Nat) (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (e : BpfLink) (hn : NoDupNat (l.map (·.linkId))) (hm : e ∈ l) (hk : e.linkId = lid0) : attachedLinksFor pid0 (mapLink lid0 f0 l) + attachedLinksFor pid0 [e] = attachedLinksFor pid0 l + attachedLinksFor pid0 [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact attachedLinksFor_mapLink_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern attachedLinksFor_mapLink_NoDupNat_yp_hh => attachedLinksFor pid0 (mapLink lid0 f0 l), e ∈ l
theorem mapLink_getLink_fs (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (hf : ∀ y, (f0 y).linkId = y.linkId) : getLink lid0 (mapLink lid0 f0 l) = (getLink lid0 l).map f0 := by
  induction l with
  | nil => simp [mapLink, getLink]
  | cons a0 t ih => by_cases c : a0.linkId = lid0 <;> simp [mapLink, getLink, c, hf, ih]
theorem mapLink_getLink_fo (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (j : Nat) (hf : ∀ y, (f0 y).linkId = y.linkId) (hj : j ≠ lid0) : getLink j (mapLink lid0 f0 l) = getLink j l := by
  induction l with
  | nil => simp [mapLink, getLink]
  | cons a0 t ih => by_cases c : a0.linkId = lid0 <;> by_cases c2 : a0.linkId = j <;> first | (simp [mapLink, getLink, c, c2, hf, ih]; done) | (simp [mapLink, getLink, c, c2, hf, ih] <;> simp_all; done) | grind [mapLink, getLink]
theorem mapLink_NoDupNat_yi_hh (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (y : BpfLink) (hn : NoDupNat (l.map (·.linkId))) (h : y ∈ l) : (y ∈ mapLink lid0 f0 l ∧ y.linkId ≠ lid0) ∨ (f0 y ∈ mapLink lid0 f0 l ∧ y.linkId = lid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapLink_yz_hh lid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.linkId = lid0
      · exact Or.inr ⟨by simp [mapLink, c], c⟩
      · exact Or.inl ⟨by simp [mapLink, c], c⟩
    · by_cases c : a0.linkId = lid0
      · have e : y.linkId ≠ lid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapLink, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapLink, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapLink, c, q.1], q.2⟩
grind_pattern mapLink_NoDupNat_yi_hh => mapLink lid0 f0 l, y ∈ l
theorem mapLink_NoDupNat_ye_hh (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (e x : BpfLink) (hf : ∀ y, (f0 y).linkId = y.linkId) (hn : NoDupNat (l.map (·.linkId))) (hm : e ∈ l) (hk : e.linkId = lid0) (h : x ∈ mapLink lid0 f0 l) : (x ∈ l ∧ x.linkId ≠ lid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapLink_linkId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_BpfLink_linkId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapLink_NoDupNat_ye_hh => x ∈ mapLink lid0 f0 l, e ∈ l
theorem mapLink_NoDupNat_yk (lid0 : Nat) (f0 : BpfLink → BpfLink) (l : List BpfLink) (hf : ∀ y, (f0 y).linkId = y.linkId) (hn : NoDupNat (l.map (·.linkId))) (x : BpfLink) (h : x ∈ mapLink lid0 f0 l) : (x ∈ l ∧ x.linkId ≠ lid0) ∨ ∃ y ∈ l, y.linkId = lid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapLink_linkId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getProg_pk_hh (pid0 : Nat) (l : List BpfProg) (e : BpfProg) (h : getProg pid0 l = some e) : e ∈ l ∧ (e.progId == pid0) := by
  induction l generalizing e with
  | nil => simp [getProg] at h
  | cons a0 t ih => first | grind [getProg] | (simp only [getProg] at h; (repeat' split at h) <;> grind)
grind_pattern getProg_pk_hh => getProg pid0 l, some e
theorem getProg_pk (pid0 : Nat) (l : List BpfProg) (e : BpfProg) (h : getProg pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getProg] at h
  | cons a0 t ih => first | grind [getProg] | (simp only [getProg] at h; (repeat' split at h) <;> grind)
theorem getLink_pk_hh (lid0 : Nat) (l : List BpfLink) (e : BpfLink) (h : getLink lid0 l = some e) : e ∈ l ∧ (e.linkId == lid0) := by
  induction l generalizing e with
  | nil => simp [getLink] at h
  | cons a0 t ih => first | grind [getLink] | (simp only [getLink] at h; (repeat' split at h) <;> grind)
grind_pattern getLink_pk_hh => getLink lid0 l, some e
theorem getLink_pk (lid0 : Nat) (l : List BpfLink) (e : BpfLink) (h : getLink lid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getLink] at h
  | cons a0 t ih => first | grind [getLink] | (simp only [getLink] at h; (repeat' split at h) <;> grind)
theorem attachedLinksFor_ml_hh (pid0 : Nat) (l : List BpfLink) (e : BpfLink) (h : e ∈ l) : attachedLinksFor pid0 [e] ≤ attachedLinksFor pid0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [attachedLinksFor]; omega
                    · have := ih g; simp only [attachedLinksFor] at *; omega
grind_pattern attachedLinksFor_ml_hh => attachedLinksFor pid0 l, e ∈ l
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
def cn (g : BpfProg → Nat) : List BpfProg → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : BpfProg → Nat) (l : List BpfProg) (x : BpfProg) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : BpfProg → BpfProg) (l : List BpfProg) (p : BpfProg) (h : getProg i l = some p) (n : NoDupNat (l.map (·.progId))) (hk : (f p).progId = p.progId) : (p ∈ l ∧ p.progId = i) ∧ (mapProg i f l).map (·.progId) = l.map (·.progId) ∧ (∀ x ∈ mapProg i f l, x = f p ∨ (x ∈ l ∧ x.progId ≠ i)) ∧ (∀ g : BpfProg → Nat, cn g (mapProg i f l) + g p = cn g l + g (f p)) ∧ getProg i (mapProg i f l) = some (f p) ∧ f p ∈ mapProg i f l ∧ ∀ y ∈ l, y.progId ≠ i → y ∈ mapProg i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getProg] at h; simp only [mapProg]; split at h
    · rename_i z; cases h; have z' : p.progId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getProg]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.progId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getProg]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List BpfProg) (h : NoDupNat (l.map (·.progId))) (d : BpfProg) (m : d ∈ l) : getProg d.progId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getProg]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def t_cn (g : BpfLink → Nat) : List BpfLink → Nat | [] => 0 | b :: r => g b + t_cn g r
theorem t_ca (g : BpfLink → Nat) (l : List BpfLink) (x : BpfLink) : t_cn g (l ++ [x]) = t_cn g l + g x := by
  induction l with
  | nil => simp [t_cn]
  | cons a t ih => simp only [List.cons_append, t_cn, ih]; omega
theorem t_ku (i : Nat) (f : BpfLink → BpfLink) (l : List BpfLink) (p : BpfLink) (h : getLink i l = some p) (n : NoDupNat (l.map (·.linkId))) (hk : (f p).linkId = p.linkId) : (p ∈ l ∧ p.linkId = i) ∧ (mapLink i f l).map (·.linkId) = l.map (·.linkId) ∧ (∀ x ∈ mapLink i f l, x = f p ∨ (x ∈ l ∧ x.linkId ≠ i)) ∧ (∀ g : BpfLink → Nat, t_cn g (mapLink i f l) + g p = t_cn g l + g (f p)) ∧ getLink i (mapLink i f l) = some (f p) ∧ f p ∈ mapLink i f l ∧ ∀ y ∈ l, y.linkId ≠ i → y ∈ mapLink i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getLink] at h; simp only [mapLink]; split at h
    · rename_i z; cases h; have z' : p.linkId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [t_cn]; omega, by simp only [getLink]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.linkId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [t_cn]; omega, by simp only [getLink]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem t_mf (l : List BpfLink) (h : NoDupNat (l.map (·.linkId))) (d : BpfLink) (m : d ∈ l) : getLink d.linkId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getLink]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
def A (i : Nat) (l : BpfLink) : Nat := if l.attached && l.progId == i then 1 else 0
theorem s1 (i : Nat) (l : List BpfLink) : attachedLinksFor i l = t_cn (A i) l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [attachedLinksFor, t_cn, ih, A]
theorem cz (i : Nat) (l : List BpfLink) (h : ∀ x ∈ l, x.progId ≠ i) : t_cn (A i) l = 0 := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [t_cn, ih fun x m => h x (List.mem_cons_of_mem _ m), A]; rw [if_neg]; simp only [Bool.and_eq_true, beq_iff_eq]; exact fun k => h a (by simp) k.2
theorem ge (l : List BpfProg) (n : NoDupNat (l.map (·.progId))) (i : Nat) (m : i ∈ l.map (·.progId)) : ∃ p, getProg i l = some p := by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact ⟨x, by rw [← q]; exact mf _ n x m⟩
theorem up (s : BpfState) (h : ValidBpf s) (i : Nat) (l : BpfLink) (e : getLink i s.links = some l) (f : BpfLink → BpfLink) (hk : (f l).linkId = l.linkId) (P : List BpfProg) (hP : P.map (·.progId) = s.progs.map (·.progId)) (r : ∀ x ∈ P, ∃ p ∈ s.progs, x.progId = p.progId ∧ x.refcnt + A p.progId l = p.refcnt + A p.progId (f l))
    (v : (f l).refcnt = (f l).fdCount + (if (f l).pinned then 1 else 0) ∧ (f l).attached = decide (0 < (f l).refcnt) ∧ (f l).progId ∈ s.progs.map (·.progId)) (a b c d g : Nat) : ValidBpf ⟨P, mapLink i f s.links, s.nextProgId, s.nextLinkId, a, b, c, d, g⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := t_ku i f _ l e h2 hk; have n : NoDupNat (P.map (·.progId)) := by rw [hP]; exact h1
  refine ⟨n, by (try dsimp only); rw [a2]; exact h2, fun x m => ?_, fun x m => ?_⟩
  · obtain ⟨p, p1, p2, p3⟩ := r x m; obtain ⟨q1, q2, q3⟩ := h3 p p1; have c := a4 (A p.progId); rw [s1] at q3 ⊢; rw [p2]; exact ⟨q1, q2, by (try dsimp only); omega⟩
  · rcases a3 x m with q | q
    · rw [q, hk]; exact ⟨(h4 l a1).1, (h4 l a1).2.1, v.1, v.2.1, ge _ n _ (by rw [hP]; exact v.2.2)⟩
    · obtain ⟨b1, b2, b3, b4, p, b5⟩ := h4 x q.1; have k := (ku _ id _ p b5 h1 rfl).1
      exact ⟨b1, b2, b3, b4, ge _ n _ (by rw [hP]; exact List.mem_map.2 ⟨p, k.1, k.2⟩)⟩
theorem pi (s : BpfState) (h : ValidBpf s) (i : Nat) (l : BpfLink) (e : getLink i s.links = some l) : (l.refcnt = l.fdCount + (if l.pinned then 1 else 0) ∧ l.attached = decide (0 < l.refcnt)) ∧ ∃ p, getProg l.progId s.progs = some p ∧ l.progId ∈ s.progs.map (·.progId) := by
  obtain ⟨b1, b2, b3, b4, p, b5⟩ := h.2.2.2 l (t_ku i id _ l e h.2.1 rfl).1.1; have k := (ku _ id _ p b5 h.1 rfl).1; exact ⟨⟨b3, b4⟩, p, b5, List.mem_map.2 ⟨p, k.1, k.2⟩⟩
theorem dt (s : BpfState) (h : ValidBpf s) (i : Nat) (l : BpfLink) (e : getLink i s.links = some l) (f : BpfLink → BpfLink) (k1 : (f l).linkId = l.linkId) (k2 : (f l).progId = l.progId) (k3 : (f l).refcnt = l.refcnt - 1) (k4 : (f l).attached = !(l.refcnt - 1 == 0)) (k5 : (f l).refcnt = (f l).fdCount + (if (f l).pinned then 1 else 0)) (g : 0 < l.refcnt) (a b c d j : Nat) : ValidBpf ⟨if l.refcnt - 1 == 0 then mapProg l.progId (fun p => { p with refcnt := p.refcnt - 1 }) s.progs else s.progs, mapLink i f s.links, s.nextProgId, s.nextLinkId, a, b, c, d, j⟩ := by
  obtain ⟨⟨w1, w2⟩, p, e2, w3⟩ := pi s h i l e; have w2 : l.attached = true := by rw [w2]; simpa using g
  have v2 : (f l).attached = decide (0 < (f l).refcnt) := by rw [k4, k3]; rcases l.refcnt - 1 with _ | n <;> simp
  split
  · rename_i z; obtain ⟨⟨a1, a0⟩, a2, a3, -⟩ := ku l.progId (fun p => { p with refcnt := p.refcnt - 1 }) _ p e2 h.1 rfl
    refine up s h i l e f k1 _ a2 (fun x m => ?_) ⟨k5, v2, by rw [k2]; exact w3⟩ _ _ _ _ _
    rcases a3 x m with q | q
    · refine ⟨p, a1, by rw [q], ?_⟩; have := (h.2.2.1 p a1).2.2; rw [q, a0]; simp only [A, w2, k4, k2, z]; simp; omega
    · refine ⟨x, q.1, rfl, ?_⟩; simp only [A, k2]; rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun k => q.2 k.2.symm), if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun k => q.2 k.2.symm)]
  · rename_i z; refine up s h i l e f k1 _ rfl (fun x m => ⟨x, m, rfl, ?_⟩) ⟨k5, v2, by rw [k2]; exact w3⟩ _ _ _ _ _
    simp only [A, w2, k4, k2]; simp only [Bool.not_eq_true] at z; rw [z]; rfl
theorem sk (s : BpfState) (o : BpfOp) (hh : ValidBpf s ∧ 1 ≤ s.nextProgId ∧ 1 ≤ s.nextLinkId) : ValidBpf (stepBpf s o) ∧ 1 ≤ (stepBpf s o).nextProgId ∧ 1 ≤ (stepBpf s o).nextLinkId := by
  obtain ⟨h, g1, g2⟩ := hh; have ⟨h1, h2, h3, h4⟩ := h
  cases o with
  | loadProg =>
    have g : ∀ x ∈ s.progs, x.progId ≠ s.nextProgId := fun x m => by have := (h3 x m).2.1; omega
    have H : ∀ x ∈ s.links, ∃ p, getProg x.progId s.progs = some p ∧ p ∈ s.progs ∧ p.progId = x.progId := fun x m => by
      obtain ⟨p, e⟩ := (h4 x m).2.2.2.2; have k := (ku _ id _ p e h1 rfl).1; exact ⟨p, e, k.1, k.2⟩
    have n1 : NoDupNat ((s.progs ++ [(⟨s.nextProgId, 1⟩ : BpfProg)]).map (·.progId)) := by rw [List.map_append]; exact na _ _ h1 fun m => (by obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact g x m q)
    refine ⟨⟨n1, h2, fun x m => ?_, fun x m => ?_⟩, Nat.le_succ_of_le g1, g2⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨b1, b2, b3⟩ := h3 x m; exact ⟨b1, Nat.lt_succ_of_lt b2, b3⟩
      · rw [List.mem_singleton.1 m]; refine ⟨g1, Nat.lt_succ_self _, ?_⟩; simp only [stepBpf]; rw [s1, cz _ _ fun x m => (by obtain ⟨p, -, p2, p3⟩ := H x m; rw [← p3]; exact g p p2)]
    · obtain ⟨b1, b2, b3, b4, -⟩ := h4 x m; obtain ⟨p, -, p2, p3⟩ := H x m
      exact ⟨b1, b2, b3, b4, ge _ n1 _ (List.mem_map.2 ⟨p, List.mem_append_left _ p2, p3⟩)⟩
  | createLink i =>
    simp only [stepBpf]; split
    · exact ⟨h, g1, g2⟩
    · rename_i p e; obtain ⟨⟨a1, a0⟩, a2, a3, -⟩ := ku i (fun p => { p with refcnt := p.refcnt + 1 }) _ p e h1 rfl
      have n1 : NoDupNat ((mapProg i (fun p => { p with refcnt := p.refcnt + 1 }) s.progs).map (·.progId)) := by rw [a2]; exact h1
      refine ⟨⟨n1, by (try dsimp only); rw [List.map_append]; exact na _ _ h2 fun m => (by obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (h4 x m).2.1; (try dsimp only at q); omega), fun x m => ?_, fun x m => ?_⟩, g1, Nat.le_succ_of_le g2⟩
      · simp only [s1, t_ca]; simp only [s1] at h3; rcases a3 x m with q | q
        · obtain ⟨b1, b2, b3⟩ := h3 p a1; rw [q]; refine ⟨b1, b2, ?_⟩; simp [A, a0] at b3 ⊢; omega
        · obtain ⟨b1, b2, b3⟩ := h3 x q.1; refine ⟨b1, b2, ?_⟩; rw [show A x.progId ⟨s.nextLinkId, i, 1, false, true, 1⟩ = 0 from (by simp only [A]; rw [if_neg]; simp only [Bool.and_eq_true, beq_iff_eq]; exact fun k => q.2 k.2.symm)]; exact b3
      · rcases List.mem_append.1 m with m | m
        · obtain ⟨b1, b2, b3, b4, p', b5⟩ := h4 x m; have k := (ku _ id _ p' b5 h1 rfl).1
          exact ⟨b1, Nat.lt_succ_of_lt b2, b3, b4, ge _ n1 _ (by rw [a2]; exact List.mem_map.2 ⟨p', k.1, k.2⟩)⟩
        · rw [List.mem_singleton.1 m]; exact ⟨g2, Nat.lt_succ_self _, rfl, rfl, ge _ n1 _ (by rw [a2]; exact List.mem_map.2 ⟨p, a1, a0⟩)⟩
  | pinLink i =>
    simp only [stepBpf]; split
    · exact ⟨h, g1, g2⟩
    · rename_i l e; split
      · exact ⟨h, g1, g2⟩
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_true] at z; obtain ⟨⟨w1, w2⟩, p, e2, w3⟩ := pi s h i l e
        exact ⟨up s h i l e _ (by rfl) _ rfl (fun x m => ⟨x, m, rfl, rfl⟩) ⟨by (try dsimp only); rw [w1, z.2]; rfl, z.1.1.trans (by simp), w3⟩ _ _ _ _ _, g1, g2⟩
  | getPinnedLink i =>
    simp only [stepBpf]; split
    · exact ⟨h, g1, g2⟩
    · rename_i l e; split
      · exact ⟨h, g1, g2⟩
      · rename_i z; simp only [Bool.not_eq_true', Bool.not_eq_false] at z; obtain ⟨⟨w1, w2⟩, p, e2, w3⟩ := pi s h i l e
        exact ⟨up s h i l e _ (by rfl) _ rfl (fun x m => ⟨x, m, rfl, rfl⟩) ⟨by (try dsimp only); omega, by (try dsimp only); rw [w2, w1, z]; simp, w3⟩ _ _ _ _ _, g1, g2⟩
  | unpinLink i =>
    simp only [stepBpf]; split
    · exact ⟨h, g1, g2⟩
    · rename_i l e; split
      · exact ⟨h, g1, g2⟩
      · rename_i z; simp only [Bool.not_eq_true', Bool.not_eq_false] at z; have w1 := (pi s h i l e).1.1; rw [z] at w1; simp only [if_true] at w1
        exact ⟨dt s h i l e _ (by rfl) (by rfl) (by rfl) (by rfl) (by (try dsimp only); simp; omega) (by omega) _ _ _ _ _, g1, g2⟩
  | closeLinkFd i =>
    simp only [stepBpf]; split
    · exact ⟨h, g1, g2⟩
    · rename_i l e; split
      · exact ⟨h, g1, g2⟩
      · rename_i z; have z : l.fdCount ≠ 0 := by simpa using z
        have w1 := (pi s h i l e).1.1
        exact ⟨dt s h i l e _ (by rfl) (by rfl) (by rfl) (by rfl) (by (try dsimp only); omega) (by omega) _ _ _ _ _, g1, g2⟩
  | updateLink i a b =>
    simp only [stepBpf]; split
    · rename_i l r e e3; split
      · exact ⟨h, g1, g2⟩
      · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at z; have z1 : l.progId = a := by simpa using z.1.2
        have z2 : a ≠ b := by simpa using z.2
        obtain ⟨⟨w1, w2⟩, p, e2, w3⟩ := pi s h i l e; rw [z1] at e2 w3
        obtain ⟨⟨a1, a0⟩, a2, a3, -, -, -, a7⟩ := ku a (fun p => { p with refcnt := p.refcnt - 1 }) _ p e2 h1 rfl
        have n1 : NoDupNat ((mapProg a (fun p => { p with refcnt := p.refcnt - 1 }) s.progs).map (·.progId)) := by rw [a2]; exact h1
        have k := (ku b id _ r e3 h1 rfl).1; have e4 : getProg b (mapProg a (fun p => { p with refcnt := p.refcnt - 1 }) s.progs) = some r := by have := mf _ n1 r (a7 r k.1 (by rw [k.2]; exact z2.symm)); rw [k.2] at this; exact this
        obtain ⟨⟨d1, d0⟩, d2, d3, -⟩ := ku b (fun p => { p with refcnt := p.refcnt + 1 }) _ r e4 n1 rfl
        have at' := z.1.1.1
        refine ⟨up s h i l e (fun x => { x with progId := b }) rfl _ (d2.trans a2) (fun x m => ?_) ⟨w1, w2, List.mem_map.2 ⟨r, k.1, k.2⟩⟩ _ _ _ _ _, g1, g2⟩
        rcases d3 x m with q | ⟨q, q'⟩
        · refine ⟨r, k.1, by rw [q], ?_⟩; rw [q, k.2]; simp [A, at', z1, z2]
        · rcases a3 x q with u | ⟨u, u'⟩
          · refine ⟨p, a1, by rw [u], ?_⟩; have c := (h3 p a1).2.2; rw [u, a0]; simp [A, at', z1, z2.symm]; omega
          · refine ⟨x, u, rfl, ?_⟩; simp [A, at', z1, Ne.symm u', Ne.symm q']
    · exact ⟨h, g1, g2⟩
theorem V (l : List BpfOp) (s : BpfState) (h : ValidBpf s ∧ 1 ≤ s.nextProgId ∧ 1 ≤ s.nextLinkId) : ValidBpf (runBpf s l) := by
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
--nohint ku
--nohint mf
--nohint t_cn
--nohint t_ca
--nohint t_ku
--nohint t_mf
--nohint A
--nohint s1
--nohint cz
--nohint ge
--nohint up
--nohint pi
--nohint dt
--nohint sk
--nohint V



theorem run_ok (ops : List BpfOp) (s : BpfState) (h : ValidBpf s) (hf : False) : ValidBpf (runBpf s ops) := hf.elim

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact V _ _ ⟨⟨trivial, trivial, fun x m => (by cases m), fun x m => (by cases m)⟩, Nat.le_refl _, Nat.le_refl _⟩
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · grind [ValidBpf, stepBpf, NoDupNat, getProg, mapProg, getLink, mapLink, attachedLinksFor, getProg_mem, getProg_none, getProg_isNone, mapProg_mem, mapProg_same, mapProg_other, getLink_mem, getLink_none, getLink_isNone, mapLink_mem, mapLink_same, mapLink_other, mapProg_length, mapLink_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProg_gs, getProg_gn, getLink_gs, getLink_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, attachedLinksFor_app_add, attachedLinksFor_mapLink, attachedLinksFor_getLink_ge, NoDupNat_progId_ap_id, NoDupNat_progId_mapProg_id, NoDupNat_linkId_ap_id, NoDupNat_linkId_mapLink_id, NoDupNat_progId_mapLink_id, attachedLinksFor_getLink_fle, mapProg_yw, mapProg_getProg_fs, mapProg_getProg_fo, mapProg_NoDupNat_yk, mapLink_yw, mapLink_getLink_fs, mapLink_getLink_fo, mapLink_NoDupNat_yk, getProg_pk, getLink_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
