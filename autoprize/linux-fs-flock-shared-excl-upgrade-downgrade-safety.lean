/-
  AutoPrize (autoprize.org), problem linux-fs-flock-shared-excl-upgrade-downgrade-safety
  Accepted 2026-12-31, proof id 60050, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findHolder_mem (k : Nat) (l : List FlockHolder) (e : FlockHolder) (h : findHolder k l = some e) : e ∈ l ∧ e.ofd = k := by
  induction l <;> first | grind [findHolder] | grind (splits := 20) [findHolder, Option.isSome]
theorem findHolder_none (k : Nat) (l : List FlockHolder) (h : findHolder k l = none) : ∀ e ∈ l, e.ofd ≠ k := by
  induction l <;> first | grind [findHolder] | grind (splits := 20) [findHolder, Option.isSome]
theorem findHolder_isNone (k : Nat) (l : List FlockHolder) (h : (findHolder k l).isSome = false) : findHolder k l = none := by
  induction l <;> first | grind [findHolder, Option.isSome] | grind (splits := 20) [findHolder, Option.isSome, Option.isSome]
theorem findHolder_uniq (l : List FlockHolder) (e : FlockHolder) (hn : NoDupOfds l) (h : e ∈ l) : findHolder e.ofd l = some e := by
  induction l <;> first | grind [findHolder, NoDupOfds] | grind (splits := 20) [findHolder, NoDupOfds, Option.isSome]
theorem rmHolder_len (k : Nat) (l : List FlockHolder) (e : FlockHolder) (h : findHolder k l = some e) : (rmHolder k l).length + 1 = l.length := by
  induction l <;> first | grind [findHolder, rmHolder] | grind (splits := 20) [findHolder, rmHolder, Option.isSome]
theorem rmHolder_mem (k : Nat) (l : List FlockHolder) (x : FlockHolder) (h : x ∈ rmHolder k l) : x ∈ l := by
  induction l <;> first | grind [rmHolder] | grind (splits := 20) [rmHolder, Option.isSome]
theorem NoDupOfds_rmHolder (k : Nat) (l : List FlockHolder) (h : NoDupOfds l) : NoDupOfds (rmHolder k l) := by
  induction l <;> first | grind [rmHolder, NoDupOfds, rmHolder_mem] | grind (splits := 20) [rmHolder, NoDupOfds, rmHolder_mem, Option.isSome]
theorem rmHolder_ne (k : Nat) (l : List FlockHolder) (x : FlockHolder) (hn : NoDupOfds l) (h : x ∈ rmHolder k l) : x.ofd ≠ k := by
  induction l <;> first | grind [rmHolder, NoDupOfds, rmHolder_mem] | grind (splits := 20) [rmHolder, NoDupOfds, rmHolder_mem, Option.isSome]
theorem NoDupOfds_append (l : List FlockHolder) (a : FlockHolder) (h : NoDupOfds l) (h2 : ∀ x ∈ l, x.ofd ≠ a.ofd) : NoDupOfds (l ++ [a]) := by
  induction l <;> first | grind [NoDupOfds] | grind (splits := 20) [NoDupOfds, Option.isSome]
theorem updHolder_len_le (ofd : Nat) (m : FlockMode) (l : List FlockHolder) : (updHolder ofd m l).length ≤ l.length := by
  induction l <;> first | grind [updHolder] | grind (splits := 20) [updHolder, Option.isSome]
theorem updHolder_len_eq (ofd : Nat) (m : FlockMode) (l : List FlockHolder) : (updHolder ofd m l).length = l.length := by
  induction l <;> first | grind [updHolder] | grind (splits := 20) [updHolder, Option.isSome]
theorem updHolder_key (ofd : Nat) (m : FlockMode) (l : List FlockHolder) (x : FlockHolder) (h : x ∈ updHolder ofd m l) : ∃ y ∈ l, y.ofd = x.ofd := by
  induction l <;> first | grind [updHolder] | grind (splits := 20) [updHolder, Option.isSome]
theorem NoDupOfds_updHolder_p (ofd : Nat) (m : FlockMode) (l : List FlockHolder) (h : NoDupOfds l) : NoDupOfds (updHolder ofd m l) := by
  induction l <;> first | grind [updHolder, NoDupOfds, updHolder_key] | grind (splits := 20) [updHolder, NoDupOfds, updHolder_key, Option.isSome]
theorem NoDupOfds_cat_ofd (l m : List FlockHolder) : NoDupOfds (l ++ m) ↔ NoDupOfds l ∧ NoDupOfds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ofd ≠ y.ofd := by
  induction l <;> first | grind [NoDupOfds] | grind (splits := 20) [NoDupOfds, Option.isSome]
theorem findHolder_gs (ofd : Nat) (l : List FlockHolder) (x : FlockHolder) (h : findHolder ofd l = some x) : x ∈ l ∧ (x.ofd == ofd) := by
  induction l <;> first | grind [findHolder] | grind (splits := 20) [findHolder, Option.isSome]
theorem findHolder_gn (ofd : Nat) (l : List FlockHolder) (h : findHolder ofd l = none) : ∀ x ∈ l, ¬(x.ofd == ofd) := by
  induction l <;> first | grind [findHolder] | grind (splits := 20) [findHolder, Option.isSome]
theorem rmHolder_gm (ofd : Nat) (l : List FlockHolder) (x : FlockHolder) (h : x ∈ rmHolder ofd l) : x ∈ l := by
  induction l <;> first | grind [rmHolder] | grind (splits := 20) [rmHolder, Option.isSome]
theorem rmHolder_gk (ofd : Nat) (l : List FlockHolder) (x : FlockHolder) (h : x ∈ l) (hc : ¬(x.ofd == ofd)) : x ∈ rmHolder ofd l := by
  induction l <;> first | grind [rmHolder] | grind (splits := 20) [rmHolder, Option.isSome]
theorem rmHolder_findHolder_gl (ofd : Nat) (l : List FlockHolder) (h : (findHolder ofd l).isSome = true) : (rmHolder ofd l).length + 1 = l.length := by
  induction l <;> first | grind [rmHolder, findHolder, Option.isSome] | grind (splits := 20) [rmHolder, findHolder, Option.isSome, Option.isSome]
theorem rmHolder_idn (k : Nat) (l : List FlockHolder) (h : ∀ e ∈ l, e.ofd ≠ k) : rmHolder k l = l := by
  induction l <;> first | grind [rmHolder] | grind (splits := 20) [rmHolder, Option.isSome]
theorem rmHolder_findHolder_l (k : Nat) (l : List FlockHolder) (e : FlockHolder) (h : NoDupOfds l) (h2 : findHolder k l = some e) : (rmHolder k l).length + 1 = l.length := by
  induction l <;> first | grind [NoDupOfds, rmHolder, findHolder, rmHolder_idn] | grind (splits := 20) [NoDupOfds, rmHolder, findHolder, rmHolder_idn, Option.isSome]
theorem countFlockMode_findHolder_ge (m : FlockMode) (k : Nat) (l : List FlockHolder) (e : FlockHolder) (h : findHolder k l = some e) : ((if e.mode == m then 1 else 0)) ≤ countFlockMode m l := by
  induction l <;> first | grind [findHolder, countFlockMode] | grind (splits := 20) [findHolder, countFlockMode, Option.isSome]
theorem NoDupOfds_n_hh (l : List FlockHolder) : (NoDupOfds l) ↔ (l.map (·.ofd)).Nodup := by
  induction l with
  | nil => simp [NoDupOfds]
  | cons a0 t ih => simp only [NoDupOfds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupOfds_ap_id (a : FlockHolder) (l : List FlockHolder) (h : NoDupOfds l) (h2 : ∀ x ∈ l, x.ofd ≠ a.ofd) : NoDupOfds (l ++ [a]) := by
  rw [NoDupOfds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updHolder_ofd_s_hh (ofd : Nat) (m : FlockMode) (l : List FlockHolder) : ((updHolder ofd m l).map (·.ofd)).Sublist (l.map (·.ofd)) := by
  induction l with
  | nil => simp [updHolder]
  | cons a0 t ih =>
    simp only [updHolder, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOfds_updHolder_id (ofd : Nat) (m : FlockMode) (l : List FlockHolder) (h : NoDupOfds l) : NoDupOfds (updHolder ofd m l) := by
  rw [NoDupOfds_n_hh] at h ⊢; exact h.sublist (updHolder_ofd_s_hh ofd m l)
theorem rmHolder_ofd_s_hh (ofd : Nat) (l : List FlockHolder) : ((rmHolder ofd l).map (·.ofd)).Sublist (l.map (·.ofd)) := by
  induction l with
  | nil => simp [rmHolder]
  | cons a0 t ih =>
    simp only [rmHolder, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupOfds_rmHolder_id (ofd : Nat) (l : List FlockHolder) (h : NoDupOfds l) : NoDupOfds (rmHolder ofd l) := by
  rw [NoDupOfds_n_hh] at h ⊢; exact h.sublist (rmHolder_ofd_s_hh ofd l)
theorem countFlockMode_findHolder_fle (m : FlockMode) (k0 : Nat) (l0 : List FlockHolder) (e0 : FlockHolder) (h : findHolder k0 l0 = some e0) : (if e0.mode == m then 1 else 0) ≤ countFlockMode m l0 := by
  induction l0 with
  | nil => simp [findHolder] at h
  | cons a0 t0 ih =>
    simp only [findHolder] at h; split at h
    · cases h; simp only [countFlockMode]; omega
    · have := ih h; simp only [countFlockMode]; omega
theorem countFlockMode_rmHolder_frm (m : FlockMode) (k0 : Nat) (l0 : List FlockHolder) (e0 : FlockHolder) (h : findHolder k0 l0 = some e0) : countFlockMode m (rmHolder k0 l0) + (if e0.mode == m then 1 else 0) = countFlockMode m l0 := by
  induction l0 with
  | nil => simp [findHolder] at h
  | cons a0 t0 ih =>
    simp only [findHolder] at h; simp only [rmHolder]; split at h
    · rename_i c; cases h; simp only [c, if_true, countFlockMode]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countFlockMode]; omega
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
theorem NoDupOfds_FlockHolder_ofd_uq_hh (l : List FlockHolder) (hn : NoDupOfds l) (x y : FlockHolder) (hx : x ∈ l) (hy : y ∈ l) (e : x.ofd = y.ofd) : x = y := by
  rw [NoDupOfds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updHolder_yw (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (x : FlockHolder) (h : x ∈ updHolder ofd0 m0 l) : x ∈ l ∨ ∃ y ∈ l, y.ofd = ofd0 ∧ x = (fun w1 : FlockHolder => { w1 with mode := m0 }) y := by
  induction l with
  | nil => simp [updHolder] at h
  | cons a0 t ih => simp only [updHolder] at h; grind
theorem updHolder_yz_hh (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (h : ∀ y ∈ l, y.ofd ≠ ofd0) : updHolder ofd0 m0 l = l := by
  induction l with
  | nil => simp [updHolder]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updHolder, *]
theorem updHolder_ofd_yk_hh (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (hf : ∀ y, ((fun w1 : FlockHolder => { w1 with mode := m0 }) y).ofd = y.ofd) (hn : (l.map (·.ofd)).Nodup) (x : FlockHolder) (h : x ∈ updHolder ofd0 m0 l) : (x ∈ l ∧ x.ofd ≠ ofd0) ∨ ∃ y ∈ l, y.ofd = ofd0 ∧ x = (fun w1 : FlockHolder => { w1 with mode := m0 }) y := by
  induction l with
  | nil => simp [updHolder] at h
  | cons a0 t ih => have hz := updHolder_yz_hh ofd0 m0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updHolder] at h; grind
theorem countFlockMode_updHolder_ym_hh (m0 : FlockMode) (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (e : FlockHolder) (hn : (l.map (·.ofd)).Nodup) (hm : e ∈ l) (hk : e.ofd = ofd0) : countFlockMode m0 (updHolder ofd0 m0 l) + countFlockMode m0 [e] = countFlockMode m0 l + countFlockMode m0 [(fun w1 : FlockHolder => { w1 with mode := m0 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updHolder_yz_hh ofd0 m0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updHolder, countFlockMode, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ofd = ofd0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updHolder, countFlockMode, c] at *; omega
theorem updHolder_findHolder_fs (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (hf : ∀ y, ((fun w1 : FlockHolder => { w1 with mode := m0 }) y).ofd = y.ofd) : findHolder ofd0 (updHolder ofd0 m0 l) = (findHolder ofd0 l).map (fun w1 : FlockHolder => { w1 with mode := m0 }) := by
  induction l with
  | nil => simp [updHolder, findHolder]
  | cons a0 t ih => by_cases c : a0.ofd = ofd0 <;> simp [updHolder, findHolder, c, hf, ih]
theorem updHolder_findHolder_fo (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (j : Nat) (hf : ∀ y, ((fun w1 : FlockHolder => { w1 with mode := m0 }) y).ofd = y.ofd) (hj : j ≠ ofd0) : findHolder j (updHolder ofd0 m0 l) = findHolder j l := by
  induction l with
  | nil => simp [updHolder, findHolder]
  | cons a0 t ih => by_cases c : a0.ofd = ofd0 <;> by_cases c2 : a0.ofd = j <;> first | (simp [updHolder, findHolder, c, c2, hf, ih]; done) | (simp [updHolder, findHolder, c, c2, hf, ih] <;> simp_all; done) | grind [updHolder, findHolder]
theorem updHolder_NoDupOfds_yi_hh (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (y : FlockHolder) (hn : NoDupOfds l) (h : y ∈ l) : (y ∈ updHolder ofd0 m0 l ∧ y.ofd ≠ ofd0) ∨ ((fun w1 : FlockHolder => { w1 with mode := m0 }) y ∈ updHolder ofd0 m0 l ∧ y.ofd = ofd0) := by
  rw [NoDupOfds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updHolder_yz_hh ofd0 m0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.ofd = ofd0
      · exact Or.inr ⟨by simp [updHolder, c], c⟩
      · exact Or.inl ⟨by simp [updHolder, c], c⟩
    · by_cases c : a0.ofd = ofd0
      · have e : y.ofd ≠ ofd0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updHolder, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updHolder, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updHolder, c, q.1], q.2⟩
grind_pattern updHolder_NoDupOfds_yi_hh => updHolder ofd0 m0 l, y ∈ l
theorem updHolder_NoDupOfds_ye_hh (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (e x : FlockHolder) (hf : ∀ y, ((fun w1 : FlockHolder => { w1 with mode := m0 }) y).ofd = y.ofd) (hn : NoDupOfds l) (hm : e ∈ l) (hk : e.ofd = ofd0) (h : x ∈ updHolder ofd0 m0 l) : (x ∈ l ∧ x.ofd ≠ ofd0) ∨ x = (fun w1 : FlockHolder => { w1 with mode := m0 }) e := by
  have q := hn; rw [NoDupOfds_n_hh] at q
  rcases updHolder_ofd_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupOfds_FlockHolder_ofd_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updHolder_NoDupOfds_ye_hh => x ∈ updHolder ofd0 m0 l, e ∈ l
theorem updHolder_NoDupOfds_yk (ofd0 : Nat) (m0 : FlockMode) (l : List FlockHolder) (hf : ∀ y, ((fun w1 : FlockHolder => { w1 with mode := m0 }) y).ofd = y.ofd) (hn : NoDupOfds l) (x : FlockHolder) (h : x ∈ updHolder ofd0 m0 l) : (x ∈ l ∧ x.ofd ≠ ofd0) ∨ ∃ y ∈ l, y.ofd = ofd0 ∧ x = (fun w1 : FlockHolder => { w1 with mode := m0 }) y := by
  rw [NoDupOfds_n_hh] at hn; exact updHolder_ofd_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findHolder_pk_hh (ofd0 : Nat) (l : List FlockHolder) (e : FlockHolder) (h : findHolder ofd0 l = some e) : e ∈ l ∧ (e.ofd == ofd0) := by
  induction l generalizing e with
  | nil => simp [findHolder] at h
  | cons a0 t ih => first | grind [findHolder] | (simp only [findHolder] at h; (repeat' split at h) <;> grind)
grind_pattern findHolder_pk_hh => findHolder ofd0 l, some e
theorem findHolder_pk (ofd0 : Nat) (l : List FlockHolder) (e : FlockHolder) (h : findHolder ofd0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findHolder] at h
  | cons a0 t ih => first | grind [findHolder] | (simp only [findHolder] at h; (repeat' split at h) <;> grind)
theorem countFlockMode_ml_hh (m0 : FlockMode) (l : List FlockHolder) (e : FlockHolder) (h : e ∈ l) : countFlockMode m0 [e] ≤ countFlockMode m0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countFlockMode]; omega
                    · have := ih g; simp only [countFlockMode] at *; omega
grind_pattern countFlockMode_ml_hh => countFlockMode m0 l, e ∈ l
theorem rmHolder_rz_hh (ofd0 : Nat) (l : List FlockHolder) (h : ∀ y ∈ l, y.ofd ≠ ofd0) : rmHolder ofd0 l = l := by
  induction l with
  | nil => simp [rmHolder]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [rmHolder, *]
theorem rmHolder_rk_hh (ofd0 : Nat) (l : List FlockHolder) (hn : (l.map (·.ofd)).Nodup) (x : FlockHolder) : x ∈ rmHolder ofd0 l ↔ x ∈ l ∧ x.ofd ≠ ofd0 := by
  induction l with
  | nil => simp [rmHolder]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := rmHolder_rz_hh ofd0 t; have hm : ∀ y ∈ t, y.ofd ≠ a0.ofd := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.ofd = ofd0
    · have w := hz (by rw [← c]; exact hm); simp [rmHolder, c, w]; grind
    · simp [rmHolder, c, i]; grind
theorem countFlockMode_rmHolder_rm_hh (m0 : FlockMode) (ofd0 : Nat) (l : List FlockHolder) (e : FlockHolder) (hn : (l.map (·.ofd)).Nodup) (hm : e ∈ l) (hk : e.ofd = ofd0) : countFlockMode m0 (rmHolder ofd0 l) + countFlockMode m0 [e] = countFlockMode m0 l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := rmHolder_rz_hh ofd0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [rmHolder, countFlockMode, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ofd = ofd0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [rmHolder, countFlockMode, c] at *; omega
theorem List_length_rmHolder_rm_hh  (ofd0 : Nat) (l : List FlockHolder) (e : FlockHolder) (hn : (l.map (·.ofd)).Nodup) (hm : e ∈ l) (hk : e.ofd = ofd0) : List.length  (rmHolder ofd0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := rmHolder_rz_hh ofd0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [rmHolder, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ofd = ofd0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [rmHolder, List.length_cons, c] at *; omega
theorem rmHolder_NoDupOfds_ri (ofd0 : Nat) (l : List FlockHolder) (hn : NoDupOfds l) (x : FlockHolder) (h : x ∈ rmHolder ofd0 l) : x ∈ l ∧ x.ofd ≠ ofd0 := by
  rw [NoDupOfds_n_hh] at hn; exact (rmHolder_rk_hh _ l hn x).1 h
theorem countFlockMode_rmHolder_NoDupOfds_rp_hh (m0 : FlockMode) (ofd0 : Nat) (l : List FlockHolder) (e : FlockHolder) (hn : NoDupOfds l) (hm : e ∈ l) (hk : e.ofd = ofd0) : countFlockMode m0 (rmHolder ofd0 l) + countFlockMode m0 [e] = countFlockMode m0 l := by
  rw [NoDupOfds_n_hh] at hn; exact countFlockMode_rmHolder_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countFlockMode_rmHolder_NoDupOfds_rp_hh => countFlockMode m0 (rmHolder ofd0 l), e ∈ l
theorem List_length_rmHolder_NoDupOfds_rp_hh  (ofd0 : Nat) (l : List FlockHolder) (e : FlockHolder) (hn : NoDupOfds l) (hm : e ∈ l) (hk : e.ofd = ofd0) : List.length  (rmHolder ofd0 l) + List.length  [e] = List.length  l := by
  rw [NoDupOfds_n_hh] at hn; exact List_length_rmHolder_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_rmHolder_NoDupOfds_rp_hh => List.length  (rmHolder ofd0 l), e ∈ l
theorem countFlockMode_rmHolder_lx_hh (m1 : FlockMode) (ofd0 : Nat) (l : List FlockHolder) : countFlockMode m1 (rmHolder ofd0 l) ≤ countFlockMode m1 l := by
  induction l with
  | nil => simp [rmHolder, countFlockMode]
  | cons a0 t ih => simp only [rmHolder, countFlockMode]; (repeat' split) <;> simp_all [countFlockMode] <;> omega
grind_pattern countFlockMode_rmHolder_lx_hh => countFlockMode m1 (rmHolder ofd0 l)
theorem NoDupOfds_pw_hh (l : List FlockHolder) : NoDupOfds l ↔ l.Pairwise (fun uu vv => uu.ofd ≠ vv.ofd) := by
  induction l with
  | nil => simp [NoDupOfds]
  | cons a t ih => first | (simp only [NoDupOfds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupOfds]
    | cons c u =>
      simp only [NoDupOfds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupOfds_sl_hh (l m : List FlockHolder) (h : m.Sublist l) (h2 : NoDupOfds l) : NoDupOfds m := by
  rw [NoDupOfds_pw_hh] at *; exact h2.sublist h
theorem NoDupOfds_tail_sq (l : List FlockHolder) (h : NoDupOfds l) : NoDupOfds l.tail := NoDupOfds_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupOfds_dropLast_sq (l : List FlockHolder) (h : NoDupOfds l) : NoDupOfds l.dropLast := NoDupOfds_sl_hh _ _ (List.dropLast_sublist _) h
theorem rmHolder_sb_hh (ofd0 : Nat) (l : List FlockHolder) : (rmHolder ofd0 l).Sublist l := by
  induction l with
  | nil => simp [rmHolder]
  | cons a0 t ih => simp only [rmHolder]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NoDupOfds_rmHolder_sq (ofd0 : Nat) (l : List FlockHolder) (h : NoDupOfds l) : NoDupOfds (rmHolder ofd0 l) := NoDupOfds_sl_hh _ _ (rmHolder_sb_hh ofd0 l) h
--auto
theorem cf (k : Nat) (m m2 : FlockMode) (l : List FlockHolder) (h : FlockHolder) (e : findHolder k l = some h) : countFlockMode m (updHolder k m2 l) + (if h.mode = m then 1 else 0) = countFlockMode m l + (if m2 = m then 1 else 0) := by
  induction l with
  | nil => simp [findHolder] at e
  | cons a t ih =>
    simp only [findHolder] at e; simp only [updHolder]; split at e
    · cases e; rename_i c; simp only [c, if_true, countFlockMode, beq_iff_eq]; omega
    · rename_i c; have := ih e; simp only [c]; simp only [Bool.false_eq_true, if_false, countFlockMode, beq_iff_eq] at *; omega
--nohint cf

set_option maxHeartbeats 0 in
theorem step_ok (s : FlockState) (op : FlockOp) (h : ValidFlock s) : ValidFlock (stepFlock s op) := by
  simp only [ValidFlock] at h
  cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFlock]); (repeat' apply And.intro)))
  · grind [findHolder, updHolder, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, NoDupOfds_ap_id, NoDupOfds_updHolder_id, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq]
  · have q := cf _ FlockMode.shared FlockMode.shared _ _ (by assumption); simp only [*] at q ⊢; simp at q; have := h.2.1; omega
  · have q := cf _ FlockMode.excl FlockMode.shared _ _ (by assumption); simp only [*] at q ⊢; simp at q; have := h.2.2.1; omega
  · grind [findHolder, updHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, updHolder_len_le, updHolder_len_eq, updHolder_key, findHolder_gs, findHolder_gn, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, findHolder_pk]
  · omega
  · omega
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, NoDupOfds_append, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, NoDupOfds_ap_id, findHolder_pk, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq]
  · grind [findHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · omega
  · omega
  · grind [findHolder, updHolder, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, NoDupOfds_ap_id, NoDupOfds_updHolder_id, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq]
  · have q := cf _ FlockMode.shared FlockMode.excl _ _ (by assumption); simp only [*] at q ⊢; simp at q; have := h.2.1; omega
  · have q := cf _ FlockMode.excl FlockMode.excl _ _ (by assumption); simp only [*] at q ⊢; simp at q; have := h.2.2.1; omega
  · grind [findHolder, updHolder, findHolder_mem, findHolder_none, findHolder_isNone, updHolder_len_le, updHolder_len_eq, updHolder_key, findHolder_gs, findHolder_gn, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, findHolder_pk]
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, NoDupOfds_append, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, NoDupOfds_ap_id, findHolder_pk, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq]
  · grind [findHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_gs, findHolder_gn, findHolder_pk]
  · grind [findHolder, rmHolder, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, NoDupOfds_ap_id, NoDupOfds_rmHolder_id, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [findHolder, rmHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, rmHolder_len, rmHolder_mem, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, findHolder_pk]
  · grind [findHolder, rmHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, rmHolder_len, rmHolder_mem, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, findHolder_pk]
  · grind [findHolder, rmHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, rmHolder_len, rmHolder_mem, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, findHolder_pk]
  · omega
  · omega
  · grind [findHolder, rmHolder, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, NoDupOfds_ap_id, NoDupOfds_rmHolder_id, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [findHolder, rmHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, rmHolder_len, rmHolder_mem, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, findHolder_pk]
  · grind [findHolder, rmHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, rmHolder_len, rmHolder_mem, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, findHolder_pk]
  · grind [findHolder, rmHolder, countFlockMode, findHolder_mem, findHolder_none, findHolder_isNone, rmHolder_len, rmHolder_mem, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, findHolder_pk]
  · omega
  · omega
theorem run_ok (ops : List FlockOp) : ∀ s, ValidFlock s → ValidFlock (runFlock s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFlock (initFlock ) := by
  first | (simp [ValidFlock, initFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]; done) | grind [ValidFlock, initFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq] | (simp [ValidFlock, initFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]; omega)
theorem reach_ok  (ops : List FlockOp) : ValidFlock (runFlock (initFlock ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFlock (initFlock ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFlock, initFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]; done) | grind [ValidFlock, initFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq] | (simp [ValidFlock, initFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]; omega))
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · grind [ValidFlock, stepFlock, findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]
  · (simp_all [findHolder, updHolder, rmHolder, countFlockMode, initFlock, stepFlock, runFlock, NoDupOfds, ValidFlock, flockWitnessTrace, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | rfl | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | rfl | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | rfl | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | rfl | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFlock]) <;> (repeat' split) <;> first | rfl | grind [findHolder, updHolder, rmHolder, countFlockMode, NoDupOfds, findHolder_mem, findHolder_none, findHolder_isNone, findHolder_uniq, rmHolder_len, rmHolder_mem, NoDupOfds_rmHolder, rmHolder_ne, NoDupOfds_append, updHolder_len_le, updHolder_len_eq, updHolder_key, NoDupOfds_updHolder_p, NoDupOfds_cat_ofd, findHolder_gs, findHolder_gn, rmHolder_gm, rmHolder_gk, rmHolder_findHolder_gl, rmHolder_idn, rmHolder_findHolder_l, countFlockMode_findHolder_ge, NoDupOfds_ap_id, NoDupOfds_updHolder_id, NoDupOfds_rmHolder_id, countFlockMode_findHolder_fle, countFlockMode_rmHolder_frm, updHolder_yw, updHolder_findHolder_fs, updHolder_findHolder_fo, updHolder_NoDupOfds_yk, findHolder_pk, rmHolder_NoDupOfds_ri, NoDupOfds_tail_sq, NoDupOfds_dropLast_sq, NoDupOfds_rmHolder_sq]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
