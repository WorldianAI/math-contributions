/-
  AutoPrize (autoprize.org), problem linux-net-bridge-fdb-ageing-flush-fsm
  Accepted 2026-12-31, proof id 60118, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem lookupMac_mem (k : Nat) (l : List FdbEntry) (e : FdbEntry) (h : lookupMac k l = some e) : e ∈ l ∧ e.mac = k := by
  induction l <;> first | grind [lookupMac] | grind (splits := 20) [lookupMac, Option.isSome]
theorem lookupMac_none (k : Nat) (l : List FdbEntry) (h : lookupMac k l = none) : ∀ e ∈ l, e.mac ≠ k := by
  induction l <;> first | grind [lookupMac] | grind (splits := 20) [lookupMac, Option.isSome]
theorem lookupMac_isNone (k : Nat) (l : List FdbEntry) (h : (lookupMac k l).isSome = false) : lookupMac k l = none := by
  induction l <;> first | grind [lookupMac, Option.isSome] | grind (splits := 20) [lookupMac, Option.isSome, Option.isSome]
theorem replaceMac_len_le (m : Nat) (upd : FdbEntry) (l : List FdbEntry) : (replaceMac m upd l).length ≤ l.length := by
  induction l <;> first | grind [replaceMac] | grind (splits := 20) [replaceMac, Option.isSome]
theorem replaceMac_len_eq (m : Nat) (upd : FdbEntry) (l : List FdbEntry) : (replaceMac m upd l).length = l.length := by
  induction l <;> first | grind [replaceMac] | grind (splits := 20) [replaceMac, Option.isSome]
theorem allUpdatedLe_cat (k : Nat) (l m : List FdbEntry) : allUpdatedLe k (l ++ m) ↔ allUpdatedLe k l ∧ allUpdatedLe k m := by
  induction l <;> first | grind [allUpdatedLe] | grind (splits := 20) [allUpdatedLe, Option.isSome]
theorem allUpdatedLe_mono (k j : Nat) (l : List FdbEntry) (h : allUpdatedLe k l) (hj : k ≤ j) : allUpdatedLe j l := by
  induction l <;> first | grind [allUpdatedLe] | grind (splits := 20) [allUpdatedLe, Option.isSome]
theorem lookupMac_gs (m : Nat) (l : List FdbEntry) (x : FdbEntry) (h : lookupMac m l = some x) : x ∈ l ∧ (x.mac == m) := by
  induction l <;> first | grind [lookupMac] | grind (splits := 20) [lookupMac, Option.isSome]
theorem lookupMac_gn (m : Nat) (l : List FdbEntry) (h : lookupMac m l = none) : ∀ x ∈ l, ¬(x.mac == m) := by
  induction l <;> first | grind [lookupMac] | grind (splits := 20) [lookupMac, Option.isSome]
theorem allUpdatedLe_gp (t : Nat) (l : List FdbEntry) : allUpdatedLe t l ↔ ∀ x ∈ l, (x.updatedAt ≤ t) := by
  induction l <;> first | grind [allUpdatedLe] | grind (splits := 20) [allUpdatedLe, Option.isSome]
theorem lookupMac_m_hh (k : Nat) (l : List FdbEntry) : lookupMac k l = none ↔ ∀ e ∈ l, e.mac ≠ k := by
  induction l with
  | nil => simp [lookupMac]
  | cons a0 t ih => simp only [lookupMac]; first | grind | (split <;> grind)
theorem macsDistinct_n_hh (l : List FdbEntry) : (macsDistinct l) ↔ (l.map (·.mac)).Nodup := by
  induction l with
  | nil => simp [macsDistinct]
  | cons a0 t ih => simp only [macsDistinct, List.map_cons, List.nodup_cons, List.mem_map, ih, lookupMac_m_hh]; first | done | grind
theorem macsDistinct_ap_id (a : FdbEntry) (l : List FdbEntry) (h : macsDistinct l) (h2 : ∀ x ∈ l, x.mac ≠ a.mac) : macsDistinct (l ++ [a]) := by
  rw [macsDistinct_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem macsDistinct_FdbEntry_mac_uq_hh (l : List FdbEntry) (hn : macsDistinct l) (x y : FdbEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.mac = y.mac) : x = y := by
  rw [macsDistinct_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem replaceMac_yw (m0 : Nat) (upd0 : FdbEntry) (l : List FdbEntry) (x : FdbEntry) (h : x ∈ replaceMac m0 upd0 l) : x ∈ l ∨ ∃ y ∈ l, y.mac = m0 ∧ x = (fun w1 : FdbEntry => upd0) y := by
  induction l with
  | nil => simp [replaceMac] at h
  | cons a0 t ih => simp only [replaceMac] at h; grind
theorem replaceMac_yz_hh (m0 : Nat) (upd0 : FdbEntry) (l : List FdbEntry) (h : ∀ y ∈ l, y.mac ≠ m0) : replaceMac m0 upd0 l = l := by
  induction l with
  | nil => simp [replaceMac]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [replaceMac, *]
theorem replaceMac_mac_yk_hh (m0 : Nat) (upd0 : FdbEntry) (l : List FdbEntry) (hf : ∀ y, ((fun w1 : FdbEntry => upd0) y).mac = y.mac) (hn : (l.map (·.mac)).Nodup) (x : FdbEntry) (h : x ∈ replaceMac m0 upd0 l) : (x ∈ l ∧ x.mac ≠ m0) ∨ ∃ y ∈ l, y.mac = m0 ∧ x = (fun w1 : FdbEntry => upd0) y := by
  induction l with
  | nil => simp [replaceMac] at h
  | cons a0 t ih => have hz := replaceMac_yz_hh m0 upd0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [replaceMac] at h; grind
theorem replaceMac_lookupMac_fo (m0 : Nat) (upd0 : FdbEntry) (l : List FdbEntry) (j : Nat) (hf : ∀ y, ((fun w1 : FdbEntry => upd0) y).mac = y.mac) (hj : j ≠ m0) : lookupMac j (replaceMac m0 upd0 l) = lookupMac j l := by
  induction l with
  | nil => simp [replaceMac, lookupMac]
  | cons a0 t ih => by_cases c : a0.mac = m0 <;> by_cases c2 : a0.mac = j <;> first | (simp [replaceMac, lookupMac, c, c2, hf, ih]; done) | (simp [replaceMac, lookupMac, c, c2, hf, ih] <;> simp_all; done) | grind [replaceMac, lookupMac]
theorem replaceMac_macsDistinct_yi_hh (m0 : Nat) (upd0 : FdbEntry) (l : List FdbEntry) (y : FdbEntry) (hn : macsDistinct l) (h : y ∈ l) : (y ∈ replaceMac m0 upd0 l ∧ y.mac ≠ m0) ∨ ((fun w1 : FdbEntry => upd0) y ∈ replaceMac m0 upd0 l ∧ y.mac = m0) := by
  rw [macsDistinct_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := replaceMac_yz_hh m0 upd0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.mac = m0
      · exact Or.inr ⟨by simp [replaceMac, c], c⟩
      · exact Or.inl ⟨by simp [replaceMac, c], c⟩
    · by_cases c : a0.mac = m0
      · have e : y.mac ≠ m0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [replaceMac, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [replaceMac, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [replaceMac, c, q.1], q.2⟩
grind_pattern replaceMac_macsDistinct_yi_hh => replaceMac m0 upd0 l, y ∈ l
theorem replaceMac_macsDistinct_ye_hh (m0 : Nat) (upd0 : FdbEntry) (l : List FdbEntry) (e x : FdbEntry) (hf : ∀ y, ((fun w1 : FdbEntry => upd0) y).mac = y.mac) (hn : macsDistinct l) (hm : e ∈ l) (hk : e.mac = m0) (h : x ∈ replaceMac m0 upd0 l) : (x ∈ l ∧ x.mac ≠ m0) ∨ x = (fun w1 : FdbEntry => upd0) e := by
  have q := hn; rw [macsDistinct_n_hh] at q
  rcases replaceMac_mac_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, macsDistinct_FdbEntry_mac_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern replaceMac_macsDistinct_ye_hh => x ∈ replaceMac m0 upd0 l, e ∈ l
theorem replaceMac_macsDistinct_yk (m0 : Nat) (upd0 : FdbEntry) (l : List FdbEntry) (hf : ∀ y, ((fun w1 : FdbEntry => upd0) y).mac = y.mac) (hn : macsDistinct l) (x : FdbEntry) (h : x ∈ replaceMac m0 upd0 l) : (x ∈ l ∧ x.mac ≠ m0) ∨ ∃ y ∈ l, y.mac = m0 ∧ x = (fun w1 : FdbEntry => upd0) y := by
  rw [macsDistinct_n_hh] at hn; exact replaceMac_mac_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem lookupMac_pk_hh (m0 : Nat) (l : List FdbEntry) (e : FdbEntry) (h : lookupMac m0 l = some e) : e ∈ l ∧ (e.mac == m0) := by
  induction l generalizing e with
  | nil => simp [lookupMac] at h
  | cons a0 t ih => first | grind [lookupMac] | (simp only [lookupMac] at h; (repeat' split at h) <;> grind)
grind_pattern lookupMac_pk_hh => lookupMac m0 l, some e
theorem lookupMac_pk (m0 : Nat) (l : List FdbEntry) (e : FdbEntry) (h : lookupMac m0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [lookupMac] at h
  | cons a0 t ih => first | grind [lookupMac] | (simp only [lookupMac] at h; (repeat' split at h) <;> grind)
--auto
theorem ln (m : Nat) (l : List FdbEntry) : lookupMac m l = none ↔ m ∉ l.map (fun e => e.mac) := by
  induction l with
  | nil => simp [lookupMac]
  | cons a t ih => simp only [lookupMac, List.map_cons, List.mem_cons, not_or]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih]; exact ⟨fun h => ⟨fun e => c e.symm, h⟩, fun h => h.2⟩
theorem md (l : List FdbEntry) : macsDistinct l ↔ (l.map (fun e => e.mac)).Nodup := by
  induction l with
  | nil => simp [macsDistinct]
  | cons a t ih => simp only [macsDistinct, List.map_cons, List.nodup_cons, ih, ln]
theorem lk (m : Nat) (l : List FdbEntry) (e : FdbEntry) (h : lookupMac m l = some e) : e.mac = m := by
  induction l with
  | nil => simp [lookupMac] at h
  | cons a t ih => simp only [lookupMac] at h; split at h
                   · cases h; rename_i c; simpa using c
                   · exact ih h
theorem rp (m : Nat) (u : FdbEntry) (hu : u.mac = m) (l : List FdbEntry) : (replaceMac m u l).map (fun e => e.mac) = l.map (fun e => e.mac) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [replaceMac]; split
                   · rename_i c; simp at c; simp [hu, c]
                   · simp [ih]
theorem fs (p : FdbEntry → Bool) (l : List FdbEntry) (h : macsDistinct l) : macsDistinct (l.filter p) := by
  rw [md] at *; exact h.sublist (List.filter_sublist.map _)
theorem pf (p q : FdbEntry → Bool) (h : ∀ x, q x = !p x) (l : List FdbEntry) : (l.filter p).length + (l.filter q).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons, h]; cases p a <;> simp <;> omega
theorem lm (l : List FdbEntry) (e : FdbEntry) (hn : macsDistinct l) (h : e ∈ l) : lookupMac e.mac l = some e := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [macsDistinct, ln] at hn; simp only [lookupMac]; rcases List.mem_cons.1 h with g | g
    · subst g; simp
    · rw [if_neg]
      · exact ih hn.2 g
      · simp; intro c; exact hn.1 (by rw [c]; exact List.mem_map_of_mem (f := fun e => e.mac) g)
--nohint ln
--nohint md
--nohint lk
--nohint rp
--nohint fs
--nohint pf
--nohint lm

set_option maxHeartbeats 0 in
theorem step_ok (s : FdbState) (op : FdbOp) (h : ValidFdb s) : ValidFdb (stepFdb s op) := by
  simp only [ValidFdb] at h
  cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFdb]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · grind [lookupMac, replaceMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, lookupMac_gs, lookupMac_gn, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · rw [md, rp _ _ ?_]
    · exact (md _).1 h.2.2.2.2.1
    · have q := lk _ _ _ ‹lookupMac _ s.entries = some _›; exact q
  · grind [lookupMac, replaceMac, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · grind [lookupMac, replaceMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, lookupMac_gs, lookupMac_gn, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · omega
  · omega
  · omega
  · grind [lookupMac, replaceMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, lookupMac_gs, lookupMac_gn, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · rw [md, rp _ _ ?_]
    · exact (md _).1 h.2.2.2.2.1
    · have q := lk _ _ _ ‹lookupMac _ s.entries = some _›; exact q
  · grind [lookupMac, replaceMac, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · grind [lookupMac, replaceMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, lookupMac_gs, lookupMac_gn, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · omega
  · omega
  · omega
  · grind [lookupMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, lookupMac_gs, lookupMac_gn, lookupMac_pk]
  · grind [lookupMac, macsDistinct, lookupMac_mem, lookupMac_none, lookupMac_isNone, lookupMac_gs, lookupMac_gn, macsDistinct_ap_id, lookupMac_pk]
  · grind [lookupMac, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, lookupMac_pk]
  · grind [lookupMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, lookupMac_gs, lookupMac_gn, lookupMac_pk]
  · omega
  · omega
  · omega
  · grind [lookupMac, replaceMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, lookupMac_gs, lookupMac_gn, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · rw [md, rp _ _ ?_]
    · exact (md _).1 h.2.2.2.2.1
    · rfl
  · grind [lookupMac, replaceMac, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · grind [lookupMac, replaceMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, lookupMac_gs, lookupMac_gn, replaceMac_yw, replaceMac_lookupMac_fo, lookupMac_pk]
  · omega
  · omega
  · omega
  · grind [lookupMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, lookupMac_gs, lookupMac_gn, lookupMac_pk]
  · grind [lookupMac, macsDistinct, lookupMac_mem, lookupMac_none, lookupMac_isNone, lookupMac_gs, lookupMac_gn, macsDistinct_ap_id, lookupMac_pk]
  · grind [lookupMac, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, lookupMac_pk]
  · grind [lookupMac, lookupMac_mem, lookupMac_none, lookupMac_isNone, lookupMac_gs, lookupMac_gn, lookupMac_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [macsDistinct, macsDistinct_ap_id]
  · grind [allUpdatedLe, allUpdatedLe_cat, allUpdatedLe_mono, allUpdatedLe_gp]
  · omega
  · omega
  · omega
  · omega
  · grind []
  · exact fs _ _ h.2.2.2.2.1
  · grind [allUpdatedLe, allUpdatedLe_cat, allUpdatedLe_mono, allUpdatedLe_gp]
  · have q := pf (fun e : FdbEntry => e.isStatic || decide (s.now < e.updatedAt + s.ageingTime)) (fun e => !e.isStatic && decide (e.updatedAt + s.ageingTime ≤ s.now)) (by intro x; cases x.isStatic <;> simp [← Nat.not_lt]) s.entries
    have := h.2.2.2.2.2.2; omega
  · omega
  · omega
  · omega
  · grind []
  · exact fs _ _ h.2.2.2.2.1
  · grind [allUpdatedLe, allUpdatedLe_cat, allUpdatedLe_mono, allUpdatedLe_gp]
  · rename_i p i; have q := pf (fun e : FdbEntry => e.port != p || !i && e.isStatic) (fun e => e.port == p && (i || !e.isStatic)) (by intro x; cases x.isStatic <;> cases i <;> simp [bne]) s.entries
    have := h.2.2.2.2.2.2; omega
theorem run_ok (ops : List FdbOp) : ∀ s, ValidFdb s → ValidFdb (runFdb s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap age : Nat) : ValidFdb (initFdb cap age) := by
  first | (simp [ValidFdb, initFdb, fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done) | grind [ValidFdb, initFdb, fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk] | (simp [ValidFdb, initFdb, fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; omega)
theorem reach_ok (cap age : Nat) (ops : List FdbOp) : ValidFdb (runFdb (initFdb cap age) ops) := run_ok ops _ (init_ok cap age)
grind_pattern reach_ok => runFdb (initFdb cap age) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFdb, initFdb, fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done) | grind [ValidFdb, initFdb, fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk] | (simp [ValidFdb, initFdb, fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; omega))
  · simp only [stepFdb, lm _ _ (‹ValidFdb _›).2.2.2.2.1 (by assumption)]; rw [if_pos (by assumption)]
  · simp only [stepFdb, lm _ _ (‹ValidFdb _›).2.2.2.2.1 (by assumption)]; rw [if_pos (by assumption)]
  · (simp_all [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, initFdb, stepFdb, runFdb, ValidFdb, fdbWitnessOps, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done)
  · (simp_all [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, initFdb, stepFdb, runFdb, ValidFdb, fdbWitnessOps, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done)
  · (simp_all [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, initFdb, stepFdb, runFdb, ValidFdb, fdbWitnessOps, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done)
  · (simp_all [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, initFdb, stepFdb, runFdb, ValidFdb, fdbWitnessOps, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done)
  · (simp_all [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, initFdb, stepFdb, runFdb, ValidFdb, fdbWitnessOps, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done)
  · (simp_all [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, initFdb, stepFdb, runFdb, ValidFdb, fdbWitnessOps, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdb]) <;> (repeat' split) <;> first | rfl | grind [fdbMaxCap, lookupMac, replaceMac, macsDistinct, allUpdatedLe, lookupMac_mem, lookupMac_none, lookupMac_isNone, replaceMac_len_le, replaceMac_len_eq, allUpdatedLe_cat, allUpdatedLe_mono, lookupMac_gs, lookupMac_gn, allUpdatedLe_gp, macsDistinct_ap_id, replaceMac_yw, replaceMac_lookupMac_fo, replaceMac_macsDistinct_yk, lookupMac_pk]))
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
