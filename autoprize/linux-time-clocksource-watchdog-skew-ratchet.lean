/-
  AutoPrize (autoprize.org), problem linux-time-clocksource-watchdog-skew-ratchet
  Accepted 2026-12-31, proof id 60253, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getCs_mem (k : Nat) (l : List Clocksource) (e : Clocksource) (h : getCs k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [getCs] | grind (splits := 20) [getCs, Option.isSome]
theorem getCs_none (k : Nat) (l : List Clocksource) (h : getCs k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [getCs] | grind (splits := 20) [getCs, Option.isSome]
theorem getCs_isNone (k : Nat) (l : List Clocksource) (h : (getCs k l).isSome = false) : getCs k l = none := by
  induction l <;> first | grind [getCs, Option.isSome] | grind (splits := 20) [getCs, Option.isSome, Option.isSome]
theorem mapCs_mem (k : Nat) (fn : Clocksource → Clocksource) (l : List Clocksource) (x : Clocksource) (h : x ∈ mapCs k fn l) : x ∈ l ∨ ∃ e, getCs k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getCs, mapCs] | grind (splits := 20) [getCs, mapCs, Option.isSome]
theorem mapCs_same (k : Nat) (fn : Clocksource → Clocksource) (l : List Clocksource) (hf : ∀ e, (fn e).id = e.id) : getCs k (mapCs k fn l) = (getCs k l).map fn := by
  induction l <;> first | grind [getCs, mapCs] | grind (splits := 20) [getCs, mapCs, Option.isSome]
theorem mapCs_other (k j : Nat) (fn : Clocksource → Clocksource) (l : List Clocksource) (hf : ∀ e, (fn e).id = e.id) (h : j ≠ k) : getCs j (mapCs k fn l) = getCs j l := by
  induction l <;> first | grind [getCs, mapCs] | grind (splits := 20) [getCs, mapCs, Option.isSome]
theorem mapCs_length (k : Nat) (fn : Clocksource → Clocksource) (l : List Clocksource) : (mapCs k fn l).length = l.length := by
  induction l <;> first | grind [mapCs] | grind (splits := 20) [mapCs, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getCs_gs (cid : Nat) (l : List Clocksource) (x : Clocksource) (h : getCs cid l = some x) : x ∈ l ∧ (x.id == cid) := by
  induction l <;> first | grind [getCs] | grind (splits := 20) [getCs, Option.isSome]
theorem getCs_gn (cid : Nat) (l : List Clocksource) (h : getCs cid l = none) : ∀ x ∈ l, ¬(x.id == cid) := by
  induction l <;> first | grind [getCs] | grind (splits := 20) [getCs, Option.isSome]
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
theorem NoDupNat_id_ap_id (a : Clocksource) (l : List Clocksource) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapCs_id_s_hh (cid : Nat) (f : Clocksource → Clocksource) (l : List Clocksource) (hf_f : ∀ x, (f x).id = x.id) : ((mapCs cid f l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [mapCs]
  | cons a0 t ih =>
    simp only [mapCs, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_id_mapCs_id (cid : Nat) (f : Clocksource → Clocksource) (l : List Clocksource) (hf_f : ∀ x, (f x).id = x.id) (h : NoDupNat (l.map (·.id))) : NoDupNat ((mapCs cid f l).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapCs_id_s_hh cid f l hf_f)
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
theorem NoDupNat_Clocksource_id_uq_hh (l : List Clocksource) (hn : NoDupNat (l.map (·.id))) (x y : Clocksource) (hx : x ∈ l) (hy : y ∈ l) (e : x.id = y.id) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Clocksource_id_ax_hh (l : List Clocksource) (a : Clocksource) (hn : NoDupNat (l.map (·.id))) (h : ∀ y ∈ l, y.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapCs_yw (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (x : Clocksource) (h : x ∈ mapCs cid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.id = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCs] at h
  | cons a0 t ih => simp only [mapCs] at h; grind
theorem mapCs_yz_hh (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (h : ∀ y ∈ l, y.id ≠ cid0) : mapCs cid0 f0 l = l := by
  induction l with
  | nil => simp [mapCs]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapCs, *]
theorem mapCs_id_yk_hh (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (hf : ∀ y, (f0 y).id = y.id) (hn : (l.map (·.id)).Nodup) (x : Clocksource) (h : x ∈ mapCs cid0 f0 l) : (x ∈ l ∧ x.id ≠ cid0) ∨ ∃ y ∈ l, y.id = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapCs] at h
  | cons a0 t ih => have hz := mapCs_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapCs] at h; grind
theorem mapCs_getCs_fs (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (hf : ∀ y, (f0 y).id = y.id) : getCs cid0 (mapCs cid0 f0 l) = (getCs cid0 l).map f0 := by
  induction l with
  | nil => simp [mapCs, getCs]
  | cons a0 t ih => by_cases c : a0.id = cid0 <;> simp [mapCs, getCs, c, hf, ih]
theorem mapCs_getCs_fo (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (j : Nat) (hf : ∀ y, (f0 y).id = y.id) (hj : j ≠ cid0) : getCs j (mapCs cid0 f0 l) = getCs j l := by
  induction l with
  | nil => simp [mapCs, getCs]
  | cons a0 t ih => by_cases c : a0.id = cid0 <;> by_cases c2 : a0.id = j <;> first | (simp [mapCs, getCs, c, c2, hf, ih]; done) | (simp [mapCs, getCs, c, c2, hf, ih] <;> simp_all; done) | grind [mapCs, getCs]
theorem mapCs_NoDupNat_yi_hh (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (y : Clocksource) (hn : NoDupNat (l.map (·.id))) (h : y ∈ l) : (y ∈ mapCs cid0 f0 l ∧ y.id ≠ cid0) ∨ (f0 y ∈ mapCs cid0 f0 l ∧ y.id = cid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapCs_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.id = cid0
      · exact Or.inr ⟨by simp [mapCs, c], c⟩
      · exact Or.inl ⟨by simp [mapCs, c], c⟩
    · by_cases c : a0.id = cid0
      · have e : y.id ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapCs, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapCs, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapCs, c, q.1], q.2⟩
grind_pattern mapCs_NoDupNat_yi_hh => mapCs cid0 f0 l, y ∈ l
theorem mapCs_NoDupNat_ye_hh (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (e x : Clocksource) (hf : ∀ y, (f0 y).id = y.id) (hn : NoDupNat (l.map (·.id))) (hm : e ∈ l) (hk : e.id = cid0) (h : x ∈ mapCs cid0 f0 l) : (x ∈ l ∧ x.id ≠ cid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapCs_id_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_Clocksource_id_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapCs_NoDupNat_ye_hh => x ∈ mapCs cid0 f0 l, e ∈ l
theorem mapCs_NoDupNat_yk (cid0 : Nat) (f0 : Clocksource → Clocksource) (l : List Clocksource) (hf : ∀ y, (f0 y).id = y.id) (hn : NoDupNat (l.map (·.id))) (x : Clocksource) (h : x ∈ mapCs cid0 f0 l) : (x ∈ l ∧ x.id ≠ cid0) ∨ ∃ y ∈ l, y.id = cid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapCs_id_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getCs_pk_hh (cid0 : Nat) (l : List Clocksource) (e : Clocksource) (h : getCs cid0 l = some e) : e ∈ l ∧ (e.id == cid0) := by
  induction l generalizing e with
  | nil => simp [getCs] at h
  | cons a0 t ih => first | grind [getCs] | (simp only [getCs] at h; (repeat' split at h) <;> grind)
grind_pattern getCs_pk_hh => getCs cid0 l, some e
theorem getCs_pk (cid0 : Nat) (l : List Clocksource) (e : Clocksource) (h : getCs cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getCs] at h
  | cons a0 t ih => first | grind [getCs] | (simp only [getCs] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem gm (k : Nat) (l : List Clocksource) (p : Clocksource) (h : getCs k l = some p) : p ∈ l ∧ p.id = k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getCs] at h; split at h
    · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem gn (k : Nat) (l : List Clocksource) (h : getCs k l = none) : k ∉ l.map (·.id) := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [getCs] at h; split at h
                   · cases h
                   · rename_i c; rw [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => c (by simp [e]), ih h⟩
theorem gu (l : List Clocksource) (h : (l.map (·.id)).Nodup) (x : Clocksource) (hx : x ∈ l) : getCs x.id l = some x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h; simp only [getCs]; rcases List.mem_cons.1 hx with g | g
    · rw [g, if_pos (by simp)]
    · rw [if_neg (by simp only [beq_iff_eq]; exact fun e => h.1 (List.mem_map.2 ⟨x, g, e.symm⟩))]; exact ih h.2 g
theorem ga (k : Nat) (l : List Clocksource) (n p : Clocksource) (h : getCs k l = some p) : getCs k (l ++ [n]) = some p := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [List.cons_append, getCs] at h ⊢; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
def ug (k : Nat) (f : Clocksource → Clocksource) (g : Clocksource) : Clocksource := if g.id = k then f g else g
theorem um (k : Nat) (f : Clocksource → Clocksource) (l : List Clocksource) (h : (l.map (·.id)).Nodup) : mapCs k f l = l.map (ug k f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h; simp only [mapCs, List.map_cons]; by_cases c : a.id = k
    · rw [if_pos (by simpa using c), show ug k f a = f a from if_pos c]; congr 1
      have : t.map (ug k f) = t.map id := List.map_congr_left (fun x hx => if_neg (fun e => h.1 (List.mem_map.2 ⟨x, hx, e.trans c.symm⟩)))
      rw [this, List.map_id]
    · rw [if_neg (by simpa using c), show ug k f a = a from if_neg c, ih h.2]
theorem fg (G : Clocksource → Clocksource) (hG : ∀ g, (G g).id = g.id) (k : Nat) (l : List Clocksource) : getCs k (l.map G) = (getCs k l).map G := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, getCs, hG, ih]; split <;> rfl
theorem bs (l : List Clocksource) : ∀ b r, (bestStableAux l b r = b ∧ ∀ c ∈ l, c.registered = true → c.unstable = false → c.rating ≤ r) ∨ ∃ c ∈ l, c.registered = true ∧ c.unstable = false ∧ bestStableAux l b r = c.id ∧ r < c.rating ∧ ∀ x ∈ l, x.registered = true → x.unstable = false → x.rating ≤ c.rating := by
  induction l with
  | nil => intro b r; exact Or.inl ⟨rfl, fun c h => (by cases h)⟩
  | cons a t ih =>
    intro b r; simp only [bestStableAux]; split
    · rename_i q; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at q; rcases ih a.id a.rating with ⟨g1, g2⟩ | ⟨c, c1, c2, c3, c4, c5, c6⟩
      · exact Or.inr ⟨a, by simp, q.1.1, q.1.2, g1, q.2, List.forall_mem_cons.2 ⟨fun _ _ => Nat.le_refl _, g2⟩⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ c1, c2, c3, c4, by omega, List.forall_mem_cons.2 ⟨fun _ _ => by omega, c6⟩⟩
    · rename_i q; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at q; have q' : a.registered = true → a.unstable = false → a.rating ≤ r := fun x y => by have : ¬ r < a.rating := fun z => q ⟨⟨x, y⟩, z⟩; omega
      rcases ih b r with ⟨g1, g2⟩ | ⟨c, c1, c2, c3, c4, c5, c6⟩
      · exact Or.inl ⟨g1, List.forall_mem_cons.2 ⟨q', g2⟩⟩
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ c1, c2, c3, c4, c5, List.forall_mem_cons.2 ⟨fun x y => by have := q' x y; omega, c6⟩⟩
def JJ (l : List Clocksource) : Prop := ∃ j, getCs 0 l = some j ∧ j.rating = 1 ∧ j.registered = true ∧ j.unstable = false ∧ j.isWatchdog = true
def AA (i : Nat) (l : List Clocksource) : Prop := ∃ a, getCs i l = some a ∧ a.registered = true ∧ a.unstable = false ∧ (∀ c ∈ l, c.registered = true → c.unstable = false → c.rating ≤ a.rating)
def CC (t : Nat) (c : Clocksource) : Prop := 0 < c.rating ∧ (c.unstable = false → c.lastSkewNs ≤ t)
theorem sel (l : List Clocksource) (n : (l.map (·.id)).Nodup) (j : JJ l) : AA (selectBestCs l) l := by
  unfold selectBestCs; rcases bs l 0 0 with ⟨_, g⟩ | ⟨c, c1, c2, c3, c4, _, c6⟩
  · obtain ⟨j, j1, j2, j3, j4, _⟩ := j; have := g j (gm _ _ _ j1).1 j3 j4; omega
  · rw [c4]; exact ⟨c, gu l n c c1, c2, c3, c6⟩
theorem mp (G : Clocksource → Clocksource) (hG : ∀ g, (G g).id = g.id) (l : List Clocksource) (n : (l.map (·.id)).Nodup) : ((l.map G).map (·.id)).Nodup := by
  have e : (l.map G).map (·.id) = l.map (·.id) := by rw [List.map_map]; exact List.map_congr_left (fun x _ => hG x)
  rw [e]; exact n
theorem jm (k : Nat) (f : Clocksource → Clocksource) (hf : ∀ g, (f g).id = g.id) (l : List Clocksource) (n : k ≠ 0) (j : JJ l) : JJ (l.map (ug k f)) := by
  obtain ⟨j, j1, j2⟩ := j; refine ⟨j, ?_, j2⟩; rw [fg _ (fun g => by unfold ug; split; exact hf g; rfl), j1]; have := (gm _ _ _ j1).2; show some (ug k f j) = _; rw [show ug k f j = j from if_neg (by omega)]
theorem ui (k : Nat) (f : Clocksource → Clocksource) (hf : ∀ g, (f g).id = g.id) (g : Clocksource) : (ug k f g).id = g.id := by unfold ug; split; exact hf g; rfl
theorem cm (t k : Nat) (f : Clocksource → Clocksource) (l : List Clocksource) (h : ∀ c ∈ l, CC t c) (hf : ∀ c, CC t c → CC t (f c)) : ∀ c ∈ l.map (ug k f), CC t c := by
  intro c m; obtain ⟨x, x1, x2⟩ := List.mem_map.1 m; rw [← x2]; unfold ug; split
  · exact hf x (h x x1)
  · exact h x x1
theorem k0 (s : CsState) (h : ValidCs s) (k : Nat) (c : Clocksource) (e : getCs k s.sources = some c) (w : c.isWatchdog = false) : k ≠ 0 := by
  intro z; obtain ⟨j, j1, _, _, _, j5⟩ := h.2.1; rw [z, j1] at e; cases e; rw [j5] at w; cases w
theorem step_ok (s : CsState) (op : CsOp) (h : ValidCs s) : ValidCs (stepCs s op) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4⟩ := h; have n := (nn _).1 h1
  cases op with
  | registerCs k r w =>
    simp only [stepCs]; split
    · exact h0
    · rename_i c; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at c; obtain ⟨⟨c1, c2⟩, c3⟩ := c; have c3 : getCs k s.sources = none := by cases q : getCs k s.sources with
        | none => rfl
        | some _ => rw [q] at c3; exact absurd rfl c3
      have n' : ((s.sources ++ [(⟨k, r, w, false, true, 0⟩ : Clocksource)]).map (·.id)).Nodup := by
        rw [List.map_append]; exact List.nodup_append.2 ⟨n, by simp, fun a ha b hb e => by rw [List.map_singleton, List.mem_singleton] at hb; have z : a = k := e.trans hb; exact gn _ _ c3 (by rw [← z]; exact ha)⟩
      have j' : JJ (s.sources ++ [(⟨k, r, w, false, true, 0⟩ : Clocksource)]) := by obtain ⟨j, j1, j2⟩ := h2; exact ⟨j, ga _ _ _ _ j1, j2⟩
      refine ⟨(nn _).2 n', j', sel _ n' j', fun c m => ?_⟩; rcases List.mem_append.1 m with g | g
      · exact h4 c g
      · rw [List.mem_singleton.1 g]; exact ⟨by dsimp only; omega, fun _ => Nat.zero_le _⟩
  | watchdogCheck k a b =>
    simp only [stepCs]; split
    · exact h0
    · rename_i c e; split
      · exact h0
      · rename_i q; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at q; have nz := k0 s h0 k c e q.1.2; split
        · rw [um _ _ _ n]; have n' := mp _ (ui k (fun x => { x with unstable := true, lastSkewNs := absDiff a b }) (by intro x; rfl)) _ n; have j' := jm k (fun x => { x with unstable := true, lastSkewNs := absDiff a b }) (by intro x; rfl) _ nz h2
          exact ⟨(nn _).2 n', j', sel _ n' j', cm _ _ _ _ h4 (fun c hc => ⟨hc.1, fun z => (by cases z)⟩)⟩
        · rename_i d; rw [um _ _ _ n]; have n' := mp _ (ui k (fun x => { x with lastSkewNs := absDiff a b }) (by intro x; rfl)) _ n; have j' := jm k (fun x => { x with lastSkewNs := absDiff a b }) (by intro x; rfl) _ nz h2
          refine ⟨(nn _).2 n', j', ?_, cm _ _ _ _ h4 (fun c hc => ⟨hc.1, fun _ => (by dsimp only; omega)⟩)⟩
          have p : ∀ x, (ug k (fun x => { x with lastSkewNs := absDiff a b }) x).registered = x.registered ∧ (ug k (fun x => { x with lastSkewNs := absDiff a b }) x).unstable = x.unstable ∧ (ug k (fun x => { x with lastSkewNs := absDiff a b }) x).rating = x.rating := fun x => by unfold ug; split <;> exact ⟨rfl, rfl, rfl⟩
          obtain ⟨y, y1, y2, y3, y4⟩ := h3; refine ⟨_, by rw [fg _ (ui k _ (by intro x; rfl)), y1]; rfl, (p y).1.trans y2, (p y).2.1.trans y3, fun c m => ?_⟩
          obtain ⟨x, x1, x2⟩ := List.mem_map.1 m; rw [← x2, (p x).1, (p x).2.1, (p x).2.2, (p y).2.2]; exact y4 x x1
  | tryReenable k => simp only [stepCs]; (repeat' split) <;> exact h0
  | unregisterCs k =>
    simp only [stepCs]; split
    · exact h0
    · split
      · exact h0
      · rename_i q; simp only [Bool.or_eq_true, not_or, beq_iff_eq] at q
        rw [um _ _ _ n]; have n' := mp _ (ui k (fun x => { x with registered := false }) (by intro x; rfl)) _ n; have j' := jm k (fun x => { x with registered := false }) (by intro x; rfl) _ q.1 h2
        exact ⟨(nn _).2 n', j', sel _ n' j', cm _ _ _ _ h4 (fun c hc => hc)⟩
theorem na (s : CsState) (h : ValidCs s) (k : Nat) (c : Clocksource) (e : getCs k s.sources = some c) (u : c.unstable = true) : s.activeId ≠ k := by
  intro z; obtain ⟨a, a1, _, a3, _⟩ := h.2.2.1; rw [z, e] at a1; cases a1; rw [u] at a3; cases a3
theorem us (s : CsState) (h : ValidCs s) (op : CsOp) (k : Nat) (c : Clocksource) (e : getCs k s.sources = some c) (u : c.unstable = true) : ∃ c', getCs k (stepCs s op).sources = some c' ∧ c'.unstable = true := by
  have n := (nn _).1 h.1
  have g : ∀ i f, (∀ x : Clocksource, (f x).id = x.id) → (∀ x : Clocksource, x.unstable = true → (f x).unstable = true) → ∃ c', getCs k (mapCs i f s.sources) = some c' ∧ c'.unstable = true := fun i f f1 f2 => by
    rw [um _ _ _ n, fg _ (ui i f f1), e]; refine ⟨_, rfl, ?_⟩; unfold ug; split
    · exact f2 c u
    · exact u
  cases op with
  | registerCs i r w => simp only [stepCs]; split
                        · exact ⟨c, e, u⟩
                        · exact ⟨c, ga _ _ _ _ e, u⟩
  | watchdogCheck i a b =>
    simp only [stepCs]; (repeat' split) <;> first | exact ⟨c, e, u⟩ | exact g i _ (by intro x; rfl) (by intro x z; first | rfl | exact z)
  | tryReenable i => simp only [stepCs]; (repeat' split) <;> exact ⟨c, e, u⟩
  | unregisterCs i => simp only [stepCs]; (repeat' split) <;> first | exact ⟨c, e, u⟩ | exact g i _ (by intro x; rfl) (by intro x z; exact z)
theorem ur (k : Nat) (ops : List CsOp) : ∀ (s : CsState) (c : Clocksource), ValidCs s → getCs k s.sources = some c → c.unstable = true → (runCs s ops).activeId ≠ k ∧ ∃ c', getCs k (runCs s ops).sources = some c' ∧ c'.unstable = true := by
  induction ops with
  | nil => intro s c h e u; exact ⟨na s h k c e u, c, e, u⟩
  | cons a t ih => intro s c h e u; obtain ⟨c', e', u'⟩ := us s h a k c e u; exact ih _ c' (step_ok s a h) e' u'
theorem wd (s : CsState) (k : Nat) (c : Clocksource) (a b : Nat) (h : ValidCs s) (e : getCs k s.sources = some c) (r : c.registered = true) (w : c.isWatchdog = false) (u : c.unstable = false) (t : s.thresholdNs < absDiff a b) : ∃ c', getCs k (stepCs s (.watchdogCheck k a b)).sources = some c' ∧ c'.unstable = true := by
  have q : (stepCs s (.watchdogCheck k a b)).sources = mapCs k (fun x => { x with unstable := true, lastSkewNs := absDiff a b }) s.sources := by simp [stepCs, e, r, w, u, t]
  rw [q, um _ _ _ ((nn _).1 h.1), fg _ (ui k _ (by intro x; rfl)), e]; exact ⟨_, rfl, by rw [show ug k _ c = _ from if_pos (gm _ _ _ e).2]⟩
theorem rg (s : CsState) (k r : Nat) (a : Clocksource) (h : ValidCs s) (e : getCs s.activeId s.sources = some a) (p : 0 < k) (g : getCs k s.sources = none) (l : a.rating < r) : (stepCs s (.registerCs k r false)).activeId = k ∧ (stepCs s (.registerCs k r false)).switchCount = s.switchCount + 1 := by
  have c : ¬ (k == 0 || r == 0 || (getCs k s.sources).isSome) = true := by rw [g]; simp; omega
  have v := (step_ok s (.registerCs k r false) h).2.2.1; simp only [stepCs] at v ⊢; rw [if_neg c] at v ⊢; dsimp only at v ⊢
  have x : selectBestCs (s.sources ++ [⟨k, r, false, false, true, 0⟩]) = k := by
    obtain ⟨y, y1, y2, y3, y4⟩ := v; have m := gm _ _ _ y1; have z := y4 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) rfl rfl; dsimp only at z
    rcases List.mem_append.1 m.1 with i | i
    · obtain ⟨b, b1, _, _, b4⟩ := h.2.2.1; rw [e] at b1; cases b1; have := b4 y i y2 y3; omega
    · rw [← m.2, List.mem_singleton.1 i]
  rw [x]; refine ⟨rfl, ?_⟩; rw [if_neg]; simp only [beq_iff_eq]; intro z; rw [z, e] at g; cases g
--nohint nn
--nohint gm
--nohint gn
--nohint gu
--nohint ga
--nohint ug
--nohint um
--nohint fg
--nohint bs
--nohint JJ
--nohint AA
--nohint CC
--nohint sel
--nohint mp
--nohint jm
--nohint ui
--nohint cm
--nohint k0
--nohint na
--nohint us
--nohint ur
--nohint wd
--nohint rg



theorem run_ok (ops : List CsOp) : ∀ s, ValidCs s → ValidCs (runCs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (threshNs : Nat) : ValidCs (initCs threshNs) := by
  first | (simp [ValidCs, initCs, NoDupNat, absDiff, getCs, mapCs, bestStableAux, selectBestCs, getCs_mem, getCs_none, getCs_isNone, mapCs_mem, mapCs_same, mapCs_other, mapCs_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCs_gs, getCs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCs_id, mapCs_yw, mapCs_getCs_fs, mapCs_getCs_fo, mapCs_NoDupNat_yk, getCs_pk]; done) | grind [ValidCs, initCs, NoDupNat, absDiff, getCs, mapCs, bestStableAux, selectBestCs, getCs_mem, getCs_none, getCs_isNone, mapCs_mem, mapCs_same, mapCs_other, mapCs_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCs_gs, getCs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCs_id, mapCs_yw, mapCs_getCs_fs, mapCs_getCs_fo, mapCs_NoDupNat_yk, getCs_pk] | (simp [ValidCs, initCs, NoDupNat, absDiff, getCs, mapCs, bestStableAux, selectBestCs, getCs_mem, getCs_none, getCs_isNone, mapCs_mem, mapCs_same, mapCs_other, mapCs_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCs_gs, getCs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCs_id, mapCs_yw, mapCs_getCs_fs, mapCs_getCs_fo, mapCs_NoDupNat_yk, getCs_pk]; omega)
theorem reach_ok (threshNs : Nat) (ops : List CsOp) : ValidCs (runCs (initCs threshNs) ops) := run_ok ops _ (init_ok threshNs)
grind_pattern reach_ok => runCs (initCs threshNs) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCs, initCs, NoDupNat, absDiff, getCs, mapCs, bestStableAux, selectBestCs, getCs_mem, getCs_none, getCs_isNone, mapCs_mem, mapCs_same, mapCs_other, mapCs_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCs_gs, getCs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCs_id, mapCs_yw, mapCs_getCs_fs, mapCs_getCs_fo, mapCs_NoDupNat_yk, getCs_pk]; done) | grind [ValidCs, initCs, NoDupNat, absDiff, getCs, mapCs, bestStableAux, selectBestCs, getCs_mem, getCs_none, getCs_isNone, mapCs_mem, mapCs_same, mapCs_other, mapCs_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCs_gs, getCs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCs_id, mapCs_yw, mapCs_getCs_fs, mapCs_getCs_fo, mapCs_NoDupNat_yk, getCs_pk] | (simp [ValidCs, initCs, NoDupNat, absDiff, getCs, mapCs, bestStableAux, selectBestCs, getCs_mem, getCs_none, getCs_isNone, mapCs_mem, mapCs_same, mapCs_other, mapCs_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCs_gs, getCs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCs_id, mapCs_yw, mapCs_getCs_fs, mapCs_getCs_fo, mapCs_NoDupNat_yk, getCs_pk]; omega))
  · (simp_all [NoDupNat, absDiff, getCs, mapCs, bestStableAux, selectBestCs, initCs, stepCs, runCs, ValidCs, csWitnessTrace, getCs_mem, getCs_none, getCs_isNone, mapCs_mem, mapCs_same, mapCs_other, mapCs_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getCs_gs, getCs_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapCs_id, mapCs_yw, mapCs_getCs_fs, mapCs_getCs_fo, mapCs_NoDupNat_yk, getCs_pk]; done)
  · rename_i s k c a b h e r w u t q; obtain ⟨c', e', u'⟩ := wd s k c a b h e r w u t; exact na _ (step_ok s _ h) k c' e' u' q
  · rename_i s k c a b h e r w u t; exact wd s k c a b h e r w u t
  · exact (ur _ _ _ _ (by assumption) (by assumption) (by assumption)).1 (by assumption)
  · exact (ur _ _ _ _ (by assumption) (by assumption) (by assumption)).2
  · rename_i s k r a h e p g l; exact (rg s k r a h e p g l).1
  · rename_i s k r a h e p g l; exact (rg s k r a h e p g l).2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
