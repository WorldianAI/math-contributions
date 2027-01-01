/-
  AutoPrize (autoprize.org), problem linux-irq-manage-oneshot-nest-balance
  Accepted 2026-12-31, proof id 61254, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getAction_mem (k : Nat) (l : List IrqAction) (e : IrqAction) (h : getAction k l = some e) : e ∈ l ∧ e.aid = k := by
  induction l <;> first | grind [getAction] | grind (splits := 20) [getAction, Option.isSome]
theorem getAction_none (k : Nat) (l : List IrqAction) (h : getAction k l = none) : ∀ e ∈ l, e.aid ≠ k := by
  induction l <;> first | grind [getAction] | grind (splits := 20) [getAction, Option.isSome]
theorem getAction_isNone (k : Nat) (l : List IrqAction) (h : (getAction k l).isSome = false) : getAction k l = none := by
  induction l <;> first | grind [getAction, Option.isSome] | grind (splits := 20) [getAction, Option.isSome, Option.isSome]
theorem removeAction_len (k : Nat) (l : List IrqAction) (e : IrqAction) (h : getAction k l = some e) : (removeAction k l).length + 1 = l.length := by
  induction l <;> first | grind [getAction, removeAction] | grind (splits := 20) [getAction, removeAction, Option.isSome]
theorem removeAction_mem (k : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ removeAction k l) : x ∈ l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem setAction_len_le (aid : Nat) (f : IrqAction → IrqAction) (l : List IrqAction) : (setAction aid f l).length ≤ l.length := by
  induction l <;> first | grind [setAction] | grind (splits := 20) [setAction, Option.isSome]
theorem setAction_len_eq (aid : Nat) (f : IrqAction → IrqAction) (l : List IrqAction) : (setAction aid f l).length = l.length := by
  induction l <;> first | grind [setAction] | grind (splits := 20) [setAction, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getAction_gs (aid : Nat) (l : List IrqAction) (x : IrqAction) (h : getAction aid l = some x) : x ∈ l ∧ (x.aid == aid) := by
  induction l <;> first | grind [getAction] | grind (splits := 20) [getAction, Option.isSome]
theorem getAction_gn (aid : Nat) (l : List IrqAction) (h : getAction aid l = none) : ∀ x ∈ l, ¬(x.aid == aid) := by
  induction l <;> first | grind [getAction] | grind (splits := 20) [getAction, Option.isSome]
theorem removeAction_gm (aid : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ removeAction aid l) : x ∈ l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem removeAction_gk (aid : Nat) (l : List IrqAction) (x : IrqAction) (h : x ∈ l) (hc : ¬(x.aid == aid)) : x ∈ removeAction aid l := by
  induction l <;> first | grind [removeAction] | grind (splits := 20) [removeAction, Option.isSome]
theorem removeAction_getAction_gl (aid : Nat) (l : List IrqAction) (h : (getAction aid l).isSome = true) : (removeAction aid l).length + 1 = l.length := by
  induction l <;> first | grind [removeAction, getAction, Option.isSome] | grind (splits := 20) [removeAction, getAction, Option.isSome, Option.isSome]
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
theorem NoDupNat_aid_ap_id (a : IrqAction) (l : List IrqAction) (h : NoDupNat (l.map (·.aid))) (h2 : ∀ x ∈ l, x.aid ≠ a.aid) : NoDupNat ((l ++ [a]).map (·.aid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setAction_aid_s_hh (aid : Nat) (f : IrqAction → IrqAction) (l : List IrqAction) (hf_f : ∀ x, (f x).aid = x.aid) : ((setAction aid f l).map (·.aid)).Sublist (l.map (·.aid)) := by
  induction l with
  | nil => simp [setAction]
  | cons a0 t ih =>
    simp only [setAction, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_aid_setAction_id (aid : Nat) (f : IrqAction → IrqAction) (l : List IrqAction) (hf_f : ∀ x, (f x).aid = x.aid) (h : NoDupNat (l.map (·.aid))) : NoDupNat ((setAction aid f l).map (·.aid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (setAction_aid_s_hh aid f l hf_f)
theorem removeAction_aid_s_hh (aid : Nat) (l : List IrqAction) : ((removeAction aid l).map (·.aid)).Sublist (l.map (·.aid)) := by
  induction l with
  | nil => simp [removeAction]
  | cons a0 t ih =>
    simp only [removeAction, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_aid_removeAction_id (aid : Nat) (l : List IrqAction) (h : NoDupNat (l.map (·.aid))) : NoDupNat ((removeAction aid l).map (·.aid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeAction_aid_s_hh aid l)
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
theorem NoDupNat_IrqAction_aid_uq_hh (l : List IrqAction) (hn : NoDupNat (l.map (·.aid))) (x y : IrqAction) (hx : x ∈ l) (hy : y ∈ l) (e : x.aid = y.aid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_IrqAction_aid_ax_hh (l : List IrqAction) (a : IrqAction) (hn : NoDupNat (l.map (·.aid))) (h : ∀ y ∈ l, y.aid ≠ a.aid) : NoDupNat ((l ++ [a]).map (·.aid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem setAction_yw (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (x : IrqAction) (h : x ∈ setAction aid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setAction] at h
  | cons a0 t ih => simp only [setAction] at h; grind
theorem setAction_yz_hh (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (h : ∀ y ∈ l, y.aid ≠ aid0) : setAction aid0 f0 l = l := by
  induction l with
  | nil => simp [setAction]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [setAction, *]
theorem setAction_aid_yk_hh (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (hf : ∀ y, (f0 y).aid = y.aid) (hn : (l.map (·.aid)).Nodup) (x : IrqAction) (h : x ∈ setAction aid0 f0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [setAction] at h
  | cons a0 t ih => have hz := setAction_yz_hh aid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [setAction] at h; grind
theorem setAction_getAction_fs (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (hf : ∀ y, (f0 y).aid = y.aid) : getAction aid0 (setAction aid0 f0 l) = (getAction aid0 l).map f0 := by
  induction l with
  | nil => simp [setAction, getAction]
  | cons a0 t ih => by_cases c : a0.aid = aid0 <;> simp [setAction, getAction, c, hf, ih]
theorem setAction_getAction_fo (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (j : Nat) (hf : ∀ y, (f0 y).aid = y.aid) (hj : j ≠ aid0) : getAction j (setAction aid0 f0 l) = getAction j l := by
  induction l with
  | nil => simp [setAction, getAction]
  | cons a0 t ih => by_cases c : a0.aid = aid0 <;> by_cases c2 : a0.aid = j <;> first | (simp [setAction, getAction, c, c2, hf, ih]; done) | (simp [setAction, getAction, c, c2, hf, ih] <;> simp_all; done) | grind [setAction, getAction]
theorem setAction_NoDupNat_yi_hh (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (y : IrqAction) (hn : NoDupNat (l.map (·.aid))) (h : y ∈ l) : (y ∈ setAction aid0 f0 l ∧ y.aid ≠ aid0) ∨ (f0 y ∈ setAction aid0 f0 l ∧ y.aid = aid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := setAction_yz_hh aid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.aid = aid0
      · exact Or.inr ⟨by simp [setAction, c], c⟩
      · exact Or.inl ⟨by simp [setAction, c], c⟩
    · by_cases c : a0.aid = aid0
      · have e : y.aid ≠ aid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [setAction, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [setAction, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [setAction, c, q.1], q.2⟩
grind_pattern setAction_NoDupNat_yi_hh => setAction aid0 f0 l, y ∈ l
theorem setAction_NoDupNat_ye_hh (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (e x : IrqAction) (hf : ∀ y, (f0 y).aid = y.aid) (hn : NoDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) (h : x ∈ setAction aid0 f0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases setAction_aid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_IrqAction_aid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern setAction_NoDupNat_ye_hh => x ∈ setAction aid0 f0 l, e ∈ l
theorem setAction_NoDupNat_yk (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (hf : ∀ y, (f0 y).aid = y.aid) (hn : NoDupNat (l.map (·.aid))) (x : IrqAction) (h : x ∈ setAction aid0 f0 l) : (x ∈ l ∧ x.aid ≠ aid0) ∨ ∃ y ∈ l, y.aid = aid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact setAction_aid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getAction_pk_hh (aid0 : Nat) (l : List IrqAction) (e : IrqAction) (h : getAction aid0 l = some e) : e ∈ l ∧ (e.aid == aid0) := by
  induction l generalizing e with
  | nil => simp [getAction] at h
  | cons a0 t ih => first | grind [getAction] | (simp only [getAction] at h; (repeat' split at h) <;> grind)
grind_pattern getAction_pk_hh => getAction aid0 l, some e
theorem getAction_pk (aid0 : Nat) (l : List IrqAction) (e : IrqAction) (h : getAction aid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getAction] at h
  | cons a0 t ih => first | grind [getAction] | (simp only [getAction] at h; (repeat' split at h) <;> grind)
theorem setAction_mp_hh (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) : setAction aid0 f0 l = l.map (fun y => (if y.aid == aid0 then f0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [setAction, List.map_cons, ih]
theorem setAction_mp_e_hh (aid0 : Nat) (f0 : IrqAction → IrqAction) (l : List IrqAction) (x : IrqAction) (h : x ∈ setAction aid0 f0 l) : ∃ y ∈ l, x = (if y.aid == aid0 then f0 y else y) := by
  rw [setAction_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern setAction_mp_e_hh => x ∈ setAction aid0 f0 l
theorem removeAction_rz_hh (aid0 : Nat) (l : List IrqAction) (h : ∀ y ∈ l, y.aid ≠ aid0) : removeAction aid0 l = l := by
  induction l with
  | nil => simp [removeAction]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeAction, *]
theorem removeAction_rk_hh (aid0 : Nat) (l : List IrqAction) (hn : (l.map (·.aid)).Nodup) (x : IrqAction) : x ∈ removeAction aid0 l ↔ x ∈ l ∧ x.aid ≠ aid0 := by
  induction l with
  | nil => simp [removeAction]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeAction_rz_hh aid0 t; have hm : ∀ y ∈ t, y.aid ≠ a0.aid := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.aid = aid0
    · have w := hz (by rw [← c]; exact hm); simp [removeAction, c, w]; grind
    · simp [removeAction, c, i]; grind
theorem List_length_removeAction_rm_hh  (aid0 : Nat) (l : List IrqAction) (e : IrqAction) (hn : (l.map (·.aid)).Nodup) (hm : e ∈ l) (hk : e.aid = aid0) : List.length  (removeAction aid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeAction_rz_hh aid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeAction, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.aid = aid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeAction, List.length_cons, c] at *; omega
theorem removeAction_NoDupNat_ri (aid0 : Nat) (l : List IrqAction) (hn : NoDupNat (l.map (·.aid))) (x : IrqAction) (h : x ∈ removeAction aid0 l) : x ∈ l ∧ x.aid ≠ aid0 := by
  rw [NoDupNat_n_hh] at hn; exact (removeAction_rk_hh _ l hn x).1 h
theorem List_length_removeAction_NoDupNat_rp_hh  (aid0 : Nat) (l : List IrqAction) (e : IrqAction) (hn : NoDupNat (l.map (·.aid))) (hm : e ∈ l) (hk : e.aid = aid0) : List.length  (removeAction aid0 l) + List.length  [e] = List.length  l := by
  rw [NoDupNat_n_hh] at hn; exact List_length_removeAction_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeAction_NoDupNat_rp_hh => List.length  (removeAction aid0 l), e ∈ l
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
def cn (g : IrqAction → Nat) : List IrqAction → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : IrqAction → Nat) (l : List IrqAction) (x : IrqAction) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : IrqAction → IrqAction) (l : List IrqAction) (h : i ∉ l.map (·.aid)) : setAction i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [setAction]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : IrqAction → IrqAction) (l : List IrqAction) (p : IrqAction) (h : getAction i l = some p) (n : NoDupNat (l.map (·.aid))) (hk : (f p).aid = p.aid) : (p ∈ l ∧ p.aid = i) ∧ (setAction i f l).map (·.aid) = l.map (·.aid) ∧ (∀ x ∈ setAction i f l, x = f p ∨ (x ∈ l ∧ x.aid ≠ i)) ∧ (∀ g : IrqAction → Nat, cn g (setAction i f l) + g p = cn g l + g (f p)) ∧ getAction i (setAction i f l) = some (f p) ∧ f p ∈ setAction i f l ∧ ∀ y ∈ l, y.aid ≠ i → y ∈ setAction i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getAction] at h; simp only [setAction]; split at h
    · rename_i z; cases h; have z' : p.aid = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getAction]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.aid ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getAction]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem gn (i : Nat) (l : List IrqAction) (h : getAction i l = none) : ∀ r ∈ l, r.aid ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getAction] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List IrqAction) (h : getAction i l = none) : i ∉ l.map (·.aid) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
theorem rs (i : Nat) (l : List IrqAction) : (removeAction i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeAction]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
def I (a : IrqAction) : Nat := if a.oneshot && a.threadActive then 1 else 0
theorem fo (g : IrqAction → Nat) (l : List IrqAction) (a : Nat) : l.foldl (fun c w => c + g w) a = a + cn g l := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, cn, ih]; omega
theorem s1 (l : List IrqAction) : countActiveOneshot l = cn I l := (fo I l 0).trans (Nat.zero_add _)
theorem rc (g : IrqAction → Nat) (i : Nat) (l : List IrqAction) (p : IrqAction) (h : getAction i l = some p) : cn g (removeAction i l) + g p = cn g l := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getAction] at h; simp only [removeAction]; split at h
                   · rename_i z; cases h; rw [if_pos z]; simp only [cn]; omega
                   · rename_i z; rw [if_neg z]; have := ih h; simp only [cn]; omega
theorem cl (g : IrqAction → Nat) (l : List IrqAction) (p : IrqAction) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
theorem mk (a b : Nat) : ((decide (a > 0) || decide (b > 0)) = true) ↔ (a > 0 ∨ b > 0) := by simp
theorem ini : ValidIrqManage initIrqManage := ⟨trivial, rfl, rfl, fun a m => (by cases m), by decide⟩
theorem step_ok (s : IrqManageState) (o : IrqManageOp) (h : ValidIrqManage s) : ValidIrqManage (stepIrqManage s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h; rw [s1] at h3
  cases o with
  | requestAction i b =>
    simp only [stepIrqManage]; split
    · exact h
    · rename_i z; refine ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z))), h2, ?_, fun x m k => ?_, h5⟩
      · (try dsimp only); rw [s1, ca, h3]; simp [I]
      · rcases List.mem_append.1 m with m | m
        · exact h4 x m k
        · rw [List.mem_singleton.1 m] at k; cases k
  | disableIrq => exact ⟨h1, by simp only [stepIrqManage]; omega, by simp only [stepIrqManage]; rw [s1]; exact h3, h4, ⟨fun _ => Or.inl (Nat.succ_pos _), fun _ => rfl⟩⟩
  | enableIrq =>
    simp only [stepIrqManage]; split
    · exact h
    · rename_i z; have z : s.disableDepth ≠ 0 := by simpa using z
      exact ⟨h1, by (try dsimp only); omega, by (try dsimp only); rw [s1]; exact h3, h4, mk _ _⟩
  | handleHardIrq i =>
    simp only [stepIrqManage]; split
    · exact h
    · split
      · exact h
      · rename_i p e; split
        · exact h
        · rename_i z; split
          · rename_i y; obtain ⟨-, a2, a3, a4, -⟩ := ku i (fun x => { x with threadActive := true }) _ p e h1 rfl
            refine ⟨by (try dsimp only); rw [a2]; exact h1, h2, ?_, fun x m k => ?_, ⟨fun _ => Or.inr (Nat.succ_pos _), fun _ => rfl⟩⟩
            · have := a4 I; (try dsimp only); rw [s1, h3]; simp [I, z, y] at this ⊢; exact this.symm
            · rcases a3 x m with q | q
              · rw [q]; exact y
              · exact h4 x q.1 k
          · exact h
  | finalizeOneshot i =>
    simp only [stepIrqManage]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; have z : p.oneshot = true ∧ p.threadActive = true := by simpa using z
        obtain ⟨-, a2, a3, a4, -⟩ := ku i (fun x => { x with threadActive := false }) _ p e h1 rfl
        refine ⟨by (try dsimp only); rw [a2]; exact h1, h2, ?_, fun x m k => ?_, mk _ _⟩
        · have := a4 I; (try dsimp only); rw [s1, h3]; simp [I, z.1, z.2] at this ⊢; rw [← this]; rfl
        · rcases a3 x m with q | q
          · rw [q] at k; cases k
          · exact h4 x q.1 k
  | freeAction i =>
    simp only [stepIrqManage]; split
    · exact h
    · rename_i p e; split
      · exact h
      · rename_i z; have := rc I i _ p e; have R := rs i s.actions
        exact ⟨ns _ _ h1 (R.map _), h2, by (try dsimp only); rw [s1, h3]; simp [I, z] at this ⊢; exact this.symm, fun x m => h4 x (R.subset m), h5⟩
theorem c1 (s : IrqManageState) (a : IrqAction) (h : ValidIrqManage s) (m : a ∈ s.actions) (o : a.oneshot = true) (t : a.threadActive = true) : s.lineMasked = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; rw [s1] at h3; have := cl I _ a m; simp only [I, o, t] at this; exact h5.2 (Or.inr (by rw [h3]; exact this))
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
--nohint rs
--nohint I
--nohint fo
--nohint s1
--nohint rc
--nohint cl
--nohint mk
--nohint ini
--nohint c1



theorem run_ok (ops : List IrqManageOp) : ∀ s, ValidIrqManage s → ValidIrqManage (runIrqManage s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidIrqManage (initIrqManage ) := by
  first | (simp [ValidIrqManage, initIrqManage, NoDupNat, getAction, setAction, removeAction, countActiveOneshot, rejIrq, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri]; done) | grind [ValidIrqManage, initIrqManage, NoDupNat, getAction, setAction, removeAction, countActiveOneshot, rejIrq, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri] | (simp [ValidIrqManage, initIrqManage, NoDupNat, getAction, setAction, removeAction, countActiveOneshot, rejIrq, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri]; omega)
theorem reach_ok  (ops : List IrqManageOp) : ValidIrqManage (runIrqManage (initIrqManage ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runIrqManage (initIrqManage ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · rename_i h m o t; exact c1 _ _ h m o t
  · rename_i h m o t; have k := c1 _ _ h m o t; simp only [stepIrqManage]; rw [if_pos k]; rfl
  · rename_i h m o t; have k := c1 _ _ h m o t; simp only [stepIrqManage]; rw [if_pos k]; rfl
  · (simp_all [NoDupNat, getAction, setAction, removeAction, countActiveOneshot, initIrqManage, rejIrq, stepIrqManage, runIrqManage, ValidIrqManage, irqManageWitness, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri]; done)
  · (simp_all [NoDupNat, getAction, setAction, removeAction, countActiveOneshot, initIrqManage, rejIrq, stepIrqManage, runIrqManage, ValidIrqManage, irqManageWitness, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri]; done)
  · grind [ValidIrqManage, stepIrqManage, NoDupNat, getAction, setAction, removeAction, countActiveOneshot, rejIrq, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri]
  · grind [ValidIrqManage, stepIrqManage, NoDupNat, getAction, setAction, removeAction, countActiveOneshot, rejIrq, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri]
  · grind [ValidIrqManage, stepIrqManage, NoDupNat, getAction, setAction, removeAction, countActiveOneshot, rejIrq, getAction_mem, getAction_none, getAction_isNone, removeAction_len, removeAction_mem, NoDupNat_append, setAction_len_le, setAction_len_eq, NoDupNat_app, NoDupNat_cat, getAction_gs, getAction_gn, removeAction_gm, removeAction_gk, removeAction_getAction_gl, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_aid_ap_id, NoDupNat_aid_setAction_id, NoDupNat_aid_removeAction_id, setAction_yw, setAction_getAction_fs, setAction_getAction_fo, setAction_NoDupNat_yk, getAction_pk, removeAction_NoDupNat_ri]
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
  · decide +kernel
  · decide +kernel
