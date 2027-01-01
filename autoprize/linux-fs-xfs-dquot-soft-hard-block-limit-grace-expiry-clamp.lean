/-
  AutoPrize (autoprize.org), problem linux-fs-xfs-dquot-soft-hard-block-limit-grace-expiry-clamp
  Accepted 2026-12-31, proof id 61180, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDq_mem (k : Nat) (l : List XfsDquot) (e : XfsDquot) (h : findDq k l = some e) : e ∈ l ∧ e.dqId = k := by
  induction l <;> first | grind [findDq] | grind (splits := 20) [findDq, Option.isSome]
theorem findDq_none (k : Nat) (l : List XfsDquot) (h : findDq k l = none) : ∀ e ∈ l, e.dqId ≠ k := by
  induction l <;> first | grind [findDq] | grind (splits := 20) [findDq, Option.isSome]
theorem findDq_isNone (k : Nat) (l : List XfsDquot) (h : (findDq k l).isSome = false) : findDq k l = none := by
  induction l <;> first | grind [findDq, Option.isSome] | grind (splits := 20) [findDq, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateDq_len_le (id : Nat) (fn : XfsDquot → XfsDquot) (l : List XfsDquot) : (updateDq id fn l).length ≤ l.length := by
  induction l <;> first | grind [updateDq] | grind (splits := 20) [updateDq, Option.isSome]
theorem updateDq_len_eq (id : Nat) (fn : XfsDquot → XfsDquot) (l : List XfsDquot) : (updateDq id fn l).length = l.length := by
  induction l <;> first | grind [updateDq] | grind (splits := 20) [updateDq, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findDq_gs (id : Nat) (l : List XfsDquot) (x : XfsDquot) (h : findDq id l = some x) : x ∈ l ∧ (x.dqId == id) := by
  induction l <;> first | grind [findDq] | grind (splits := 20) [findDq, Option.isSome]
theorem findDq_gn (id : Nat) (l : List XfsDquot) (h : findDq id l = none) : ∀ x ∈ l, ¬(x.dqId == id) := by
  induction l <;> first | grind [findDq] | grind (splits := 20) [findDq, Option.isSome]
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
theorem NoDupNat_dqId_ap_id (a : XfsDquot) (l : List XfsDquot) (h : NoDupNat (l.map (·.dqId))) (h2 : ∀ x ∈ l, x.dqId ≠ a.dqId) : NoDupNat ((l ++ [a]).map (·.dqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateDq_dqId_s_hh (id : Nat) (fn : XfsDquot → XfsDquot) (l : List XfsDquot) (hf_fn : ∀ x, (fn x).dqId = x.dqId) : ((updateDq id fn l).map (·.dqId)).Sublist (l.map (·.dqId)) := by
  induction l with
  | nil => simp [updateDq]
  | cons a0 t ih =>
    simp only [updateDq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_dqId_updateDq_id (id : Nat) (fn : XfsDquot → XfsDquot) (l : List XfsDquot) (hf_fn : ∀ x, (fn x).dqId = x.dqId) (h : NoDupNat (l.map (·.dqId))) : NoDupNat ((updateDq id fn l).map (·.dqId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateDq_dqId_s_hh id fn l hf_fn)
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
theorem NoDupNat_XfsDquot_dqId_uq_hh (l : List XfsDquot) (hn : NoDupNat (l.map (·.dqId))) (x y : XfsDquot) (hx : x ∈ l) (hy : y ∈ l) (e : x.dqId = y.dqId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_XfsDquot_dqId_ax_hh (l : List XfsDquot) (a : XfsDquot) (hn : NoDupNat (l.map (·.dqId))) (h : ∀ y ∈ l, y.dqId ≠ a.dqId) : NoDupNat ((l ++ [a]).map (·.dqId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateDq_yw (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (x : XfsDquot) (h : x ∈ updateDq id0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.dqId = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateDq] at h
  | cons a0 t ih => simp only [updateDq] at h; grind
theorem updateDq_yz_hh (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (h : ∀ y ∈ l, y.dqId ≠ id0) : updateDq id0 fn0 l = l := by
  induction l with
  | nil => simp [updateDq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateDq, *]
theorem updateDq_dqId_yk_hh (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (hf : ∀ y, (fn0 y).dqId = y.dqId) (hn : (l.map (·.dqId)).Nodup) (x : XfsDquot) (h : x ∈ updateDq id0 fn0 l) : (x ∈ l ∧ x.dqId ≠ id0) ∨ ∃ y ∈ l, y.dqId = id0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateDq] at h
  | cons a0 t ih => have hz := updateDq_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateDq] at h; grind
theorem updateDq_findDq_fs (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (hf : ∀ y, (fn0 y).dqId = y.dqId) : findDq id0 (updateDq id0 fn0 l) = (findDq id0 l).map fn0 := by
  induction l with
  | nil => simp [updateDq, findDq]
  | cons a0 t ih => by_cases c : a0.dqId = id0 <;> simp [updateDq, findDq, c, hf, ih]
theorem updateDq_findDq_fo (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (j : Nat) (hf : ∀ y, (fn0 y).dqId = y.dqId) (hj : j ≠ id0) : findDq j (updateDq id0 fn0 l) = findDq j l := by
  induction l with
  | nil => simp [updateDq, findDq]
  | cons a0 t ih => by_cases c : a0.dqId = id0 <;> by_cases c2 : a0.dqId = j <;> first | (simp [updateDq, findDq, c, c2, hf, ih]; done) | (simp [updateDq, findDq, c, c2, hf, ih] <;> simp_all; done) | grind [updateDq, findDq]
theorem updateDq_NoDupNat_yi_hh (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (y : XfsDquot) (hn : NoDupNat (l.map (·.dqId))) (h : y ∈ l) : (y ∈ updateDq id0 fn0 l ∧ y.dqId ≠ id0) ∨ (fn0 y ∈ updateDq id0 fn0 l ∧ y.dqId = id0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateDq_yz_hh id0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.dqId = id0
      · exact Or.inr ⟨by simp [updateDq, c], c⟩
      · exact Or.inl ⟨by simp [updateDq, c], c⟩
    · by_cases c : a0.dqId = id0
      · have e : y.dqId ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateDq, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateDq, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateDq, c, q.1], q.2⟩
grind_pattern updateDq_NoDupNat_yi_hh => updateDq id0 fn0 l, y ∈ l
theorem updateDq_NoDupNat_ye_hh (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (e x : XfsDquot) (hf : ∀ y, (fn0 y).dqId = y.dqId) (hn : NoDupNat (l.map (·.dqId))) (hm : e ∈ l) (hk : e.dqId = id0) (h : x ∈ updateDq id0 fn0 l) : (x ∈ l ∧ x.dqId ≠ id0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateDq_dqId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_XfsDquot_dqId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateDq_NoDupNat_ye_hh => x ∈ updateDq id0 fn0 l, e ∈ l
theorem updateDq_NoDupNat_yk (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (hf : ∀ y, (fn0 y).dqId = y.dqId) (hn : NoDupNat (l.map (·.dqId))) (x : XfsDquot) (h : x ∈ updateDq id0 fn0 l) : (x ∈ l ∧ x.dqId ≠ id0) ∨ ∃ y ∈ l, y.dqId = id0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateDq_dqId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findDq_pk_hh (id0 : Nat) (l : List XfsDquot) (e : XfsDquot) (h : findDq id0 l = some e) : e ∈ l ∧ (e.dqId == id0) := by
  induction l generalizing e with
  | nil => simp [findDq] at h
  | cons a0 t ih => first | grind [findDq] | (simp only [findDq] at h; (repeat' split at h) <;> grind)
grind_pattern findDq_pk_hh => findDq id0 l, some e
theorem findDq_pk (id0 : Nat) (l : List XfsDquot) (e : XfsDquot) (h : findDq id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findDq] at h
  | cons a0 t ih => first | grind [findDq] | (simp only [findDq] at h; (repeat' split at h) <;> grind)
theorem updateDq_mp_hh (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) : updateDq id0 fn0 l = l.map (fun y => (if y.dqId == id0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateDq, List.map_cons, ih]
theorem updateDq_mp_e_hh (id0 : Nat) (fn0 : XfsDquot → XfsDquot) (l : List XfsDquot) (x : XfsDquot) (h : x ∈ updateDq id0 fn0 l) : ∃ y ∈ l, x = (if y.dqId == id0 then fn0 y else y) := by
  rw [updateDq_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateDq_mp_e_hh => x ∈ updateDq id0 fn0 l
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
theorem gn (i : Nat) (l : List XfsDquot) (h : findDq i l = none) : ∀ r ∈ l, r.dqId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [findDq] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List XfsDquot) (h : findDq i l = none) : i ∉ l.map (·.dqId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
def cn (g : XfsDquot → Nat) : List XfsDquot → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : XfsDquot → Nat) (l : List XfsDquot) (x : XfsDquot) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem uo (i : Nat) (f : XfsDquot → XfsDquot) (l : List XfsDquot) (h : i ∉ l.map (·.dqId)) : updateDq i f l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [updateDq]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e)), ih h.2]
theorem ku (i : Nat) (f : XfsDquot → XfsDquot) (l : List XfsDquot) (p : XfsDquot) (h : findDq i l = some p) (n : NoDupNat (l.map (·.dqId))) (hk : (f p).dqId = p.dqId) : (p ∈ l ∧ p.dqId = i) ∧ (updateDq i f l).map (·.dqId) = l.map (·.dqId) ∧ (∀ x ∈ updateDq i f l, x = f p ∨ (x ∈ l ∧ x.dqId ≠ i)) ∧ (∀ g : XfsDquot → Nat, cn g (updateDq i f l) + g p = cn g l + g (f p)) ∧ findDq i (updateDq i f l) = some (f p) ∧ f p ∈ updateDq i f l ∧ ∀ y ∈ l, y.dqId ≠ i → y ∈ updateDq i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findDq] at h; simp only [updateDq]; split at h
    · rename_i z; cases h; have z' : p.dqId = i := by simpa using z
      rw [if_pos z, uo i f t (by rw [← z']; exact n.1)]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [findDq]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.dqId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [findDq]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mk (s : XfsQuotaState) (h : ValidXfsQuota s) (i : Nat) (d : XfsDquot) (e : findDq i s.dquots = some d) (f : XfsDquot → XfsDquot) (hk : (f d).dqId = d.dqId) (a b c r : Nat) (q : 0 < (f d).blkSoftLimit ∧ (f d).blkSoftLimit ≤ (f d).blkHardLimit ∧ 0 < (f d).gracePeriod ∧ (f d).bcount + (f d).resBcount ≤ (f d).blkHardLimit ∧ ((f d).bcount + (f d).resBcount > (f d).blkSoftLimit → (f d).btimerSet = true) ∧ ((f d).btimerSet = false → (f d).bTimer = 0 ∧ (f d).bcount + (f d).resBcount ≤ (f d).blkSoftLimit)) : ValidXfsQuota ⟨s.now, updateDq i f s.dquots, a, b, c, r⟩ := by
  obtain ⟨-, a2, a3, -⟩ := ku i f _ _ e h.1 hk; refine ⟨by dsimp only; rw [a2]; exact h.1, fun x m => ?_⟩
  rcases a3 x m with k | k
  · rw [k]; exact q
  · exact h.2 x k.1
theorem step_ok (s : XfsQuotaState) (o : DquotOp) (h : ValidXfsQuota s) : ValidXfsQuota (stepXfsQuota s o) := by
  have ⟨h1, h2⟩ := h
  cases o with
  | advanceTime d => exact h
  | createDquot i a b g =>
    simp only [stepXfsQuota]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_false_iff_not, beq_eq_false_iff_ne] at z
      refine ⟨⟨gk _ _ (oi _ z.2), h1⟩, fun x m => ?_⟩; rcases List.mem_cons.1 m with m | m
      · rw [m]; dsimp only; refine ⟨by omega, by omega, by omega, by omega, fun k => by omega, fun _ => ⟨rfl, by omega⟩⟩
      · exact h2 x m
  | reserveBlocks i n =>
    simp only [stepXfsQuota]; split
    · exact h
    · rename_i d e; split
      · exact h
      · split
        · exact h
        · rename_i z y; obtain ⟨⟨m, -⟩, -⟩ := ku i id _ _ e h1 rfl; obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h2 d m
          refine mk s h i d e _ (by rfl) _ _ _ _ ⟨p1, p2, p3, by dsimp only; omega, ?_, ?_⟩ <;> dsimp only <;> by_cases c : d.bcount + d.resBcount + n > d.blkSoftLimit <;> cases b : d.btimerSet <;> rw [b] at p5 p6 <;> (try simp at p5 p6) <;> simp [c] <;> omega
  | commitResv i n =>
    simp only [stepXfsQuota]; split
    · exact h
    · rename_i d e; obtain ⟨⟨m, -⟩, -⟩ := ku i id _ _ e h1 rfl; obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h2 d m
      exact mk s h i d e _ (by rfl) _ _ _ _ ⟨p1, p2, p3, by dsimp only; omega, fun k => p5 (by dsimp only at k; omega), fun k => ⟨(p6 k).1, by have := (p6 k).2; dsimp only; omega⟩⟩
  | freeBlocks i n =>
    simp only [stepXfsQuota]; split
    · exact h
    · rename_i d e; obtain ⟨⟨m, -⟩, -⟩ := ku i id _ _ e h1 rfl; obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h2 d m
      refine mk s h i d e _ (by rfl) _ _ _ _ ⟨p1, p2, p3, by dsimp only; omega, ?_, ?_⟩ <;> dsimp only <;> by_cases c : d.bcount - min n d.bcount + d.resBcount ≤ d.blkSoftLimit <;> cases b : d.btimerSet <;> rw [b] at p5 p6 <;> (try simp at p5 p6) <;> simp [c] <;> omega
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint cn
--nohint ca
--nohint uo
--nohint ku
--nohint mk



theorem run_ok (ops : List DquotOp) : ∀ s, ValidXfsQuota s → ValidXfsQuota (runXfsQuota s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidXfsQuota (initXfsQuota ) := by
  first | (simp [ValidXfsQuota, initXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; done) | grind [ValidXfsQuota, initXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk] | (simp [ValidXfsQuota, initXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; omega)
theorem reach_ok  (ops : List DquotOp) : ValidXfsQuota (runXfsQuota (initXfsQuota ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runXfsQuota (initXfsQuota ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidXfsQuota, initXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; done) | grind [ValidXfsQuota, initXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk] | (simp [ValidXfsQuota, initXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; omega))
  · (simp_all [NoDupNat, findDq, updateDq, initXfsQuota, stepXfsQuota, runXfsQuota, ValidXfsQuota, xfsQuotaWitness, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; done)
  · (simp_all [NoDupNat, findDq, updateDq, initXfsQuota, stepXfsQuota, runXfsQuota, ValidXfsQuota, xfsQuotaWitness, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; done)
  · (simp_all [NoDupNat, findDq, updateDq, initXfsQuota, stepXfsQuota, runXfsQuota, ValidXfsQuota, xfsQuotaWitness, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; done)
  · (simp_all [NoDupNat, findDq, updateDq, initXfsQuota, stepXfsQuota, runXfsQuota, ValidXfsQuota, xfsQuotaWitness, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]; done)
  · grind [ValidXfsQuota, stepXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]
  · grind [ValidXfsQuota, stepXfsQuota, NoDupNat, findDq, updateDq, findDq_mem, findDq_none, findDq_isNone, NoDupNat_append, updateDq_len_le, updateDq_len_eq, NoDupNat_app, NoDupNat_cat, findDq_gs, findDq_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dqId_ap_id, NoDupNat_dqId_updateDq_id, updateDq_yw, updateDq_findDq_fs, updateDq_findDq_fo, updateDq_NoDupNat_yk, findDq_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
