/-
  AutoPrize (autoprize.org), problem linux-nvmet-rdma-rq-wqe-pool-inline-bound
  Accepted 2026-12-31, proof id 61234, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getWqe_mem (k : Nat) (l : List RdmaWqe) (e : RdmaWqe) (h : getWqe k l = some e) : e ∈ l ∧ e.wqeId = k := by
  induction l <;> first | grind [getWqe] | grind (splits := 20) [getWqe, Option.isSome]
theorem getWqe_none (k : Nat) (l : List RdmaWqe) (h : getWqe k l = none) : ∀ e ∈ l, e.wqeId ≠ k := by
  induction l <;> first | grind [getWqe] | grind (splits := 20) [getWqe, Option.isSome]
theorem getWqe_isNone (k : Nat) (l : List RdmaWqe) (h : (getWqe k l).isSome = false) : getWqe k l = none := by
  induction l <;> first | grind [getWqe, Option.isSome] | grind (splits := 20) [getWqe, Option.isSome, Option.isSome]
theorem updateWqe_mem (k : Nat) (fn : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (x : RdmaWqe) (h : x ∈ updateWqe k fn l) : x ∈ l ∨ ∃ e, getWqe k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getWqe, updateWqe] | grind (splits := 20) [getWqe, updateWqe, Option.isSome]
theorem updateWqe_same (k : Nat) (fn : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (hf : ∀ e, (fn e).wqeId = e.wqeId) : getWqe k (updateWqe k fn l) = (getWqe k l).map fn := by
  induction l <;> first | grind [getWqe, updateWqe] | grind (splits := 20) [getWqe, updateWqe, Option.isSome]
theorem updateWqe_other (k j : Nat) (fn : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (hf : ∀ e, (fn e).wqeId = e.wqeId) (h : j ≠ k) : getWqe j (updateWqe k fn l) = getWqe j l := by
  induction l <;> first | grind [getWqe, updateWqe] | grind (splits := 20) [getWqe, updateWqe, Option.isSome]
theorem updateWqe_length (k : Nat) (fn : RdmaWqe → RdmaWqe) (l : List RdmaWqe) : (updateWqe k fn l).length = l.length := by
  induction l <;> first | grind [updateWqe] | grind (splits := 20) [updateWqe, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getWqe_gs (wid : Nat) (l : List RdmaWqe) (x : RdmaWqe) (h : getWqe wid l = some x) : x ∈ l ∧ (x.wqeId == wid) := by
  induction l <;> first | grind [getWqe] | grind (splits := 20) [getWqe, Option.isSome]
theorem getWqe_gn (wid : Nat) (l : List RdmaWqe) (h : getWqe wid l = none) : ∀ x ∈ l, ¬(x.wqeId == wid) := by
  induction l <;> first | grind [getWqe] | grind (splits := 20) [getWqe, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countWqeState_app_add (st : WqeState) (l m : List RdmaWqe) : countWqeState st (l ++ m) = countWqeState st l + countWqeState st m := by
  induction l <;> first | grind [countWqeState] | grind (splits := 20) [countWqeState, Option.isSome]
theorem countWqeState_updateWqe (st : WqeState) (k : Nat) (fn : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (e : RdmaWqe) (h : getWqe k l = some e) : countWqeState st (updateWqe k fn l) + ((if e.state == st then 1 else 0)) = countWqeState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [getWqe, updateWqe, countWqeState] | grind (splits := 20) [getWqe, updateWqe, countWqeState, Option.isSome]
theorem countWqeState_getWqe_ge (st : WqeState) (k : Nat) (l : List RdmaWqe) (e : RdmaWqe) (h : getWqe k l = some e) : ((if e.state == st then 1 else 0)) ≤ countWqeState st l := by
  induction l <;> first | grind [getWqe, countWqeState] | grind (splits := 20) [getWqe, countWqeState, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_wqeId_ap_id (a : RdmaWqe) (l : List RdmaWqe) (h : NoDupNat (l.map (·.wqeId))) (h2 : ∀ x ∈ l, x.wqeId ≠ a.wqeId) : NoDupNat ((l ++ [a]).map (·.wqeId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateWqe_wqeId_s_hh (wid : Nat) (f : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (hf_f : ∀ x, (f x).wqeId = x.wqeId) : ((updateWqe wid f l).map (·.wqeId)).Sublist (l.map (·.wqeId)) := by
  induction l with
  | nil => simp [updateWqe]
  | cons a0 t ih =>
    simp only [updateWqe, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_wqeId_updateWqe_id (wid : Nat) (f : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (hf_f : ∀ x, (f x).wqeId = x.wqeId) (h : NoDupNat (l.map (·.wqeId))) : NoDupNat ((updateWqe wid f l).map (·.wqeId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (updateWqe_wqeId_s_hh wid f l hf_f)
theorem countWqeState_getWqe_fle (st : WqeState) (k0 : Nat) (l0 : List RdmaWqe) (e0 : RdmaWqe) (h : getWqe k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countWqeState st l0 := by
  induction l0 with
  | nil => simp [getWqe] at h
  | cons a0 t0 ih =>
    simp only [getWqe] at h; split at h
    · cases h; simp only [countWqeState]; omega
    · have := ih h; simp only [countWqeState]; omega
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
theorem NoDupNat_RdmaWqe_wqeId_uq_hh (l : List RdmaWqe) (hn : NoDupNat (l.map (·.wqeId))) (x y : RdmaWqe) (hx : x ∈ l) (hy : y ∈ l) (e : x.wqeId = y.wqeId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_RdmaWqe_wqeId_ax_hh (l : List RdmaWqe) (a : RdmaWqe) (hn : NoDupNat (l.map (·.wqeId))) (h : ∀ y ∈ l, y.wqeId ≠ a.wqeId) : NoDupNat ((l ++ [a]).map (·.wqeId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateWqe_yw (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (x : RdmaWqe) (h : x ∈ updateWqe wid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.wqeId = wid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateWqe] at h
  | cons a0 t ih => simp only [updateWqe] at h; grind
theorem updateWqe_yz_hh (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (h : ∀ y ∈ l, y.wqeId ≠ wid0) : updateWqe wid0 f0 l = l := by
  induction l with
  | nil => simp [updateWqe]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateWqe, *]
theorem updateWqe_wqeId_yk_hh (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (hf : ∀ y, (f0 y).wqeId = y.wqeId) (hn : (l.map (·.wqeId)).Nodup) (x : RdmaWqe) (h : x ∈ updateWqe wid0 f0 l) : (x ∈ l ∧ x.wqeId ≠ wid0) ∨ ∃ y ∈ l, y.wqeId = wid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateWqe] at h
  | cons a0 t ih => have hz := updateWqe_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateWqe] at h; grind
theorem countWqeState_updateWqe_ym_hh (st0 : WqeState) (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (e : RdmaWqe) (hn : (l.map (·.wqeId)).Nodup) (hm : e ∈ l) (hk : e.wqeId = wid0) : countWqeState st0 (updateWqe wid0 f0 l) + countWqeState st0 [e] = countWqeState st0 l + countWqeState st0 [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateWqe_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateWqe, countWqeState, w, hk]; try omega
    · have := i g; have c : ¬ (a0.wqeId = wid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateWqe, countWqeState, c] at *; omega
theorem countWqeState_updateWqe_NoDupNat_yp_hh (st0 : WqeState) (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (e : RdmaWqe) (hn : NoDupNat (l.map (·.wqeId))) (hm : e ∈ l) (hk : e.wqeId = wid0) : countWqeState st0 (updateWqe wid0 f0 l) + countWqeState st0 [e] = countWqeState st0 l + countWqeState st0 [f0 e] := by
  rw [NoDupNat_n_hh] at hn; exact countWqeState_updateWqe_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countWqeState_updateWqe_NoDupNat_yp_hh => countWqeState st0 (updateWqe wid0 f0 l), e ∈ l
theorem updateWqe_getWqe_fs (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (hf : ∀ y, (f0 y).wqeId = y.wqeId) : getWqe wid0 (updateWqe wid0 f0 l) = (getWqe wid0 l).map f0 := by
  induction l with
  | nil => simp [updateWqe, getWqe]
  | cons a0 t ih => by_cases c : a0.wqeId = wid0 <;> simp [updateWqe, getWqe, c, hf, ih]
theorem updateWqe_getWqe_fo (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (j : Nat) (hf : ∀ y, (f0 y).wqeId = y.wqeId) (hj : j ≠ wid0) : getWqe j (updateWqe wid0 f0 l) = getWqe j l := by
  induction l with
  | nil => simp [updateWqe, getWqe]
  | cons a0 t ih => by_cases c : a0.wqeId = wid0 <;> by_cases c2 : a0.wqeId = j <;> first | (simp [updateWqe, getWqe, c, c2, hf, ih]; done) | (simp [updateWqe, getWqe, c, c2, hf, ih] <;> simp_all; done) | grind [updateWqe, getWqe]
theorem updateWqe_NoDupNat_yi_hh (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (y : RdmaWqe) (hn : NoDupNat (l.map (·.wqeId))) (h : y ∈ l) : (y ∈ updateWqe wid0 f0 l ∧ y.wqeId ≠ wid0) ∨ (f0 y ∈ updateWqe wid0 f0 l ∧ y.wqeId = wid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateWqe_yz_hh wid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.wqeId = wid0
      · exact Or.inr ⟨by simp [updateWqe, c], c⟩
      · exact Or.inl ⟨by simp [updateWqe, c], c⟩
    · by_cases c : a0.wqeId = wid0
      · have e : y.wqeId ≠ wid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateWqe, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateWqe, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateWqe, c, q.1], q.2⟩
grind_pattern updateWqe_NoDupNat_yi_hh => updateWqe wid0 f0 l, y ∈ l
theorem updateWqe_NoDupNat_ye_hh (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (e x : RdmaWqe) (hf : ∀ y, (f0 y).wqeId = y.wqeId) (hn : NoDupNat (l.map (·.wqeId))) (hm : e ∈ l) (hk : e.wqeId = wid0) (h : x ∈ updateWqe wid0 f0 l) : (x ∈ l ∧ x.wqeId ≠ wid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateWqe_wqeId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_RdmaWqe_wqeId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateWqe_NoDupNat_ye_hh => x ∈ updateWqe wid0 f0 l, e ∈ l
theorem updateWqe_NoDupNat_yk (wid0 : Nat) (f0 : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (hf : ∀ y, (f0 y).wqeId = y.wqeId) (hn : NoDupNat (l.map (·.wqeId))) (x : RdmaWqe) (h : x ∈ updateWqe wid0 f0 l) : (x ∈ l ∧ x.wqeId ≠ wid0) ∨ ∃ y ∈ l, y.wqeId = wid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateWqe_wqeId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getWqe_pk_hh (wid0 : Nat) (l : List RdmaWqe) (e : RdmaWqe) (h : getWqe wid0 l = some e) : e ∈ l ∧ (e.wqeId == wid0) := by
  induction l generalizing e with
  | nil => simp [getWqe] at h
  | cons a0 t ih => first | grind [getWqe] | (simp only [getWqe] at h; (repeat' split at h) <;> grind)
grind_pattern getWqe_pk_hh => getWqe wid0 l, some e
theorem getWqe_pk (wid0 : Nat) (l : List RdmaWqe) (e : RdmaWqe) (h : getWqe wid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getWqe] at h
  | cons a0 t ih => first | grind [getWqe] | (simp only [getWqe] at h; (repeat' split at h) <;> grind)
theorem countWqeState_ml_hh (st0 : WqeState) (l : List RdmaWqe) (e : RdmaWqe) (h : e ∈ l) : countWqeState st0 [e] ≤ countWqeState st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countWqeState]; omega
                    · have := ih g; simp only [countWqeState] at *; omega
grind_pattern countWqeState_ml_hh => countWqeState st0 l, e ∈ l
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
def cn (g : RdmaWqe → Nat) : List RdmaWqe → Nat | [] => 0 | b :: r => g b + cn g r
theorem ca (g : RdmaWqe → Nat) (l : List RdmaWqe) (x : RdmaWqe) : cn g (l ++ [x]) = cn g l + g x := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem ku (i : Nat) (f : RdmaWqe → RdmaWqe) (l : List RdmaWqe) (p : RdmaWqe) (h : getWqe i l = some p) (n : NoDupNat (l.map (·.wqeId))) (hk : (f p).wqeId = p.wqeId) : (p ∈ l ∧ p.wqeId = i) ∧ (updateWqe i f l).map (·.wqeId) = l.map (·.wqeId) ∧ (∀ x ∈ updateWqe i f l, x = f p ∨ (x ∈ l ∧ x.wqeId ≠ i)) ∧ (∀ g : RdmaWqe → Nat, cn g (updateWqe i f l) + g p = cn g l + g (f p)) ∧ getWqe i (updateWqe i f l) = some (f p) ∧ f p ∈ updateWqe i f l ∧ ∀ y ∈ l, y.wqeId ≠ i → y ∈ updateWqe i f l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getWqe] at h; simp only [updateWqe]; split at h
    · rename_i z; cases h; have z' : p.wqeId = i := by simpa using z
      rw [if_pos z]
      refine ⟨⟨by simp, z'⟩, by simp only [List.map_cons, hk], fun x m => ?_, fun g => by simp only [cn]; omega, by simp only [getWqe]; rw [if_pos (by simp [hk, z'])], by simp, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · exact Or.inl m
        · exact Or.inr ⟨List.mem_cons_of_mem _ m, fun e => n.1 (List.mem_map.2 ⟨x, m, e.trans z'.symm⟩)⟩
      · rcases List.mem_cons.1 m with m | m
        · exact absurd (by rw [m]; exact z') q
        · exact List.mem_cons_of_mem _ m
    · rename_i z; rw [if_neg z]; have z' : a.wqeId ≠ i := by simpa using z
      obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ih h n.2
      refine ⟨⟨List.mem_cons_of_mem _ a1, a0⟩, by simp only [List.map_cons, a2], fun x m => ?_, fun g => by have := a4 g; simp only [cn]; omega, by simp only [getWqe]; rw [if_neg z]; exact a5, List.mem_cons_of_mem _ a6, fun y m q => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Or.inr ⟨by simp, z'⟩
        · exact (a3 x m).imp id fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; simp
        · exact List.mem_cons_of_mem _ (a7 y m q)
theorem mf (l : List RdmaWqe) (h : NoDupNat (l.map (·.wqeId))) (d : RdmaWqe) (m : d ∈ l) : getWqe d.wqeId l = some d := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [getWqe]; rcases List.mem_cons.1 m with m | m
                   · rw [m, if_pos (by simp)]
                   · rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h.1 (List.mem_map.2 ⟨d, m, e.symm⟩))]; exact ih h.2 m
theorem bq (a b : WqeState) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
def I (t : WqeState) (w : RdmaWqe) : Nat := if w.state == t then 1 else 0
theorem s1 (t : WqeState) (l : List RdmaWqe) : countWqeState t l = cn (I t) l := by
  induction l with
  | nil => rfl
  | cons p r ih => simp only [countWqeState, cn, ih, I]
theorem i4 (w : RdmaWqe) : I .free w + I .postedRq w + I .executing w + I .responding w = 1 := by
  simp only [I, bq]; cases w.state <;> simp
theorem cl (g : RdmaWqe → Nat) (l : List RdmaWqe) (p : RdmaWqe) (m : p ∈ l) : g p ≤ cn g l := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [cn]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; omega
                   · have := ih m; omega
theorem up (s : NvmetRdmaState) (h : ValidNvmetRdma s) (i : Nat) (w : RdmaWqe) (e : getWqe i s.wqes = some w) (f : RdmaWqe → RdmaWqe) (hk : (f w).wqeId = w.wqeId) (v : (f w).inlineLen ≤ s.maxInlineData ∧ ((f w).state ≠ .executing → (f w).inlineLen = 0)) (F P E R : Nat)
    (O : I .free w ≤ s.freeCount → I .postedRq w ≤ s.postedCount → I .executing w ≤ s.execCount → I .responding w ≤ s.respCount → F + I .free w = s.freeCount + I .free (f w) ∧ P + I .postedRq w = s.postedCount + I .postedRq (f w) ∧ E + I .executing w = s.execCount + I .executing (f w) ∧ R + I .responding w = s.respCount + I .responding (f w)) (a b c : Nat) : ValidNvmetRdma ⟨s.rqDepth, s.maxInlineData, updateWqe i f s.wqes, F, P, E, R, a, b, c⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h; obtain ⟨⟨a1, a0⟩, a2, a3, a4, a5, a6, a7⟩ := ku i f _ w e h3 hk
  rw [s1] at h4 h5 h6 h7; have c1 := a4 (I .free); have c2 := a4 (I .postedRq); have c3 := a4 (I .executing); have c4 := a4 (I .responding)
  obtain ⟨o1, o2, o3, o4⟩ := O (by rw [h4]; exact cl _ _ _ a1) (by rw [h5]; exact cl _ _ _ a1) (by rw [h6]; exact cl _ _ _ a1) (by rw [h7]; exact cl _ _ _ a1)
  have n1 := i4 w; have n2 := i4 (f w)
  have L : (updateWqe i f s.wqes).length = s.wqes.length := by have := congrArg List.length a2; simpa using this
  exact ⟨h1, L.trans h2, by (try dsimp only); rw [a2]; exact h3, by (try dsimp only); rw [s1]; omega, by (try dsimp only); rw [s1]; omega, by (try dsimp only); rw [s1]; omega, by (try dsimp only); rw [s1]; omega, by (try dsimp only); omega, fun x m => (a3 x m).elim (fun q => by rw [q]; exact v) fun q => h9 x q.1⟩
theorem step_ok (s : NvmetRdmaState) (o : RdmaOp) (h : ValidNvmetRdma s) : ValidNvmetRdma (stepNvmetRdma s o) := by
  cases o with
  | postRecv i =>
    simp only [stepNvmetRdma]; split
    · rename_i w e; split
      · exact h
      · rename_i z; have z : w.state = .free := by simpa [bne, bq] using z
        refine up s h i w e _ (by rfl) ⟨Nat.zero_le _, fun _ => rfl⟩ _ _ _ _ ?_ _ _ _; simp [I, bq, z] <;> omega
    · exact h
  | recvCapsule i c =>
    simp only [stepNvmetRdma]; split
    · rename_i w e; split
      · exact h
      · rename_i z; have z : w.state = .postedRq := by simpa [bne, bq] using z
        split
        · exact h
        · rename_i y; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at y
          refine up s h i w e _ (by rfl) ⟨by (try dsimp only); omega, fun k => absurd rfl k⟩ _ _ _ _ ?_ _ _ _; simp [I, bq, z] <;> omega
    · exact h
  | queueResp i =>
    simp only [stepNvmetRdma]; split
    · rename_i w e; split
      · exact h
      · rename_i z; have z : w.state = .executing := by simpa [bne, bq] using z
        refine up s h i w e _ (by rfl) ⟨Nat.zero_le _, fun _ => rfl⟩ _ _ _ _ ?_ _ _ _; simp [I, bq, z] <;> omega
    · exact h
  | sendDone i =>
    simp only [stepNvmetRdma]; split
    · rename_i w e; split
      · exact h
      · rename_i z; have z : w.state = .responding := by simpa [bne, bq] using z
        refine up s h i w e _ (by rfl) ⟨Nat.zero_le _, fun _ => rfl⟩ _ _ _ _ ?_ _ _ _; simp [I, bq, z] <;> omega
    · exact h
theorem mi (n i : Nat) : (mkInitWqesAux i n).length = n ∧ NoDupNat ((mkInitWqesAux i n).map (·.wqeId)) ∧ (∀ w ∈ mkInitWqesAux i n, i ≤ w.wqeId ∧ w.inlineLen = 0) ∧ countWqeState .free (mkInitWqesAux i n) = n ∧ countWqeState .postedRq (mkInitWqesAux i n) = 0 ∧ countWqeState .executing (mkInitWqesAux i n) = 0 ∧ countWqeState .responding (mkInitWqesAux i n) = 0 := by
  induction n generalizing i with
  | zero => exact ⟨rfl, trivial, fun w m => (by cases m), rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih (i + 1); simp only [mkInitWqesAux]
    refine ⟨by simp only [List.length_cons, a1], ⟨fun m => ?_, a2⟩, fun w m => ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨x, m, q⟩ := List.mem_map.1 m; have := (a3 x m).1; (try dsimp only at q); omega
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; exact ⟨Nat.le_refl _, rfl⟩
      · have := a3 w m; exact ⟨by omega, this.2⟩
    · simp only [countWqeState, a4, bq, decide_true, if_true]; omega
    all_goals simp only [countWqeState, a5, a6, a7, bq, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
theorem ini (d m : Nat) (h : d ≥ 1) : ValidNvmetRdma (initNvmetRdma d m) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := mi d 0
  exact ⟨h, a1, a2, a4.symm, a5.symm, a6.symm, a7.symm, by simp only [initNvmetRdma]; omega, fun w k => by rw [(a3 w k).2]; exact ⟨Nat.zero_le _, fun _ => rfl⟩⟩
theorem t1 (s : NvmetRdmaState) (i : Nat) (w : RdmaWqe) (e : getWqe i s.wqes = some w) (p : w.state = .free) : stepNvmetRdma s (.postRecv i) = ⟨s.rqDepth, s.maxInlineData, updateWqe i (fun x => { x with state := .postedRq, inlineLen := 0 }) s.wqes, s.freeCount - 1, s.postedCount + 1, s.execCount, s.respCount, s.completedCount, s.badCapsuleCount, s.rejectCount⟩ := by
  simp only [stepNvmetRdma, e, p]; rfl
theorem t2 (s : NvmetRdmaState) (i c : Nat) (w : RdmaWqe) (e : getWqe i s.wqes = some w) (p : w.state = .postedRq) (a : NVME_SQE_BYTES ≤ c) (b : c ≤ NVME_SQE_BYTES + s.maxInlineData) : stepNvmetRdma s (.recvCapsule i c) = ⟨s.rqDepth, s.maxInlineData, updateWqe i (fun x => { x with state := .executing, inlineLen := c - NVME_SQE_BYTES }) s.wqes, s.freeCount, s.postedCount - 1, s.execCount + 1, s.respCount, s.completedCount, s.badCapsuleCount, s.rejectCount⟩ := by
  have q : (decide (c < NVME_SQE_BYTES) || decide (c > NVME_SQE_BYTES + s.maxInlineData)) = false := by simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [stepNvmetRdma, e, p, q]; rfl
theorem t3 (s : NvmetRdmaState) (i : Nat) (w : RdmaWqe) (e : getWqe i s.wqes = some w) (p : w.state = .executing) : stepNvmetRdma s (.queueResp i) = ⟨s.rqDepth, s.maxInlineData, updateWqe i (fun x => { x with state := .responding, inlineLen := 0 }) s.wqes, s.freeCount, s.postedCount, s.execCount - 1, s.respCount + 1, s.completedCount, s.badCapsuleCount, s.rejectCount⟩ := by
  simp only [stepNvmetRdma, e, p]; rfl
theorem t4 (s : NvmetRdmaState) (i : Nat) (w : RdmaWqe) (e : getWqe i s.wqes = some w) (p : w.state = .responding) : stepNvmetRdma s (.sendDone i) = ⟨s.rqDepth, s.maxInlineData, updateWqe i (fun x => { x with state := .free, inlineLen := 0 }) s.wqes, s.freeCount + 1, s.postedCount, s.execCount, s.respCount - 1, s.completedCount + 1, s.badCapsuleCount, s.rejectCount⟩ := by
  simp only [stepNvmetRdma, e, p]; rfl
theorem cA (s : NvmetRdmaState) (w : RdmaWqe) (c : Nat) (h : ValidNvmetRdma s) (m : w ∈ s.wqes) (p : w.state = .postedRq) (a : c < NVME_SQE_BYTES ∨ c > NVME_SQE_BYTES + s.maxInlineData) : (stepNvmetRdma s (.recvCapsule w.wqeId c)).wqes = s.wqes ∧ (stepNvmetRdma s (.recvCapsule w.wqeId c)).postedCount = s.postedCount ∧ (stepNvmetRdma s (.recvCapsule w.wqeId c)).badCapsuleCount = s.badCapsuleCount + 1 := by
  have q : (decide (c < NVME_SQE_BYTES) || decide (c > NVME_SQE_BYTES + s.maxInlineData)) = true := by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact a
  simp only [stepNvmetRdma, mf _ h.2.2.1 w m, p, q]; exact ⟨rfl, rfl, rfl⟩
theorem cB (s : NvmetRdmaState) (w : RdmaWqe) (c : Nat) (h : ValidNvmetRdma s) (m : w ∈ s.wqes) (p : w.state = .postedRq) (a : NVME_SQE_BYTES ≤ c) (b : c ≤ NVME_SQE_BYTES + s.maxInlineData) : (stepNvmetRdma s (.recvCapsule w.wqeId c)).postedCount = s.postedCount - 1 ∧ (stepNvmetRdma s (.recvCapsule w.wqeId c)).execCount = s.execCount + 1 ∧ ∃ x ∈ (stepNvmetRdma s (.recvCapsule w.wqeId c)).wqes, x.wqeId = w.wqeId ∧ x.state = .executing ∧ x.inlineLen = c - NVME_SQE_BYTES ∧ x.inlineLen ≤ s.maxInlineData := by
  have e := mf _ h.2.2.1 w m; rw [t2 s _ c w e p a b]
  exact ⟨rfl, rfl, _, (ku _ _ _ w e h.2.2.1 (by rfl)).2.2.2.2.2.1, rfl, rfl, rfl, by (try dsimp only); omega⟩
theorem cC (s : NvmetRdmaState) (w : RdmaWqe) (c : Nat) (h : ValidNvmetRdma s) (m : w ∈ s.wqes) (p : w.state = .free) (a : NVME_SQE_BYTES ≤ c) (b : c ≤ NVME_SQE_BYTES + s.maxInlineData) : (runNvmetRdma s [.postRecv w.wqeId, .recvCapsule w.wqeId c, .queueResp w.wqeId, .sendDone w.wqeId]).freeCount = s.freeCount ∧ (runNvmetRdma s [.postRecv w.wqeId, .recvCapsule w.wqeId c, .queueResp w.wqeId, .sendDone w.wqeId]).completedCount = s.completedCount + 1 ∧ ∃ x ∈ (runNvmetRdma s [.postRecv w.wqeId, .recvCapsule w.wqeId c, .queueResp w.wqeId, .sendDone w.wqeId]).wqes, x.wqeId = w.wqeId ∧ x.state = .free ∧ x.inlineLen = 0 := by
  have e := mf _ h.2.2.1 w m; have k1 := ku w.wqeId (fun x => { x with state := .postedRq, inlineLen := 0 }) _ w e h.2.2.1 rfl
  have n1 := h.2.2.1; rw [← k1.2.1] at n1
  have k2 := ku w.wqeId (fun x => { x with state := .executing, inlineLen := c - NVME_SQE_BYTES }) _ _ k1.2.2.2.2.1 n1 rfl; have n2 := n1; rw [← k2.2.1] at n2
  have k3 := ku w.wqeId (fun x => { x with state := .responding, inlineLen := 0 }) _ _ k2.2.2.2.2.1 n2 rfl; have n3 := n2; rw [← k3.2.1] at n3
  have k4 := ku w.wqeId (fun x => { x with state := .free, inlineLen := 0 }) _ _ k3.2.2.2.2.1 n3 rfl
  have f : 1 ≤ s.freeCount := by
    have q := cl (I .free) _ w m; rw [← s1, ← h.2.2.2.1] at q; simp only [I, p, bq, decide_true, if_true] at q; exact q
  simp only [runNvmetRdma]; rw [t1 s _ w e p]
  rw [t2 ⟨s.rqDepth, s.maxInlineData, _, s.freeCount - 1, s.postedCount + 1, s.execCount, s.respCount, s.completedCount, s.badCapsuleCount, s.rejectCount⟩ _ c _ k1.2.2.2.2.1 rfl a b]; (try dsimp only)
  rw [t3 ⟨s.rqDepth, s.maxInlineData, _, s.freeCount - 1, s.postedCount + 1 - 1, s.execCount + 1, s.respCount, s.completedCount, s.badCapsuleCount, s.rejectCount⟩ _ _ k2.2.2.2.2.1 rfl]; (try dsimp only)
  rw [t4 ⟨s.rqDepth, s.maxInlineData, _, s.freeCount - 1, s.postedCount + 1 - 1, s.execCount + 1 - 1, s.respCount + 1, s.completedCount, s.badCapsuleCount, s.rejectCount⟩ _ _ k3.2.2.2.2.1 rfl]
  exact ⟨by (try dsimp only); omega, rfl, _, k4.2.2.2.2.2.1, rfl, rfl, rfl⟩
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint cn
--nohint ca
--nohint ku
--nohint mf
--nohint bq
--nohint I
--nohint s1
--nohint i4
--nohint cl
--nohint up
--nohint mi
--nohint ini
--nohint t1
--nohint t2
--nohint t3
--nohint t4
--nohint cA
--nohint cB
--nohint cC



theorem run_ok (ops : List RdmaOp) : ∀ s, ValidNvmetRdma s → ValidNvmetRdma (runNvmetRdma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a; exact run_ok _ _ (ini _ _ a)
  · rename_i h m p a; exact (cA _ _ _ h m p a).1
  · rename_i h m p a; exact (cA _ _ _ h m p a).2.1
  · rename_i h m p a; exact (cA _ _ _ h m p a).2.2
  · rename_i h m p a b; exact (cB _ _ _ h m p a b).1
  · rename_i h m p a b; exact (cB _ _ _ h m p a b).2.1
  · rename_i h m p a b; exact (cB _ _ _ h m p a b).2.2
  · rename_i h m p a b; exact (cC _ _ _ h m p a b).1
  · rename_i h m p a b; exact (cC _ _ _ h m p a b).2.1
  · rename_i h m p a b; exact (cC _ _ _ h m p a b).2.2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
