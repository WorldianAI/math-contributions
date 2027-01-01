/-
  AutoPrize (autoprize.org), problem linux-block-blk-throtl-hier-slice-fifo-fsm
  Accepted 2026-12-31, proof id 60182, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findGrp_mem (k : Nat) (l : List ThrotlGrp) (e : ThrotlGrp) (h : findGrp k l = some e) : e ∈ l ∧ e.gid = k := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem findGrp_none (k : Nat) (l : List ThrotlGrp) (h : findGrp k l = none) : ∀ e ∈ l, e.gid ≠ k := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem findGrp_isNone (k : Nat) (l : List ThrotlGrp) (h : (findGrp k l).isSome = false) : findGrp k l = none := by
  induction l <;> first | grind [findGrp, Option.isSome] | grind (splits := 20) [findGrp, Option.isSome, Option.isSome]
theorem updateGrp_mem (k : Nat) (fn : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (x : ThrotlGrp) (h : x ∈ updateGrp k fn l) : x ∈ l ∨ ∃ e, findGrp k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findGrp, updateGrp] | grind (splits := 20) [findGrp, updateGrp, Option.isSome]
theorem updateGrp_same (k : Nat) (fn : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (hf : ∀ e, (fn e).gid = e.gid) : findGrp k (updateGrp k fn l) = (findGrp k l).map fn := by
  induction l <;> first | grind [findGrp, updateGrp] | grind (splits := 20) [findGrp, updateGrp, Option.isSome]
theorem updateGrp_other (k j : Nat) (fn : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (hf : ∀ e, (fn e).gid = e.gid) (h : j ≠ k) : findGrp j (updateGrp k fn l) = findGrp j l := by
  induction l <;> first | grind [findGrp, updateGrp] | grind (splits := 20) [findGrp, updateGrp, Option.isSome]
theorem sumDispatched_updateGrp (k : Nat) (fn : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (e : ThrotlGrp) (h : findGrp k l = some e) : sumDispatched (updateGrp k fn l) + (e.dispSeqs.length) = sumDispatched l + ((fn e).dispSeqs.length) := by
  induction l <;> first | grind [findGrp, updateGrp, sumDispatched] | grind (splits := 20) [findGrp, updateGrp, sumDispatched, Option.isSome]
theorem sumDispatched_findGrp_le (k : Nat) (l : List ThrotlGrp) (e : ThrotlGrp) (h : findGrp k l = some e) : (e.dispSeqs.length) ≤ sumDispatched l := by
  induction l <;> first | grind [findGrp, sumDispatched] | grind (splits := 20) [findGrp, sumDispatched, Option.isSome]
theorem updateGrp_length (k : Nat) (fn : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) : (updateGrp k fn l).length = l.length := by
  induction l <;> first | grind [updateGrp] | grind (splits := 20) [updateGrp, Option.isSome]
theorem sumDispatched_append (l m : List ThrotlGrp) : sumDispatched (l ++ m) = sumDispatched l + sumDispatched m := by
  induction l <;> first | grind [sumDispatched] | grind (splits := 20) [sumDispatched, Option.isSome]
theorem findGrp_gs (gid : Nat) (l : List ThrotlGrp) (x : ThrotlGrp) (h : findGrp gid l = some x) : x ∈ l ∧ (x.gid == gid) := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem findGrp_gn (gid : Nat) (l : List ThrotlGrp) (h : findGrp gid l = none) : ∀ x ∈ l, ¬(x.gid == gid) := by
  induction l <;> first | grind [findGrp] | grind (splits := 20) [findGrp, Option.isSome]
theorem strictlyAsc_so (a : Nat) (l : List Nat) : strictlyAsc (a :: l) ↔ (∀ x ∈ l, a < x) ∧ strictlyAsc l := by
  induction l generalizing a <;> first | grind [strictlyAsc] | grind (splits := 20) [strictlyAsc, Option.isSome]
theorem strictlyAsc_st (a : Nat) (l : List Nat) (h : strictlyAsc (a :: l)) : strictlyAsc l := by
  induction l <;> first | grind [strictlyAsc] | grind (splits := 20) [strictlyAsc, Option.isSome]
theorem strictlyAsc_sa (b : Nat) (l : List Nat) (h : strictlyAsc l) (h2 : ∀ x ∈ l, x < b) : strictlyAsc (l ++ [b]) := by
  induction l <;> first | grind [strictlyAsc, strictlyAsc_so] | grind (splits := 20) [strictlyAsc, strictlyAsc_so, Option.isSome]
theorem sumDispatched_app_add  (l m : List ThrotlGrp) : sumDispatched  (l ++ m) = sumDispatched  l + sumDispatched  m := by
  induction l <;> first | grind [sumDispatched] | grind (splits := 20) [sumDispatched, Option.isSome]
theorem noDupGid_n_hh (l : List ThrotlGrp) : (noDupGid l) ↔ (l.map (·.gid)).Nodup := by
  induction l with
  | nil => simp [noDupGid]
  | cons a0 t ih => simp only [noDupGid, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupGid_ap_id (a : ThrotlGrp) (l : List ThrotlGrp) (h : noDupGid l) (h2 : ∀ x ∈ l, x.gid ≠ a.gid) : noDupGid (l ++ [a]) := by
  rw [noDupGid_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateGrp_gid_s_hh (gid : Nat) (f : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (hf_f : ∀ x, (f x).gid = x.gid) : ((updateGrp gid f l).map (·.gid)).Sublist (l.map (·.gid)) := by
  induction l with
  | nil => simp [updateGrp]
  | cons a0 t ih =>
    simp only [updateGrp, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupGid_updateGrp_id (gid : Nat) (f : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (hf_f : ∀ x, (f x).gid = x.gid) (h : noDupGid l) : noDupGid (updateGrp gid f l) := by
  rw [noDupGid_n_hh] at h ⊢; exact h.sublist (updateGrp_gid_s_hh gid f l hf_f)
theorem sumDispatched_findGrp_fle  (k0 : Nat) (l0 : List ThrotlGrp) (e0 : ThrotlGrp) (h : findGrp k0 l0 = some e0) : e0.dispSeqs.length ≤ sumDispatched l0 := by
  induction l0 with
  | nil => simp [findGrp] at h
  | cons a0 t0 ih =>
    simp only [findGrp] at h; split at h
    · cases h; simp only [sumDispatched]; omega
    · have := ih h; simp only [sumDispatched]; omega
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
theorem noDupGid_ThrotlGrp_gid_uq_hh (l : List ThrotlGrp) (hn : noDupGid l) (x y : ThrotlGrp) (hx : x ∈ l) (hy : y ∈ l) (e : x.gid = y.gid) : x = y := by
  rw [noDupGid_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateGrp_yw (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (x : ThrotlGrp) (h : x ∈ updateGrp gid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.gid = gid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateGrp] at h
  | cons a0 t ih => simp only [updateGrp] at h; grind
theorem updateGrp_yz_hh (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (h : ∀ y ∈ l, y.gid ≠ gid0) : updateGrp gid0 f0 l = l := by
  induction l with
  | nil => simp [updateGrp]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateGrp, *]
theorem updateGrp_gid_yk_hh (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (hf : ∀ y, (f0 y).gid = y.gid) (hn : (l.map (·.gid)).Nodup) (x : ThrotlGrp) (h : x ∈ updateGrp gid0 f0 l) : (x ∈ l ∧ x.gid ≠ gid0) ∨ ∃ y ∈ l, y.gid = gid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateGrp] at h
  | cons a0 t ih => have hz := updateGrp_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateGrp] at h; grind
theorem sumDispatched_updateGrp_ym_hh  (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (e : ThrotlGrp) (hn : (l.map (·.gid)).Nodup) (hm : e ∈ l) (hk : e.gid = gid0) : sumDispatched  (updateGrp gid0 f0 l) + sumDispatched  [e] = sumDispatched  l + sumDispatched  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateGrp_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateGrp, sumDispatched, w, hk]; try omega
    · have := i g; have c : ¬ (a0.gid = gid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateGrp, sumDispatched, c] at *; omega
theorem sumDispatched_updateGrp_noDupGid_yp_hh  (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (e : ThrotlGrp) (hn : noDupGid l) (hm : e ∈ l) (hk : e.gid = gid0) : sumDispatched  (updateGrp gid0 f0 l) + sumDispatched  [e] = sumDispatched  l + sumDispatched  [f0 e] := by
  rw [noDupGid_n_hh] at hn; exact sumDispatched_updateGrp_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumDispatched_updateGrp_noDupGid_yp_hh => sumDispatched  (updateGrp gid0 f0 l), e ∈ l
theorem updateGrp_findGrp_fs (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (hf : ∀ y, (f0 y).gid = y.gid) : findGrp gid0 (updateGrp gid0 f0 l) = (findGrp gid0 l).map f0 := by
  induction l with
  | nil => simp [updateGrp, findGrp]
  | cons a0 t ih => by_cases c : a0.gid = gid0 <;> simp [updateGrp, findGrp, c, hf, ih]
theorem updateGrp_findGrp_fo (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (j : Nat) (hf : ∀ y, (f0 y).gid = y.gid) (hj : j ≠ gid0) : findGrp j (updateGrp gid0 f0 l) = findGrp j l := by
  induction l with
  | nil => simp [updateGrp, findGrp]
  | cons a0 t ih => by_cases c : a0.gid = gid0 <;> by_cases c2 : a0.gid = j <;> first | (simp [updateGrp, findGrp, c, c2, hf, ih]; done) | (simp [updateGrp, findGrp, c, c2, hf, ih] <;> simp_all; done) | grind [updateGrp, findGrp]
theorem updateGrp_noDupGid_yi_hh (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (y : ThrotlGrp) (hn : noDupGid l) (h : y ∈ l) : (y ∈ updateGrp gid0 f0 l ∧ y.gid ≠ gid0) ∨ (f0 y ∈ updateGrp gid0 f0 l ∧ y.gid = gid0) := by
  rw [noDupGid_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateGrp_yz_hh gid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.gid = gid0
      · exact Or.inr ⟨by simp [updateGrp, c], c⟩
      · exact Or.inl ⟨by simp [updateGrp, c], c⟩
    · by_cases c : a0.gid = gid0
      · have e : y.gid ≠ gid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateGrp, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateGrp, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateGrp, c, q.1], q.2⟩
grind_pattern updateGrp_noDupGid_yi_hh => updateGrp gid0 f0 l, y ∈ l
theorem updateGrp_noDupGid_ye_hh (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (e x : ThrotlGrp) (hf : ∀ y, (f0 y).gid = y.gid) (hn : noDupGid l) (hm : e ∈ l) (hk : e.gid = gid0) (h : x ∈ updateGrp gid0 f0 l) : (x ∈ l ∧ x.gid ≠ gid0) ∨ x = f0 e := by
  have q := hn; rw [noDupGid_n_hh] at q
  rcases updateGrp_gid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupGid_ThrotlGrp_gid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateGrp_noDupGid_ye_hh => x ∈ updateGrp gid0 f0 l, e ∈ l
theorem updateGrp_noDupGid_yk (gid0 : Nat) (f0 : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (hf : ∀ y, (f0 y).gid = y.gid) (hn : noDupGid l) (x : ThrotlGrp) (h : x ∈ updateGrp gid0 f0 l) : (x ∈ l ∧ x.gid ≠ gid0) ∨ ∃ y ∈ l, y.gid = gid0 ∧ x = f0 y := by
  rw [noDupGid_n_hh] at hn; exact updateGrp_gid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findGrp_pk_hh (gid0 : Nat) (l : List ThrotlGrp) (e : ThrotlGrp) (h : findGrp gid0 l = some e) : e ∈ l ∧ (e.gid == gid0) := by
  induction l generalizing e with
  | nil => simp [findGrp] at h
  | cons a0 t ih => first | grind [findGrp] | (simp only [findGrp] at h; (repeat' split at h) <;> grind)
grind_pattern findGrp_pk_hh => findGrp gid0 l, some e
theorem findGrp_pk (gid0 : Nat) (l : List ThrotlGrp) (e : ThrotlGrp) (h : findGrp gid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findGrp] at h
  | cons a0 t ih => first | grind [findGrp] | (simp only [findGrp] at h; (repeat' split at h) <;> grind)
theorem sumDispatched_ml_hh  (l : List ThrotlGrp) (e : ThrotlGrp) (h : e ∈ l) : sumDispatched  [e] ≤ sumDispatched  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumDispatched]; omega
                    · have := ih g; simp only [sumDispatched] at *; omega
grind_pattern sumDispatched_ml_hh => sumDispatched  l, e ∈ l
theorem strictlyAsc_pw_hh (l : List Nat) : strictlyAsc l ↔ l.Pairwise (fun uu vv => uu < vv) := by
  induction l with
  | nil => simp [strictlyAsc]
  | cons a t ih => first | (simp only [strictlyAsc, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [strictlyAsc]
    | cons c u =>
      simp only [strictlyAsc] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem strictlyAsc_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : strictlyAsc l) : strictlyAsc m := by
  rw [strictlyAsc_pw_hh] at *; exact h2.sublist h
theorem strictlyAsc_tail_sq (l : List Nat) (h : strictlyAsc l) : strictlyAsc l.tail := strictlyAsc_sl_hh _ _ (List.tail_sublist _) h
theorem strictlyAsc_dropLast_sq (l : List Nat) (h : strictlyAsc l) : strictlyAsc l.dropLast := strictlyAsc_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem sa (l : List Nat) : strictlyAsc l ↔ l.Pairwise (fun a b => a < b) := by
  induction l with
  | nil => simp [strictlyAsc]
  | cons a t ih =>
    cases t with
    | nil => simp [strictlyAsc]
    | cons b r =>
      simp only [strictlyAsc]; rw [ih, List.pairwise_cons (l := b :: r)]; constructor
      · intro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, h2⟩; rcases List.mem_cons.1 hx with g | g
        · rw [g]; exact h1
        · exact Nat.lt_trans h1 ((List.pairwise_cons.1 h2).1 x g)
      · intro ⟨h1, h2⟩; exact ⟨h1 b (by simp), h2⟩
def ky (g : ThrotlGrp) : Nat × Option Nat × Nat := (g.gid, g.parentGid, g.depth)
theorem ng (l : List ThrotlGrp) : noDupGid l ↔ ((l.map ky).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [noDupGid]
  | cons a t ih =>
    simp only [noDupGid, List.map_cons, List.nodup_cons, ← ih]; refine and_congr_left (fun _ => ⟨fun h m => ?_, fun h x hx e => h ?_⟩)
    · obtain ⟨k, k1, k2⟩ := List.mem_map.1 m; obtain ⟨x, x1, x2⟩ := List.mem_map.1 k1; subst x2; exact h x x1 k2
    · exact List.mem_map.2 ⟨ky x, List.mem_map.2 ⟨x, hx, rfl⟩, e⟩
def GL (n : Nat) (g : ThrotlGrp) : Prop := 0 < g.bpsLimit ∧ 0 < g.iopsLimit ∧ 0 < g.sliceLen ∧ g.bytesDisp ≤ g.bpsLimit ∧ g.ioDisp ≤ g.iopsLimit ∧ strictlyAsc (g.dispSeqs ++ g.bioQueue.map (·.enqSeq)) ∧ (∀ seq, seq ∈ g.dispSeqs ++ g.bioQueue.map (·.enqSeq) → seq < n)
theorem gl (s : ThrotlState) (h : ValidThrotl s) : ∀ g ∈ s.groups, GL s.nextEnqSeq g := fun g m => by
  obtain ⟨a, b, c, d, e, _, _, f, i⟩ := h.2.2.1 g m; exact ⟨a, b, c, d, e, f, i⟩
def FV (l : List ThrotlGrp) (n : Nat) : Prop := noDupGid (l) ∧ (∃ r, r ∈ l ∧ r.gid = 0 ∧ r.parentGid = none ∧ r.depth = 0) ∧ (∀ g, g ∈ l → 0 < g.bpsLimit ∧ 0 < g.iopsLimit ∧ 0 < g.sliceLen ∧ g.bytesDisp ≤ g.bpsLimit ∧ g.ioDisp ≤ g.iopsLimit ∧ (g.gid = 0 → g.parentGid = none ∧ g.depth = 0) ∧ (g.gid ≠ 0 → ∃ pid p, g.parentGid = some pid ∧ p ∈ l ∧ p.gid = pid ∧ g.depth = p.depth + 1) ∧ strictlyAsc (g.dispSeqs ++ g.bioQueue.map (·.enqSeq)) ∧ (∀ seq, seq ∈ g.dispSeqs ++ g.bioQueue.map (·.enqSeq) → seq < n))
theorem bd (s : ThrotlState) (h : ValidThrotl s) (n : Nat) (G : ThrotlGrp → ThrotlGrp) (hk : ∀ g, ky (G g) = ky g) (hl : ∀ g ∈ s.groups, GL n (G g)) : FV (s.groups.map G) n := by
  have k1 : ∀ g, (G g).gid = g.gid := fun g => congrArg Prod.fst (hk g)
  have k2 : ∀ g, (G g).parentGid = g.parentGid := fun g => congrArg (fun x => x.2.1) (hk g)
  have k3 : ∀ g, (G g).depth = g.depth := fun g => congrArg (fun x => x.2.2) (hk g)
  refine ⟨(ng _).2 ?_, ?_, fun g m => ?_⟩
  · have e : (s.groups.map G).map ky = s.groups.map ky := by rw [List.map_map]; exact List.map_congr_left (fun x _ => hk x)
    rw [e]; exact (ng _).1 h.1
  · obtain ⟨r, r1, r2, r3, r4⟩ := h.2.1; exact ⟨G r, List.mem_map.2 ⟨r, r1, rfl⟩, (k1 r).trans r2, (k2 r).trans r3, (k3 r).trans r4⟩
  · obtain ⟨x, x1, x2⟩ := List.mem_map.1 m; subst x2; obtain ⟨a, b, c, d, e, f, i⟩ := hl x x1; obtain ⟨_, _, _, _, _, u, v, _⟩ := h.2.2.1 x x1
    refine ⟨a, b, c, d, e, ?_, ?_, f, i⟩ <;> rw [k1, k2, k3]
    · exact u
    · intro z; obtain ⟨pid, p, p1, p2, p3, p4⟩ := v z; exact ⟨pid, G p, p1, List.mem_map.2 ⟨p, p2, rfl⟩, (k1 p).trans p3, by rw [k3]; exact p4⟩
def ug (k : Nat) (f : ThrotlGrp → ThrotlGrp) (g : ThrotlGrp) : ThrotlGrp := if g.gid = k then f g else g
theorem um (k : Nat) (f : ThrotlGrp → ThrotlGrp) (l : List ThrotlGrp) (h : noDupGid l) : updateGrp k f l = l.map (ug k f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [updateGrp, List.map_cons]; by_cases c : a.gid = k
    · rw [if_pos (by simpa using c), show ug k f a = f a from if_pos c]; congr 1
      have : t.map (ug k f) = t.map id := List.map_congr_left (fun x hx => if_neg (fun e => h.1 x hx (e.trans c.symm)))
      rw [this, List.map_id]
    · rw [if_neg (by simpa using c), show ug k f a = a from if_neg c, ih h.2]
theorem fm (k : Nat) (l : List ThrotlGrp) (p : ThrotlGrp) (h : findGrp k l = some p) : p ∈ l ∧ p.gid = k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findGrp] at h; split at h
    · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem fu (l : List ThrotlGrp) (h : noDupGid l) (x : ThrotlGrp) (hx : x ∈ l) : findGrp x.gid l = some x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [findGrp]; rcases List.mem_cons.1 hx with g | g
    · rw [g, if_pos (by simp)]
    · rw [if_neg (by simpa using fun e => h.1 x g (Eq.symm e))]; exact ih h.2 g
theorem sm (G : ThrotlGrp → ThrotlGrp) (hG : ∀ g, (G g).dispSeqs.length = g.dispSeqs.length) (l : List ThrotlGrp) : sumDispatched (l.map G) = sumDispatched l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumDispatched, hG, ih]
theorem su (k : Nat) (f : ThrotlGrp → ThrotlGrp) (hf : ∀ g, (f g).dispSeqs.length = g.dispSeqs.length + 1) (l : List ThrotlGrp) : ∀ g, findGrp k l = some g → sumDispatched (updateGrp k f l) = sumDispatched l + 1 := by
  induction l with
  | nil => intro g h; cases h
  | cons a t ih =>
    intro g h; simp only [findGrp] at h; simp only [updateGrp]; split at h
    · rename_i c; rw [if_pos c]; simp only [sumDispatched, hf]; omega
    · rename_i c; rw [if_neg c]; simp only [sumDispatched, ih g h]; omega
def eq' (b : BioReq) (g : ThrotlGrp) : ThrotlGrp := { g with bioQueue := g.bioQueue ++ [b] }
def dq (q : Nat) (r : List BioReq) (x : ThrotlGrp) : ThrotlGrp := { x with bioQueue := r, dispSeqs := x.dispSeqs ++ [q] }
def ch (c : List Nat) (b : Nat) (g : ThrotlGrp) : ThrotlGrp := if c.contains g.gid then { g with bytesDisp := g.bytesDisp + b, ioDisp := g.ioDisp + 1 } else g
def rp (n : Nat) (g : ThrotlGrp) : ThrotlGrp := if g.sliceStart + g.sliceLen ≤ n then { g with bytesDisp := 0, ioDisp := 0, sliceStart := n } else g
theorem ku (k : Nat) (f : ThrotlGrp → ThrotlGrp) (hf : ∀ g, ky (f g) = ky g) (g : ThrotlGrp) : ky (ug k f g) = ky g := by unfold ug; split; exact hf g; rfl
theorem kc (c : List Nat) (b : Nat) (g : ThrotlGrp) : ky (ch c b g) = ky g := by unfold ch; split <;> rfl
theorem kr (n : Nat) (g : ThrotlGrp) : ky (rp n g) = ky g := by unfold rp; split <;> rfl
theorem gm (n m : Nat) (hn : n ≤ m) (g : ThrotlGrp) (h : GL n g) : GL m g := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun q hq => Nat.lt_of_lt_of_le (h.2.2.2.2.2.2 q hq) hn⟩
theorem enq (s : ThrotlState) (h : ValidThrotl s) (k i b : Nat) : FV (s.groups.map (ug k (eq' ⟨i, b, s.nextEnqSeq⟩))) (s.nextEnqSeq + 1) := bd s h (s.nextEnqSeq + 1) (ug k (eq' ⟨i, b, s.nextEnqSeq⟩)) (ku _ _ (fun _ => rfl)) (fun g m => by
  have a := gl s h g m; unfold ug; split
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
    have e : (eq' ⟨i, b, s.nextEnqSeq⟩ g).dispSeqs ++ (eq' ⟨i, b, s.nextEnqSeq⟩ g).bioQueue.map (·.enqSeq) = (g.dispSeqs ++ g.bioQueue.map (·.enqSeq)) ++ [s.nextEnqSeq] := by simp [eq']
    refine ⟨a1, a2, a3, a4, a5, ?_, ?_⟩ <;> rw [e]
    · rw [sa] at a6 ⊢; exact List.pairwise_append.2 ⟨a6, List.pairwise_singleton _ _, fun x hx y hy => by rw [List.mem_singleton.1 hy]; exact a7 x hx⟩
    · intro q hq; rcases List.mem_append.1 hq with z | z
      · exact Nat.lt_succ_of_lt (a7 q z)
      · rw [List.mem_singleton.1 z]; exact Nat.lt_succ_self _
  · exact gm _ _ (Nat.le_succ _) g a)
theorem dis (s : ThrotlState) (h : ValidThrotl s) (k : Nat) (g : ThrotlGrp) (b : BioReq) (r : List BioReq) (e : findGrp k s.groups = some g) (e2 : g.bioQueue = b :: r) (c : List Nat) (p : pathHasBudget s.groups c b.bytes = true) : FV (s.groups.map (fun x => ch c b.bytes (ug k (dq b.enqSeq r) x))) s.nextEnqSeq := bd s h s.nextEnqSeq (fun x => ch c b.bytes (ug k (dq b.enqSeq r) x)) (fun x => (kc _ _ _).trans (ku k (dq b.enqSeq r) (fun _ => rfl) x)) (fun x m => by
  have a := gl s h x m
  have a' : GL s.nextEnqSeq (ug k (dq b.enqSeq r) x) ∧ (ug k (dq b.enqSeq r) x).gid = x.gid ∧ (ug k (dq b.enqSeq r) x).bytesDisp = x.bytesDisp ∧ (ug k (dq b.enqSeq r) x).ioDisp = x.ioDisp ∧ (ug k (dq b.enqSeq r) x).bpsLimit = x.bpsLimit ∧ (ug k (dq b.enqSeq r) x).iopsLimit = x.iopsLimit := by
    unfold ug; split
    · rename_i z; have w := fu _ h.1 x m; rw [z, e] at w; cases w; obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
      have q : (dq b.enqSeq r g).dispSeqs ++ (dq b.enqSeq r g).bioQueue.map (·.enqSeq) = g.dispSeqs ++ g.bioQueue.map (·.enqSeq) := by simp [dq, e2]
      exact ⟨⟨a1, a2, a3, a4, a5, by rw [q]; exact a6, by rw [q]; exact a7⟩, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨a, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, t1, t2, t3, t4, t5⟩ := a'
  show GL _ (ch c b.bytes (ug k (dq b.enqSeq r) x)); generalize ug k (dq b.enqSeq r) x = y at *; unfold ch; split
  · rename_i z; simp only [pathHasBudget, Bool.and_eq_true, List.all_eq_true] at p; have w := p.2 y.gid (by simpa using z); rw [t1, fu _ h.1 x m] at w; simp only [Bool.and_eq_true, decide_eq_true_eq] at w
    exact ⟨b1, b2, b3, by dsimp only; omega, by dsimp only; omega, b6, b7⟩
  · exact ⟨b1, b2, b3, b4, b5, b6, b7⟩)
theorem adv (s : ThrotlState) (h : ValidThrotl s) (n : Nat) : FV (s.groups.map (rp n)) s.nextEnqSeq := bd s h s.nextEnqSeq (rp n) (kr n) (fun g m => by
  have a := gl s h g m; unfold rp; split
  · exact ⟨a.1, a.2.1, a.2.2.1, Nat.zero_le _, Nat.zero_le _, a.2.2.2.2.2⟩
  · exact a)
theorem lc (c : List Nat) (b : Nat) (g : ThrotlGrp) : (ch c b g).dispSeqs.length = g.dispSeqs.length := by unfold ch; split <;> rfl
theorem dg (s : ThrotlState) (h : ValidThrotl s) (k q b : Nat) (r : List BioReq) (c : List Nat) : chargeChain c b (updateGrp k (dq q r) s.groups) = s.groups.map (fun x => ch c b (ug k (dq q r) x)) := by
  rw [um _ _ _ h.1]; show List.map (ch c b) _ = _; rw [List.map_map]; rfl
theorem fg (G : ThrotlGrp → ThrotlGrp) (hG : ∀ g, ky (G g) = ky g) (k : Nat) (l : List ThrotlGrp) : findGrp k (l.map G) = (findGrp k l).map G := by
  induction l with
  | nil => rfl
  | cons a t ih => have e : (G a).gid = a.gid := congrArg Prod.fst (hG a)
                   simp only [List.map_cons, findGrp, e, ih]; split <;> rfl
--nohint sa
--nohint ky
--nohint ng
--nohint GL
--nohint gl
--nohint bd
--nohint ug
--nohint um
--nohint fm
--nohint fu
--nohint sm
--nohint su
--nohint eq
--nohint dq
--nohint ch
--nohint rp
--nohint ku
--nohint kc
--nohint kr
--nohint gm
--nohint enq
--nohint dis
--nohint adv
--nohint lc
--nohint dg
--nohint fg

set_option maxHeartbeats 0 in
theorem step_ok (s : ThrotlState) (op : ThrotlOp) (h : ValidThrotl s) : ValidThrotl (stepThrotl s op) := by
  have hv0 := h
  simp only [ValidThrotl] at h
  cases op <;> (try simp only [stepThrotl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidThrotl]); (repeat' apply And.intro)))
  · grind [findGrp, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_gs, findGrp_gn, findGrp_pk]
  · grind [findGrp, noDupGid, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_gs, findGrp_gn, noDupGid_ap_id, findGrp_pk]
  · grind [findGrp, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_gs, findGrp_gn, findGrp_pk]
  · grind [findGrp, strictlyAsc, findGrp_mem, findGrp_none, findGrp_isNone, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]
  · grind [findGrp, sumDispatched, findGrp_mem, findGrp_none, findGrp_isNone, sumDispatched_findGrp_le, sumDispatched_append, findGrp_gs, findGrp_gn, sumDispatched_app_add, sumDispatched_findGrp_fle, findGrp_pk]
  · grind [findGrp, updateGrp, noDupGid, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_length, findGrp_gs, findGrp_gn, noDupGid_ap_id, noDupGid_updateGrp_id, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk]
  · grind [findGrp, updateGrp, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, updateGrp_length, findGrp_gs, findGrp_gn, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, findGrp_pk]
  · rename_i k i b _; have q := (enq s h k i b).2.2; rw [← um _ _ _ h.1] at q; exact q
  · rename_i k i b _; have q := sm (ug k (eq' ⟨i, b, s.nextEnqSeq⟩)) (fun g => by unfold ug; split <;> rfl) s.groups; rw [← um _ _ _ h.1] at q; exact h.2.2.2.trans q.symm
  · rename_i k _ g e _ b r e2 p; have q := (dis s h k g b r e e2 _ p).1; rw [← dg s h] at q; exact q
  · rename_i k _ g e _ b r e2 p; have q := (dis s h k g b r e e2 _ p).2.1; rw [← dg s h] at q; exact q
  · rename_i k _ g e _ b r e2 p; have q := (dis s h k g b r e e2 _ p).2.2; rw [← dg s h] at q; exact q
  · rename_i k _ g e _ b r e2 p; have q := sm (ch (ancestorChain s.groups (s.groups.length + 1) k) b.bytes) (lc _ _) (updateGrp k (dq b.enqSeq r) s.groups)
    have q2 := su k (dq b.enqSeq r) (fun g => by simp [dq]) s.groups g e; exact (congrArg (· + 1) h.2.2.2).trans (q2.symm.trans q.symm)
  · exact (adv s h _).1
  · (simp_all [Option.isSome] <;> grind [])
  · exact (adv s h _).2.2
  · rename_i dt _; exact h.2.2.2.trans (sm (rp (s.nowTick + dt)) (fun g => by unfold rp; split <;> rfl) s.groups).symm
theorem run_ok (ops : List ThrotlOp) : ∀ s, ValidThrotl s → ValidThrotl (runThrotl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidThrotl (initThrotl ) := by
  first | (simp [ValidThrotl, initThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]; done) | grind [ValidThrotl, initThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq] | (simp [ValidThrotl, initThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]; omega)
theorem reach_ok  (ops : List ThrotlOp) : ValidThrotl (runThrotl (initThrotl ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runThrotl (initThrotl ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidThrotl, initThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]; done) | grind [ValidThrotl, initThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq] | (simp [ValidThrotl, initThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]; omega))
  · grind [ValidThrotl, stepThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]
  · grind [ValidThrotl, stepThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]
  · grind [ValidThrotl, stepThrotl, findGrp, updateGrp, noDupGid, strictlyAsc, sumDispatched, ancestorChain, pathHasBudget, chargeChain, findGrp_mem, findGrp_none, findGrp_isNone, updateGrp_mem, updateGrp_same, updateGrp_other, sumDispatched_updateGrp, sumDispatched_findGrp_le, updateGrp_length, sumDispatched_append, findGrp_gs, findGrp_gn, strictlyAsc_so, strictlyAsc_st, strictlyAsc_sa, sumDispatched_app_add, noDupGid_ap_id, noDupGid_updateGrp_id, sumDispatched_findGrp_fle, updateGrp_yw, updateGrp_findGrp_fs, updateGrp_findGrp_fo, updateGrp_noDupGid_yk, findGrp_pk, strictlyAsc_tail_sq, strictlyAsc_dropLast_sq]
  · rename_i s dt g h d m c; have e : (stepThrotl s (.advanceSlice dt)).groups = s.groups.map (rp (s.nowTick + dt)) := by
      simp only [stepThrotl]; rw [if_neg (by simp; omega)]; rfl
    rw [e, fg _ (kr _), fu _ h.1 g m]; refine ⟨_, rfl, ?_⟩; unfold rp; rw [if_pos c]; exact ⟨rfl, rfl, rfl⟩
  · rename_i ops g m; have q := ((reach_ok ops).2.2.1 g m).2.2.2.2.2.2.2.1; rw [sa] at q ⊢; exact (List.pairwise_append.1 q).1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
