/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-kvm-vgic-prio-eoi-fsm
  Accepted 2026-12-31, proof id 60147, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findIrq_mem (k : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq k l = some e) : e ∈ l ∧ e.intid = k := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_none (k : Nat) (l : List IrqDesc) (h : findIrq k l = none) : ∀ e ∈ l, e.intid ≠ k := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_isNone (k : Nat) (l : List IrqDesc) (h : (findIrq k l).isSome = false) : findIrq k l = none := by
  induction l <;> first | grind [findIrq, Option.isSome] | grind (splits := 20) [findIrq, Option.isSome, Option.isSome]
theorem updateIrq_mem (k : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) (x : IrqDesc) (h : x ∈ updateIrq k fn l) : x ∈ l ∨ ∃ e, findIrq k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findIrq, updateIrq] | grind (splits := 20) [findIrq, updateIrq, Option.isSome]
theorem updateIrq_same (k : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ e, (fn e).intid = e.intid) : findIrq k (updateIrq k fn l) = (findIrq k l).map fn := by
  induction l <;> first | grind [findIrq, updateIrq] | grind (splits := 20) [findIrq, updateIrq, Option.isSome]
theorem updateIrq_other (k j : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ e, (fn e).intid = e.intid) (h : j ≠ k) : findIrq j (updateIrq k fn l) = findIrq j l := by
  induction l <;> first | grind [findIrq, updateIrq] | grind (splits := 20) [findIrq, updateIrq, Option.isSome]
theorem updateIrq_length (k : Nat) (fn : IrqDesc → IrqDesc) (l : List IrqDesc) : (updateIrq k fn l).length = l.length := by
  induction l <;> first | grind [updateIrq] | grind (splits := 20) [updateIrq, Option.isSome]
theorem findIrq_gs (id : Nat) (l : List IrqDesc) (x : IrqDesc) (h : findIrq id l = some x) : x ∈ l ∧ (x.intid == id) := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem findIrq_gn (id : Nat) (l : List IrqDesc) (h : findIrq id l = none) : ∀ x ∈ l, ¬(x.intid == id) := by
  induction l <;> first | grind [findIrq] | grind (splits := 20) [findIrq, Option.isSome]
theorem noDupIrqs_n_hh (l : List IrqDesc) : (noDupIrqs l) ↔ (l.map (·.intid)).Nodup := by
  induction l with
  | nil => simp [noDupIrqs]
  | cons a0 t ih => simp only [noDupIrqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupIrqs_ap_id (a : IrqDesc) (l : List IrqDesc) (h : noDupIrqs l) (h2 : ∀ x ∈ l, x.intid ≠ a.intid) : noDupIrqs (l ++ [a]) := by
  rw [noDupIrqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateIrq_intid_s_hh (id : Nat) (f : IrqDesc → IrqDesc) (l : List IrqDesc) (hf_f : ∀ x, (f x).intid = x.intid) : ((updateIrq id f l).map (·.intid)).Sublist (l.map (·.intid)) := by
  induction l with
  | nil => simp [updateIrq]
  | cons a0 t ih =>
    simp only [updateIrq, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupIrqs_updateIrq_id (id : Nat) (f : IrqDesc → IrqDesc) (l : List IrqDesc) (hf_f : ∀ x, (f x).intid = x.intid) (h : noDupIrqs l) : noDupIrqs (updateIrq id f l) := by
  rw [noDupIrqs_n_hh] at h ⊢; exact h.sublist (updateIrq_intid_s_hh id f l hf_f)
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
theorem noDupIrqs_IrqDesc_intid_uq_hh (l : List IrqDesc) (hn : noDupIrqs l) (x y : IrqDesc) (hx : x ∈ l) (hy : y ∈ l) (e : x.intid = y.intid) : x = y := by
  rw [noDupIrqs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateIrq_yw (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (x : IrqDesc) (h : x ∈ updateIrq id0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.intid = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateIrq] at h
  | cons a0 t ih => simp only [updateIrq] at h; grind
theorem updateIrq_yz_hh (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (h : ∀ y ∈ l, y.intid ≠ id0) : updateIrq id0 f0 l = l := by
  induction l with
  | nil => simp [updateIrq]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateIrq, *]
theorem updateIrq_intid_yk_hh (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ y, (f0 y).intid = y.intid) (hn : (l.map (·.intid)).Nodup) (x : IrqDesc) (h : x ∈ updateIrq id0 f0 l) : (x ∈ l ∧ x.intid ≠ id0) ∨ ∃ y ∈ l, y.intid = id0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateIrq] at h
  | cons a0 t ih => have hz := updateIrq_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateIrq] at h; grind
theorem updateIrq_findIrq_fs (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ y, (f0 y).intid = y.intid) : findIrq id0 (updateIrq id0 f0 l) = (findIrq id0 l).map f0 := by
  induction l with
  | nil => simp [updateIrq, findIrq]
  | cons a0 t ih => by_cases c : a0.intid = id0 <;> simp [updateIrq, findIrq, c, hf, ih]
theorem updateIrq_findIrq_fo (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (j : Nat) (hf : ∀ y, (f0 y).intid = y.intid) (hj : j ≠ id0) : findIrq j (updateIrq id0 f0 l) = findIrq j l := by
  induction l with
  | nil => simp [updateIrq, findIrq]
  | cons a0 t ih => by_cases c : a0.intid = id0 <;> by_cases c2 : a0.intid = j <;> first | (simp [updateIrq, findIrq, c, c2, hf, ih]; done) | (simp [updateIrq, findIrq, c, c2, hf, ih] <;> simp_all; done) | grind [updateIrq, findIrq]
theorem updateIrq_noDupIrqs_yi_hh (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (y : IrqDesc) (hn : noDupIrqs l) (h : y ∈ l) : (y ∈ updateIrq id0 f0 l ∧ y.intid ≠ id0) ∨ (f0 y ∈ updateIrq id0 f0 l ∧ y.intid = id0) := by
  rw [noDupIrqs_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateIrq_yz_hh id0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.intid = id0
      · exact Or.inr ⟨by simp [updateIrq, c], c⟩
      · exact Or.inl ⟨by simp [updateIrq, c], c⟩
    · by_cases c : a0.intid = id0
      · have e : y.intid ≠ id0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateIrq, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateIrq, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateIrq, c, q.1], q.2⟩
grind_pattern updateIrq_noDupIrqs_yi_hh => updateIrq id0 f0 l, y ∈ l
theorem updateIrq_noDupIrqs_ye_hh (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (e x : IrqDesc) (hf : ∀ y, (f0 y).intid = y.intid) (hn : noDupIrqs l) (hm : e ∈ l) (hk : e.intid = id0) (h : x ∈ updateIrq id0 f0 l) : (x ∈ l ∧ x.intid ≠ id0) ∨ x = f0 e := by
  have q := hn; rw [noDupIrqs_n_hh] at q
  rcases updateIrq_intid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupIrqs_IrqDesc_intid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateIrq_noDupIrqs_ye_hh => x ∈ updateIrq id0 f0 l, e ∈ l
theorem updateIrq_noDupIrqs_yk (id0 : Nat) (f0 : IrqDesc → IrqDesc) (l : List IrqDesc) (hf : ∀ y, (f0 y).intid = y.intid) (hn : noDupIrqs l) (x : IrqDesc) (h : x ∈ updateIrq id0 f0 l) : (x ∈ l ∧ x.intid ≠ id0) ∨ ∃ y ∈ l, y.intid = id0 ∧ x = f0 y := by
  rw [noDupIrqs_n_hh] at hn; exact updateIrq_intid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findIrq_pk_hh (id0 : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq id0 l = some e) : e ∈ l ∧ (e.intid == id0) := by
  induction l generalizing e with
  | nil => simp [findIrq] at h
  | cons a0 t ih => first | grind [findIrq] | (simp only [findIrq] at h; (repeat' split at h) <;> grind)
grind_pattern findIrq_pk_hh => findIrq id0 l, some e
theorem findIrq_pk (id0 : Nat) (l : List IrqDesc) (e : IrqDesc) (h : findIrq id0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findIrq] at h
  | cons a0 t ih => first | grind [findIrq] | (simp only [findIrq] at h; (repeat' split at h) <;> grind)
theorem noDupIrqs_pw_hh (l : List IrqDesc) : noDupIrqs l ↔ l.Pairwise (fun uu vv => vv.intid ≠ uu.intid) := by
  induction l with
  | nil => simp [noDupIrqs]
  | cons a t ih => first | (simp only [noDupIrqs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [noDupIrqs]
    | cons c u =>
      simp only [noDupIrqs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem noDupIrqs_sl_hh (l m : List IrqDesc) (h : m.Sublist l) (h2 : noDupIrqs l) : noDupIrqs m := by
  rw [noDupIrqs_pw_hh] at *; exact h2.sublist h
theorem noDupIrqs_tail_sq (l : List IrqDesc) (h : noDupIrqs l) : noDupIrqs l.tail := noDupIrqs_sl_hh _ _ (List.tail_sublist _) h
theorem noDupIrqs_dropLast_sq (l : List IrqDesc) (h : noDupIrqs l) : noDupIrqs l.dropLast := noDupIrqs_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem up (k : Nat) (f : IrqDesc → IrqDesc) (l : List IrqDesc) (x : IrqDesc) (h : x ∈ l) : x ∈ updateIrq k f l ∨ (f x ∈ updateIrq k f l ∧ x.intid = k) := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [updateIrq]; split
                   · rename_i c; rcases List.mem_cons.1 h with g | g
                     · rw [g]; exact Or.inr ⟨by simp, by simpa using c⟩
                     · exact Or.inl (List.mem_cons_of_mem _ g)
                   · rcases List.mem_cons.1 h with g | g
                     · rw [g]; exact Or.inl (by simp)
                     · exact (ih g).imp (List.mem_cons_of_mem _) (fun q => ⟨List.mem_cons_of_mem _ q.1, q.2⟩)
theorem fi (k : Nat) (l : List IrqDesc) (v : IrqDesc) (h : findIrq k l = some v) : v ∈ l ∧ v.intid = k := by
  induction l with
  | nil => simp [findIrq] at h
  | cons a t ih => simp only [findIrq] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem fm (k : Nat) (f : IrqDesc → IrqDesc) (l : List IrqDesc) (v : IrqDesc) (h : findIrq k l = some v) : f v ∈ updateIrq k f l := by
  induction l with
  | nil => simp [findIrq] at h
  | cons a t ih => simp only [findIrq] at h; simp only [updateIrq]; split at h
                   · rename_i c; cases h; rw [if_pos c]; simp
                   · rename_i c; rw [if_neg c]; exact List.mem_cons_of_mem _ (ih h)
theorem uq (l : List IrqDesc) (d : noDupIrqs l) (x y : IrqDesc) (hx : x ∈ l) (hy : y ∈ l) (e : x.intid = y.intid) : x = y := by
  induction l with
  | nil => cases hx
  | cons a t ih => rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with g' | g'
                   · rw [g, g']
                   · rw [g] at e; exact absurd e.symm (d.1 y g')
                   · rw [g'] at e; exact absurd e (d.1 x g)
                   · exact ih d.2 g g'
theorem gen (s : VgicState) (h : ValidVgic s) (k : Nat) (f : IrqDesc → IrqDesc) (v : IrqDesc) (e : findIrq k s.irqs = some v) (hf : ∀ x, (f x).intid = x.intid ∧ (f x).prio = x.prio) (ha : isActiveState v.state = true → isActiveState (f v).state = true) : ∀ a : Nat × Nat, a ∈ s.activeStack → a.2 < 256 ∧ ∃ q, q ∈ updateIrq k f s.irqs ∧ q.intid = a.1 ∧ q.prio = a.2 ∧ isActiveState q.state = true := by
  intro a m; obtain ⟨h1, q, q1, q2, q3, q4⟩ := h.2.2.2.2.1 a m; refine ⟨h1, ?_⟩
  rcases up k f _ q q1 with g | ⟨g, g2⟩
  · exact ⟨q, g, q2, q3, q4⟩
  · have z := uq _ h.2.1 q v q1 (fi _ _ _ e).1 (g2.trans (fi _ _ _ e).2.symm); refine ⟨f q, g, (hf q).1.trans q2, (hf q).2.trans q3, ?_⟩; rw [z] at q4 ⊢; exact ha q4
theorem sc (a : Nat × Nat) (l : List (Nat × Nat)) (h : strictAscPrio (a :: l)) : strictAscPrio l ∧ ∀ b ∈ l, a.2 < b.2 := by
  induction l generalizing a with
  | nil => exact ⟨trivial, fun b hb => by cases hb⟩
  | cons c t ih => obtain ⟨a1, a2⟩ := a; obtain ⟨c1, c2⟩ := c; refine ⟨h.2, fun b hb => ?_⟩; rcases List.mem_cons.1 hb with g | g
                   · rw [g]; exact h.1
                   · exact Nat.lt_trans h.1 ((ih _ h.2).2 b g)
theorem geo (s : VgicState) (h : ValidVgic s) (k i p : Nat) (r : List (Nat × Nat)) (f : IrqDesc → IrqDesc) (e : s.activeStack = (i, p) :: r) (ik : i = k) : ∀ a : Nat × Nat, a ∈ r → a.2 < 256 ∧ ∃ q, q ∈ updateIrq k f s.irqs ∧ q.intid = a.1 ∧ q.prio = a.2 ∧ isActiveState q.state = true := by
  intro a m; have h5 := h.2.2.2.2.1; have h4 := h.2.2.2.1; rw [e] at h5 h4; obtain ⟨h1, q, q1, q2, q3, q4⟩ := h5 a (List.mem_cons_of_mem _ m); refine ⟨h1, ?_⟩
  rcases up k f _ q q1 with g | ⟨g, g2⟩
  · exact ⟨q, g, q2, q3, q4⟩
  · obtain ⟨_, y, y1, y2, y3, _⟩ := h5 (i, p) (by simp); have z := uq _ h.2.1 q y q1 y1 (g2.trans (ik.symm.trans y2.symm))
    have w := (sc _ _ h4).2 a m; rw [z] at q3; dsimp only at y3 w; omega
--nohint up
--nohint fi
--nohint fm
--nohint uq
--nohint gen
--nohint sc
--nohint geo

set_option maxHeartbeats 0 in
theorem step_ok (s : VgicState) (op : VgicOp) (h : ValidVgic s) : ValidVgic (stepVgic s op) := by
  have hv0 := h
  simp only [ValidVgic] at h
  cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidVgic]); (repeat' apply And.intro)))
  · omega
  · grind [noDupIrqs, noDupIrqs_ap_id, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind []
  · grind [strictAscPrio]
  · grind [isActiveState]
  · grind [isActiveState]
  · omega
  · omega
  · grind [noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [strictAscPrio, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · have e := (by assumption : findIrq _ _ = some _); refine gen s h _ _ _ e ?_ ?_
    · exact fun _ => ⟨rfl, rfl⟩
    · exact id
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · omega
  · omega
  · grind [noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [strictAscPrio, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · have e := (by assumption : findIrq _ _ = some _); have z := (by assumption : _ = IrqState.inactive); refine gen s h _ _ _ e ?_ ?_
    · exact fun _ => ⟨rfl, rfl⟩
    · intro w; rw [z] at w; cases w
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · omega
  · omega
  · grind [noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [strictAscPrio, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · have e := (by assumption : findIrq _ _ = some _); refine gen s h _ _ _ e ?_ ?_
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun _ => rfl
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · omega
  · omega
  · grind [noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [strictAscPrio, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · have e := (by assumption : findIrq _ _ = some _); refine gen s h _ _ _ e ?_ ?_
    · exact fun _ => ⟨rfl, rfl⟩
    · exact id
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · omega
  · omega
  · grind [runningPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [runningPrio, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; have q := h.2.2.2.1; cases z : s.activeStack with
    | nil => trivial
    | cons a t => rw [z] at c q; exact ⟨c.2, q⟩
  · have e := (by assumption : findIrq _ _ = some _); intro a m; rcases List.mem_cons.1 m with g | g
    · rw [g]; exact ⟨h.2.2.1 _ (fi _ _ _ e).1, _, fm _ _ _ _ e, rfl, rfl, rfl⟩
    · have z := gen s h _ (fun d => { d with state := .active }) _ e (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) a g; exact z
  · grind [isActiveState, runningPrio, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [runningPrio, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · omega
  · grind [isActiveState, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · have e := (by assumption : s.activeStack = _ :: _); have q := h.2.2.2.1; rw [e] at q; exact (sc _ _ q).1
  · have e := (by assumption : s.activeStack = _ :: _); have c := (by assumption : (_ && isActiveState _) = true); simp only [Bool.and_eq_true, beq_iff_eq] at c; exact geo s h _ _ _ _ _ e c.1
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [isActiveState, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
  · omega
  · grind [isActiveState, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · have e := (by assumption : s.activeStack = _ :: _); have q := h.2.2.2.1; rw [e] at q; exact (sc _ _ q).1
  · have e := (by assumption : s.activeStack = _ :: _); have c := (by assumption : (_ && isActiveState _) = true); simp only [Bool.and_eq_true, beq_iff_eq] at c; exact geo s h _ _ _ _ _ e c.1
  · grind [isActiveState, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, findIrq_pk]
  · grind [isActiveState, findIrq, findIrq_mem, findIrq_none, findIrq_isNone, findIrq_gs, findIrq_gn, findIrq_pk]
theorem run_ok (ops : List VgicOp) : ∀ s, ValidVgic s → ValidVgic (runVgic s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidVgic (initVgic ) := by
  first | (simp [ValidVgic, initVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]; done) | grind [ValidVgic, initVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq] | (simp [ValidVgic, initVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]; omega)
theorem reach_ok  (ops : List VgicOp) : ValidVgic (runVgic (initVgic ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runVgic (initVgic ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVgic, initVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]; done) | grind [ValidVgic, initVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq] | (simp [ValidVgic, initVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | rfl | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | rfl | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | rfl | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVgic]) <;> (repeat' split) <;> first | rfl | grind [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]))
  · grind [ValidVgic, stepVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · grind [ValidVgic, stepVgic, isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]
  · (simp_all [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, initVgic, stepVgic, runVgic, ValidVgic, vgicWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]; done)
  · (simp_all [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, initVgic, stepVgic, runVgic, ValidVgic, vgicWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]; done)
  · (simp_all [isActiveState, runningPrio, strictAscPrio, noDupIrqs, findIrq, updateIrq, initVgic, stepVgic, runVgic, ValidVgic, vgicWitnessTrace, findIrq_mem, findIrq_none, findIrq_isNone, updateIrq_mem, updateIrq_same, updateIrq_other, updateIrq_length, findIrq_gs, findIrq_gn, noDupIrqs_ap_id, noDupIrqs_updateIrq_id, updateIrq_yw, updateIrq_findIrq_fs, updateIrq_findIrq_fo, updateIrq_noDupIrqs_yk, findIrq_pk, noDupIrqs_tail_sq, noDupIrqs_dropLast_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
