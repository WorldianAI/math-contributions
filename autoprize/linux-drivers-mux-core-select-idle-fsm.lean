/-
  AutoPrize (autoprize.org), problem linux-drivers-mux-core-select-idle-fsm
  Accepted 2026-12-31, proof id 59968, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findMux_mem (k : Nat) (l : List MuxControl) (e : MuxControl) (h : findMux k l = some e) : e ∈ l ∧ e.muxId = k := by
  induction l <;> first | grind [findMux] | grind (splits := 20) [findMux, Option.isSome]
theorem findMux_none (k : Nat) (l : List MuxControl) (h : findMux k l = none) : ∀ e ∈ l, e.muxId ≠ k := by
  induction l <;> first | grind [findMux] | grind (splits := 20) [findMux, Option.isSome]
theorem findMux_isNone (k : Nat) (l : List MuxControl) (h : (findMux k l).isSome = false) : findMux k l = none := by
  induction l <;> first | grind [findMux, Option.isSome] | grind (splits := 20) [findMux, Option.isSome, Option.isSome]
theorem replaceMux_mem (k : Nat) (fn : MuxControl → MuxControl) (l : List MuxControl) (x : MuxControl) (h : x ∈ replaceMux k fn l) : x ∈ l ∨ ∃ e, findMux k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findMux, replaceMux] | grind (splits := 20) [findMux, replaceMux, Option.isSome]
theorem replaceMux_same (k : Nat) (fn : MuxControl → MuxControl) (l : List MuxControl) (hf : ∀ e, (fn e).muxId = e.muxId) : findMux k (replaceMux k fn l) = (findMux k l).map fn := by
  induction l <;> first | grind [findMux, replaceMux] | grind (splits := 20) [findMux, replaceMux, Option.isSome]
theorem replaceMux_other (k j : Nat) (fn : MuxControl → MuxControl) (l : List MuxControl) (hf : ∀ e, (fn e).muxId = e.muxId) (h : j ≠ k) : findMux j (replaceMux k fn l) = findMux j l := by
  induction l <;> first | grind [findMux, replaceMux] | grind (splits := 20) [findMux, replaceMux, Option.isSome]
theorem countSelected_replaceMux (k : Nat) (fn : MuxControl → MuxControl) (l : List MuxControl) (e : MuxControl) (h : findMux k l = some e) : countSelected (replaceMux k fn l) + ((if e.selected then 1 else 0)) = countSelected l + ((if (fn e).selected then 1 else 0)) := by
  induction l <;> first | grind [findMux, replaceMux, countSelected] | grind (splits := 20) [findMux, replaceMux, countSelected, Option.isSome]
theorem AllControlsValid_replaceMux (k : Nat) (fn : MuxControl → MuxControl) (l : List MuxControl) (hl : AllControlsValid l) (h : ∀ e, findMux k l = some e → ControlValid (fn e)) : AllControlsValid (replaceMux k fn l) := by
  induction l <;> first | grind [findMux, replaceMux, AllControlsValid] | grind (splits := 20) [findMux, replaceMux, AllControlsValid, Option.isSome]
theorem countSelected_findMux_le (k : Nat) (l : List MuxControl) (e : MuxControl) (h : findMux k l = some e) : ((if e.selected then 1 else 0)) ≤ countSelected l := by
  induction l <;> first | grind [findMux, countSelected] | grind (splits := 20) [findMux, countSelected, Option.isSome]
theorem AllControlsValid_findMux (k : Nat) (l : List MuxControl) (e : MuxControl) (hl : AllControlsValid l) (h : findMux k l = some e) : ControlValid e := by
  induction l <;> first | grind [findMux, AllControlsValid] | grind (splits := 20) [findMux, AllControlsValid, Option.isSome]
theorem replaceMux_length (k : Nat) (fn : MuxControl → MuxControl) (l : List MuxControl) : (replaceMux k fn l).length = l.length := by
  induction l <;> first | grind [replaceMux] | grind (splits := 20) [replaceMux, Option.isSome]
theorem AllControlsValid_mem (l : List MuxControl) (e : MuxControl) (h : AllControlsValid l) (hm : e ∈ l) : ControlValid e := by
  induction l <;> first | grind [AllControlsValid] | grind (splits := 20) [AllControlsValid, Option.isSome]
theorem countSelected_append (l m : List MuxControl) : countSelected (l ++ m) = countSelected l + countSelected m := by
  induction l <;> first | grind [countSelected] | grind (splits := 20) [countSelected, Option.isSome]
theorem AllControlsValid_append (l m : List MuxControl) : AllControlsValid (l ++ m) ↔ AllControlsValid l ∧ AllControlsValid m := by
  induction l <;> first | grind [AllControlsValid] | grind (splits := 20) [AllControlsValid, Option.isSome]
theorem AllControlsValid_cat (l m : List MuxControl) : AllControlsValid (l ++ m) ↔ AllControlsValid l ∧ AllControlsValid m := by
  induction l <;> first | grind [AllControlsValid] | grind (splits := 20) [AllControlsValid, Option.isSome]
theorem findMux_gs (mid : Nat) (l : List MuxControl) (x : MuxControl) (h : findMux mid l = some x) : x ∈ l ∧ (x.muxId == mid) := by
  induction l <;> first | grind [findMux] | grind (splits := 20) [findMux, Option.isSome]
theorem findMux_gn (mid : Nat) (l : List MuxControl) (h : findMux mid l = none) : ∀ x ∈ l, ¬(x.muxId == mid) := by
  induction l <;> first | grind [findMux] | grind (splits := 20) [findMux, Option.isSome]
theorem AllControlsValid_gp  (l : List MuxControl) (x : MuxControl) (h : AllControlsValid l) (hm : x ∈ l) : (ControlValid x) := by
  induction l <;> first | grind [AllControlsValid] | grind (splits := 20) [AllControlsValid, Option.isSome]
theorem countSelected_app_add  (l m : List MuxControl) : countSelected  (l ++ m) = countSelected  l + countSelected  m := by
  induction l <;> first | grind [countSelected] | grind (splits := 20) [countSelected, Option.isSome]
theorem findMux_m_hh (k : Nat) (l : List MuxControl) : findMux k l = none ↔ ∀ e ∈ l, e.muxId ≠ k := by
  induction l with
  | nil => simp [findMux]
  | cons a0 t ih => simp only [findMux]; first | grind | (split <;> grind)
theorem UniqueMuxIds_n_hh (l : List MuxControl) : (UniqueMuxIds l) ↔ (l.map (·.muxId)).Nodup := by
  induction l with
  | nil => simp [UniqueMuxIds]
  | cons a0 t ih => simp only [UniqueMuxIds, List.map_cons, List.nodup_cons, List.mem_map, ih, findMux_m_hh]; first | done | grind
theorem UniqueMuxIds_ap_id (a : MuxControl) (l : List MuxControl) (h : UniqueMuxIds l) (h2 : ∀ x ∈ l, x.muxId ≠ a.muxId) : UniqueMuxIds (l ++ [a]) := by
  rw [UniqueMuxIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem replaceMux_muxId_s_hh (mid : Nat) (upd : MuxControl → MuxControl) (l : List MuxControl) (hf_upd : ∀ x, (upd x).muxId = x.muxId) : ((replaceMux mid upd l).map (·.muxId)).Sublist (l.map (·.muxId)) := by
  induction l with
  | nil => simp [replaceMux]
  | cons a0 t ih =>
    simp only [replaceMux, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueMuxIds_replaceMux_id (mid : Nat) (upd : MuxControl → MuxControl) (l : List MuxControl) (hf_upd : ∀ x, (upd x).muxId = x.muxId) (h : UniqueMuxIds l) : UniqueMuxIds (replaceMux mid upd l) := by
  rw [UniqueMuxIds_n_hh] at h ⊢; exact h.sublist (replaceMux_muxId_s_hh mid upd l hf_upd)
theorem countSelected_findMux_fle  (k0 : Nat) (l0 : List MuxControl) (e0 : MuxControl) (h : findMux k0 l0 = some e0) : (if e0.selected then 1 else 0) ≤ countSelected l0 := by
  induction l0 with
  | nil => simp [findMux] at h
  | cons a0 t0 ih =>
    simp only [findMux] at h; split at h
    · cases h; simp only [countSelected]; omega
    · have := ih h; simp only [countSelected]; omega
--w152
theorem av (l : List MuxControl) : AllControlsValid l ↔ ∀ m ∈ l, ControlValid m := by
  induction l with
  | nil => simp [AllControlsValid]
  | cons a t ih => simp [AllControlsValid, ih]
theorem fm (k : Nat) (l : List MuxControl) (m : MuxControl) (h : findMux k l = some m) : m ∈ l ∧ m.muxId = k := by
  induction l with
  | nil => simp [findMux] at h
  | cons a t ih => simp only [findMux] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem rp (k : Nat) (f : MuxControl → MuxControl) (hf : ∀ x, (f x).muxId = x.muxId) (l : List MuxControl) : (replaceMux k f l).length = l.length ∧ (∀ j, findMux j l = none → findMux j (replaceMux k f l) = none) ∧ (UniqueMuxIds l → UniqueMuxIds (replaceMux k f l)) := by
  induction l with
  | nil => exact ⟨rfl, fun _ h => h, fun h => h⟩
  | cons a t ih => obtain ⟨i1, i2, i3⟩ := ih; simp only [replaceMux]; split
                   · refine ⟨rfl, fun j h => ?_, fun h => ⟨by rw [hf]; exact h.1, h.2⟩⟩
                     simp only [findMux, hf] at h ⊢; exact (by split at h <;> simp_all)
                   · refine ⟨by simp [i1], fun j h => ?_, fun h => ⟨i2 _ h.1, i3 h.2⟩⟩
                     simp only [findMux] at h ⊢; split at h
                     · cases h
                     · rename_i c; rw [if_neg c]; exact i2 j h
theorem rq (k : Nat) (f : MuxControl → MuxControl) (l : List MuxControl) (m : MuxControl) (h : findMux k l = some m) : (∀ x ∈ replaceMux k f l, x ∈ l ∨ x = f m) ∧ countSelected (replaceMux k f l) + (if m.selected then 1 else 0) = countSelected l + (if (f m).selected then 1 else 0) := by
  induction l with
  | nil => simp [findMux] at h
  | cons a t ih => simp only [findMux] at h; simp only [replaceMux]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h
                     exact ⟨fun x hx => by rcases List.mem_cons.1 hx with g | g; (· exact Or.inr g); (· exact Or.inl (by simp [g])), by simp only [countSelected]; omega⟩
                   · rename_i c; rw [if_neg c]; obtain ⟨i1, i2⟩ := ih h
                     refine ⟨fun x hx => ?_, by simp only [countSelected]; omega⟩
                     rcases List.mem_cons.1 hx with g | g
                     · exact Or.inl (by simp [g])
                     · rcases i1 x g with q | q
                       · exact Or.inl (by simp [q])
                       · exact Or.inr q
theorem q3 (k : Nat) (f : MuxControl → MuxControl) (l : List MuxControl) (m : MuxControl) (a b : Nat) (h : findMux k l = some m) (h1 : m.selected = true) (h2 : (f m).selected = false) (h3 : a = b + countSelected l) : a = b + 1 + countSelected (replaceMux k f l) := by
  have := (rq k f l m h).2; rw [h1, h2] at this; simp at this; omega
--nohint q3
theorem step_ok (s : MuxChipState) (op : MuxOp) (h : ValidMuxChip s) : ValidMuxChip (stepMuxChip s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases op with
  | registerControl k n i =>
    simp only [stepMuxChip]; split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at c
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
      exact ⟨h1, c3, ⟨c4, h3⟩, ⟨⟨c1, c2, c5, c5, rfl⟩, h4⟩, by simp only [List.length_cons]; omega, by simp only [countSelected]; simp; omega, h7⟩
    · exact h0
  | selectMux k o t =>
    simp only [stepMuxChip]; split
    · rename_i m e; split
      · exact h0
      · rename_i c; split
        · rename_i d; simp only [Bool.and_eq_true, decide_eq_true_eq] at d
          have a := rp k (fun x => { x with selected := true, owner := some o, cachedState := some t }) (by intro _; rfl) s.controls
          have b := rq k (fun x => { x with selected := true, owner := some o, cachedState := some t }) _ _ e
          have v := (av _).1 h4 m (fm _ _ _ e).1
          refine ⟨h1, Nat.le_trans (Nat.le_of_eq a.1) h2, a.2.2 h3, (av _).2 (fun x hx => ?_), h5.trans a.1.symm, ?_, h7⟩
          · rcases b.1 x hx with g | g
            · exact (av _).1 h4 x g
            · rw [g]; exact ⟨v.1, v.2.1, v.2.2.1, by simpa [optLt] using d.2, rfl, d.1⟩
          · have b := b.2; simp only [c, if_true, Bool.false_eq_true, if_false] at b; simp only; omega
        · exact h0
    · exact h0
  | deselectMux k o =>
    simp only [stepMuxChip]; split
    · rename_i m e; split
      · rename_i c; simp only [Bool.and_eq_true] at c
        have a := rp k (fun x => { x with selected := false, owner := none, cachedState := (match x.idleState with | some idl => some idl | none => x.cachedState) }) (by intro _; rfl) s.controls
        have b := rq k (fun x => { x with selected := false, owner := none, cachedState := (match x.idleState with | some idl => some idl | none => x.cachedState) }) _ _ e
        have v := (av _).1 h4 m (fm _ _ _ e).1
        refine ⟨h1, Nat.le_trans (Nat.le_of_eq a.1) h2, a.2.2 h3, (av _).2 (fun x hx => ?_), h5.trans a.1.symm, ?_, ?_⟩
        · rcases b.1 x hx with g | g
          · exact (av _).1 h4 x g
          · rw [g]; refine ⟨v.1, v.2.1, v.2.2.1, ?_, rfl⟩
            cases z : m.idleState with
            | none => simp only [z]; exact v.2.2.2.1
            | some w => have := v.2.2.1; rw [z] at this; simp only [z]; exact this
        · exact q3 _ _ _ _ _ _ e c.1 rfl h6
        · simp only; split <;> omega
      · exact h0
    · exact h0
--nohint av
--nohint fm
--nohint rp
--nohint rq
--nohint step_ok


theorem run_ok (ops : List MuxOp) : ∀ s, ValidMuxChip s → ValidMuxChip (runMuxChip s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mc : Nat) : ValidMuxChip (initMuxChip mc) := by
  first | (simp [ValidMuxChip, initMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; done) | grind [ValidMuxChip, initMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle] | (simp [ValidMuxChip, initMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; omega)
theorem reach_ok (mc : Nat) (ops : List MuxOp) : ValidMuxChip (runMuxChip (initMuxChip mc) ops) := run_ok ops _ (init_ok mc)
grind_pattern reach_ok => runMuxChip (initMuxChip mc) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMuxChip, initMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; done) | grind [ValidMuxChip, initMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle] | (simp [ValidMuxChip, initMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | rfl | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | rfl | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | rfl | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | rfl | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | rfl | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | rfl | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMuxChip]) <;> (repeat' split) <;> first | rfl | grind [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]))
  · (simp_all [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, initMuxChip, stepMuxChip, runMuxChip, ValidMuxChip, muxWitnessTrace, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; done)
  · (simp_all [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, initMuxChip, stepMuxChip, runMuxChip, ValidMuxChip, muxWitnessTrace, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; done)
  · (simp_all [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, initMuxChip, stepMuxChip, runMuxChip, ValidMuxChip, muxWitnessTrace, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; done)
  · (simp_all [findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, initMuxChip, stepMuxChip, runMuxChip, ValidMuxChip, muxWitnessTrace, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]; done)
  · grind [ValidMuxChip, stepMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]
  · grind [ValidMuxChip, stepMuxChip, findMux, replaceMux, countSelected, optLt, ControlValid, AllControlsValid, UniqueMuxIds, findMux_mem, findMux_none, findMux_isNone, replaceMux_mem, replaceMux_same, replaceMux_other, countSelected_replaceMux, AllControlsValid_replaceMux, countSelected_findMux_le, AllControlsValid_findMux, replaceMux_length, AllControlsValid_mem, countSelected_append, AllControlsValid_append, AllControlsValid_cat, findMux_gs, findMux_gn, AllControlsValid_gp, countSelected_app_add, UniqueMuxIds_ap_id, UniqueMuxIds_replaceMux_id, countSelected_findMux_fle]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
