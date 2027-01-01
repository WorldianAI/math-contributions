/-
  AutoPrize (autoprize.org), problem linux-bpf-dispatcher-slot-refcnt-fsm
  Accepted 2026-12-31, proof id 60183, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasId_iff (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_f (k : Nat) (l : List Nat) (h : hasId k l = false) : k ∉ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app (k : Nat) (l m : List Nat) : hasId k (l ++ m) = (hasId k l || hasId k m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem allPosRefs_mem (l : List DispEntry) (e : DispEntry) (h : allPosRefs l) (hm : e ∈ l) : 1 ≤ e.refcnt := by
  induction l <;> first | grind [allPosRefs] | grind (splits := 20) [allPosRefs, Option.isSome]
theorem sumRefs_append (l m : List DispEntry) : sumRefs (l ++ m) = sumRefs l + sumRefs m := by
  induction l <;> first | grind [sumRefs] | grind (splits := 20) [sumRefs, Option.isSome]
theorem allPosRefs_append (l m : List DispEntry) : allPosRefs (l ++ m) ↔ allPosRefs l ∧ allPosRefs m := by
  induction l <;> first | grind [allPosRefs] | grind (splits := 20) [allPosRefs, Option.isSome]
theorem incProgRef_len_le (pid : Nat) (l : List DispEntry) : (incProgRef pid l).length ≤ l.length := by
  induction l <;> first | grind [incProgRef] | grind (splits := 20) [incProgRef, Option.isSome]
theorem incProgRef_len_eq (pid : Nat) (l : List DispEntry) : (incProgRef pid l).length = l.length := by
  induction l <;> first | grind [incProgRef] | grind (splits := 20) [incProgRef, Option.isSome]
theorem allPosRefs_incProgRef_p (pid : Nat) (l : List DispEntry) (h : allPosRefs l) : allPosRefs (incProgRef pid l) := by
  induction l <;> first | grind [incProgRef, allPosRefs] | grind (splits := 20) [incProgRef, allPosRefs, Option.isSome]
theorem decOrRemoveProg_len_le (pid : Nat) (l : List DispEntry) : (decOrRemoveProg pid l).length ≤ l.length := by
  induction l <;> first | grind [decOrRemoveProg] | grind (splits := 20) [decOrRemoveProg, Option.isSome]
theorem sumRefs_decOrRemoveProg_le (pid : Nat) (l : List DispEntry) : sumRefs (decOrRemoveProg pid l) ≤ sumRefs l := by
  induction l <;> first | grind [decOrRemoveProg, sumRefs] | grind (splits := 20) [decOrRemoveProg, sumRefs, Option.isSome]
theorem allPosRefs_decOrRemoveProg_p (pid : Nat) (l : List DispEntry) (h : allPosRefs l) : allPosRefs (decOrRemoveProg pid l) := by
  induction l <;> first | grind [decOrRemoveProg, allPosRefs] | grind (splits := 20) [decOrRemoveProg, allPosRefs, Option.isSome]
theorem allPosRefs_cat (l m : List DispEntry) : allPosRefs (l ++ m) ↔ allPosRefs l ∧ allPosRefs m := by
  induction l <;> first | grind [allPosRefs] | grind (splits := 20) [allPosRefs, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem hasProg_ex_progId (k : Nat) (l : List DispEntry) : hasProg k l = true ↔ ∃ e ∈ l, e.progId = k := by
  induction l <;> first | grind [hasProg] | grind (splits := 20) [hasProg, Option.isSome]
theorem hasProg_gx (pid : Nat) (l : List DispEntry) : hasProg pid l = true ↔ ∃ x ∈ l, (x.progId == pid) := by
  induction l <;> first | grind [hasProg] | grind (splits := 20) [hasProg, Option.isSome]
theorem allPosRefs_gp  (l : List DispEntry) (x : DispEntry) (h : allPosRefs l) (hm : x ∈ l) : (1 ≤ x.refcnt) := by
  induction l <;> first | grind [allPosRefs] | grind (splits := 20) [allPosRefs, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem hasProg_app_or (pid : Nat) (l m : List DispEntry) : hasProg pid (l ++ m) = (hasProg pid l || hasProg pid m) := by
  induction l <;> first | grind [hasProg] | grind (splits := 20) [hasProg, Option.isSome]
theorem sumRefs_app_add  (l m : List DispEntry) : sumRefs  (l ++ m) = sumRefs  l + sumRefs  m := by
  induction l <;> first | grind [sumRefs] | grind (splits := 20) [sumRefs, Option.isSome]
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
theorem entryIds_i_hh (l : List DispEntry) : entryIds l = l.map (·.progId) := by
  induction l <;> simp_all [entryIds]
theorem noDupNat_entryIds_ap_id (a : DispEntry) (l : List DispEntry) (h : noDupNat (entryIds l)) (h2 : ∀ x ∈ l, x.progId ≠ a.progId) : noDupNat (entryIds (l ++ [a])) := by
  rw [entryIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem incProgRef_progId_s_hh (pid : Nat) (l : List DispEntry) : ((incProgRef pid l).map (·.progId)).Sublist (l.map (·.progId)) := by
  induction l with
  | nil => simp [incProgRef]
  | cons a0 t ih =>
    simp only [incProgRef, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_entryIds_incProgRef_id (pid : Nat) (l : List DispEntry) (h : noDupNat (entryIds l)) : noDupNat (entryIds (incProgRef pid l)) := by
  rw [entryIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (incProgRef_progId_s_hh pid l)
theorem decOrRemoveProg_progId_s_hh (pid : Nat) (l : List DispEntry) : ((decOrRemoveProg pid l).map (·.progId)).Sublist (l.map (·.progId)) := by
  induction l with
  | nil => simp [decOrRemoveProg]
  | cons a0 t ih =>
    simp only [decOrRemoveProg, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_entryIds_decOrRemoveProg_id (pid : Nat) (l : List DispEntry) (h : noDupNat (entryIds l)) : noDupNat (entryIds (decOrRemoveProg pid l)) := by
  rw [entryIds_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (decOrRemoveProg_progId_s_hh pid l)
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
theorem noDupNat_DispEntry_progId_uq_hh (l : List DispEntry) (hn : noDupNat (l.map (·.progId))) (x y : DispEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.progId = y.progId) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_DispEntry_progId_ax_hh (l : List DispEntry) (a : DispEntry) (hn : noDupNat (l.map (·.progId))) (h : ∀ y ∈ l, y.progId ≠ a.progId) : noDupNat ((l ++ [a]).map (·.progId)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem incProgRef_yw (pid0 : Nat) (l : List DispEntry) (x : DispEntry) (h : x ∈ incProgRef pid0 l) : x ∈ l ∨ ∃ y ∈ l, y.progId = pid0 ∧ x = (fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) y := by
  induction l with
  | nil => simp [incProgRef] at h
  | cons a0 t ih => simp only [incProgRef] at h; grind
theorem incProgRef_yz_hh (pid0 : Nat) (l : List DispEntry) (h : ∀ y ∈ l, y.progId ≠ pid0) : incProgRef pid0 l = l := by
  induction l with
  | nil => simp [incProgRef]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [incProgRef, *]
theorem incProgRef_progId_yk_hh (pid0 : Nat) (l : List DispEntry) (hf : ∀ y, ((fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) y).progId = y.progId) (hn : (l.map (·.progId)).Nodup) (x : DispEntry) (h : x ∈ incProgRef pid0 l) : (x ∈ l ∧ x.progId ≠ pid0) ∨ ∃ y ∈ l, y.progId = pid0 ∧ x = (fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) y := by
  induction l with
  | nil => simp [incProgRef] at h
  | cons a0 t ih => have hz := incProgRef_yz_hh pid0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [incProgRef] at h; grind
theorem sumRefs_incProgRef_ym_hh  (pid0 : Nat) (l : List DispEntry) (e : DispEntry) (hn : (l.map (·.progId)).Nodup) (hm : e ∈ l) (hk : e.progId = pid0) : sumRefs  (incProgRef pid0 l) + sumRefs  [e] = sumRefs  l + sumRefs  [(fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := incProgRef_yz_hh pid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [incProgRef, sumRefs, w, hk]; try omega
    · have := i g; have c : ¬ (a0.progId = pid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [incProgRef, sumRefs, c] at *; omega
theorem sumRefs_incProgRef_noDupNat_yp_hh  (pid0 : Nat) (l : List DispEntry) (e : DispEntry) (hn : noDupNat (l.map (·.progId))) (hm : e ∈ l) (hk : e.progId = pid0) : sumRefs  (incProgRef pid0 l) + sumRefs  [e] = sumRefs  l + sumRefs  [(fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) e] := by
  rw [noDupNat_n_hh] at hn; exact sumRefs_incProgRef_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumRefs_incProgRef_noDupNat_yp_hh => sumRefs  (incProgRef pid0 l), e ∈ l
theorem incProgRef_noDupNat_yi_hh (pid0 : Nat) (l : List DispEntry) (y : DispEntry) (hn : noDupNat (l.map (·.progId))) (h : y ∈ l) : (y ∈ incProgRef pid0 l ∧ y.progId ≠ pid0) ∨ ((fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) y ∈ incProgRef pid0 l ∧ y.progId = pid0) := by
  rw [noDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := incProgRef_yz_hh pid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.progId = pid0
      · exact Or.inr ⟨by simp [incProgRef, c], c⟩
      · exact Or.inl ⟨by simp [incProgRef, c], c⟩
    · by_cases c : a0.progId = pid0
      · have e : y.progId ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [incProgRef, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [incProgRef, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [incProgRef, c, q.1], q.2⟩
grind_pattern incProgRef_noDupNat_yi_hh => incProgRef pid0 l, y ∈ l
theorem incProgRef_noDupNat_ye_hh (pid0 : Nat) (l : List DispEntry) (e x : DispEntry) (hf : ∀ y, ((fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) y).progId = y.progId) (hn : noDupNat (l.map (·.progId))) (hm : e ∈ l) (hk : e.progId = pid0) (h : x ∈ incProgRef pid0 l) : (x ∈ l ∧ x.progId ≠ pid0) ∨ x = (fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) e := by
  have q := hn; rw [noDupNat_n_hh] at q
  rcases incProgRef_progId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupNat_DispEntry_progId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern incProgRef_noDupNat_ye_hh => x ∈ incProgRef pid0 l, e ∈ l
theorem incProgRef_noDupNat_yk (pid0 : Nat) (l : List DispEntry) (hf : ∀ y, ((fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) y).progId = y.progId) (hn : noDupNat (l.map (·.progId))) (x : DispEntry) (h : x ∈ incProgRef pid0 l) : (x ∈ l ∧ x.progId ≠ pid0) ∨ ∃ y ∈ l, y.progId = pid0 ∧ x = (fun w1 : DispEntry => { w1 with refcnt := w1.refcnt + 1 }) y := by
  rw [noDupNat_n_hh] at hn; exact incProgRef_progId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem sumRefs_ml_hh  (l : List DispEntry) (e : DispEntry) (h : e ∈ l) : sumRefs  [e] ≤ sumRefs  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumRefs]; omega
                    · have := ih g; simp only [sumRefs] at *; omega
grind_pattern sumRefs_ml_hh => sumRefs  l, e ∈ l
theorem sumRefs_decOrRemoveProg_lx_hh  (pid0 : Nat) (l : List DispEntry) : sumRefs  (decOrRemoveProg pid0 l) ≤ sumRefs  l := by
  induction l with
  | nil => simp [decOrRemoveProg, sumRefs]
  | cons a0 t ih => simp only [decOrRemoveProg, sumRefs]; (repeat' split) <;> simp_all [sumRefs] <;> omega
grind_pattern sumRefs_decOrRemoveProg_lx_hh => sumRefs  (decOrRemoveProg pid0 l)
--auto
theorem si (p : Nat) (l : List DispEntry) (h : hasProg p l = true) : sumRefs (incProgRef p l) = sumRefs l + 1 ∧ getProgRef p (incProgRef p l) = getProgRef p l + 1 := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [hasProg] at h; simp only [incProgRef]; split
    · rename_i c; simp only [sumRefs, getProgRef, c, if_true]; exact ⟨by omega, trivial⟩
    · rename_i c; rw [if_neg c] at h; simp only [sumRefs, getProgRef]; rw [if_neg c, if_neg c, (ih h).1]; exact ⟨by omega, (ih h).2⟩
theorem sd (p : Nat) (l : List DispEntry) (h : hasProg p l = true) (a : allPosRefs l) : sumRefs (decOrRemoveProg p l) + 1 = sumRefs l := by
  induction l with
  | nil => cases h
  | cons e t ih =>
    have := a.1; simp only [hasProg] at h; simp only [decOrRemoveProg]; split
    · split <;> simp only [sumRefs] <;> omega
    · rename_i c; rw [if_neg c] at h; have := ih h a.2; simp only [sumRefs]; omega
theorem sa (l : List DispEntry) (e : DispEntry) : sumRefs (l ++ [e]) = sumRefs l + e.refcnt := by
  induction l with
  | nil => simp [sumRefs]
  | cons a t ih => simp only [List.cons_append, sumRefs, ih]; omega
theorem gh (p : Nat) (l : List DispEntry) (h : getProgRef p l = 1) : hasProg p l = true := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [getProgRef] at h; simp only [hasProg]; split
                   · rfl
                   · rename_i c; rw [if_neg c] at h; exact ih h
theorem hi (p : Nat) (l : List DispEntry) : hasProg p l = hasId p (entryIds l) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [hasProg, entryIds, hasId, ih]
theorem dr (p : Nat) (l : List DispEntry) (n : noDupNat (entryIds l)) (h : getProgRef p l = 1) : hasProg p (decOrRemoveProg p l) = false ∧ (decOrRemoveProg p l).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [getProgRef] at h; simp only [decOrRemoveProg]; split
    · rename_i c; rw [if_pos c] at h; rw [if_pos (by omega)]; have c : a.progId = p := by simpa using c
      exact ⟨by rw [hi, ← c]; exact n.1, rfl⟩
    · rename_i c; rw [if_neg c] at h; have q := ih n.2 h; simp only [hasProg, List.length_cons]; rw [if_neg c]; exact ⟨q.1, by omega⟩
theorem sp (s : DispState) (h : ValidDisp s) (p : Nat) (g : hasProg p s.entries = true) : sumRefs (decOrRemoveProg p s.entries) + 1 = s.totalRefs := (sd p _ g h.2.2.1).trans h.2.2.2.2.1.symm
theorem dt (s : DispState) (h : ValidDisp s) (p : Nat) (g : getProgRef p s.entries = 1) : hasProg p (stepDisp s (.detach p)).entries = false ∧ (stepDisp s (.detach p)).entries.length + 1 = s.entries.length ∧ (stepDisp s (.detach p)).totalRefs + 1 = s.totalRefs ∧ (stepDisp s (.detach p)).imageEpoch = s.imageEpoch + 1 ∧ (stepDisp s (.detach p)).imageRebuilds = s.imageRebuilds + 1 := by
  have q := gh _ _ g; have r := dr p _ h.2.2.2.1 g; have u := sp s h p q; simp only [stepDisp]; rw [if_pos q]; dsimp only; rw [if_pos (by omega)]; exact ⟨r.1, r.2, by omega, rfl, rfl⟩
--nohint si
--nohint sd
--nohint sa
--nohint gh
--nohint hi
--nohint dr
--nohint sp
--nohint dt

set_option maxHeartbeats 0 in
theorem step_ok (s : DispState) (op : DispOp) (h : ValidDisp s) : ValidDisp (stepDisp s op) := by
  have hv0 := h
  simp only [ValidDisp] at h
  cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDisp]); (repeat' apply And.intro)))
  · omega
  · grind [hasProg, incProgRef, incProgRef_len_le, incProgRef_len_eq, hasProg_ex_progId, hasProg_gx, hasProg_app_or, incProgRef_yw]
  · grind [hasProg, incProgRef, allPosRefs, allPosRefs_mem, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, allPosRefs_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasProg_app_or, incProgRef_yw]
  · grind [noDupNat, entryIds, hasProg, incProgRef, incProgRef_len_le, incProgRef_len_eq, noDupNat_cat, hasProg_ex_progId, hasProg_gx, hasProg_app_or, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, incProgRef_yw, incProgRef_noDupNat_yk]
  · rw [(si _ _ (by assumption)).1]; have := h.2.2.2.2.1; omega
  · omega
  · omega
  · grind [hasProg, hasProg_ex_progId, hasProg_gx, hasProg_app_or]
  · grind [hasProg, allPosRefs, allPosRefs_mem, allPosRefs_append, allPosRefs_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasProg_app_or]
  · grind [noDupNat, entryIds, hasProg, noDupNat_cat, hasProg_ex_progId, hasProg_gx, hasProg_app_or, noDupNat_entryIds_ap_id]
  · grind [hasProg, sumRefs, sumRefs_append, hasProg_ex_progId, hasProg_gx, hasProg_app_or, sumRefs_app_add]
  · omega
  · omega
  · omega
  · grind [hasProg, decOrRemoveProg, allPosRefs, allPosRefs_mem, allPosRefs_append, decOrRemoveProg_len_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasProg_app_or]
  · grind [noDupNat, entryIds, hasProg, decOrRemoveProg, decOrRemoveProg_len_le, noDupNat_cat, hasProg_ex_progId, hasProg_gx, hasProg_app_or, noDupNat_entryIds_ap_id, noDupNat_entryIds_decOrRemoveProg_id]
  · rename_i c _; have := sp s h _ c; omega
  · rename_i c _; have := sp s h _ c; have := h.2.2.2.2.2; omega
  · omega
  · grind [hasProg, decOrRemoveProg, decOrRemoveProg_len_le, hasProg_ex_progId, hasProg_gx, hasProg_app_or]
  · grind [hasProg, decOrRemoveProg, allPosRefs, allPosRefs_mem, allPosRefs_append, decOrRemoveProg_len_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasProg_app_or]
  · grind [noDupNat, entryIds, hasProg, decOrRemoveProg, decOrRemoveProg_len_le, noDupNat_cat, hasProg_ex_progId, hasProg_gx, hasProg_app_or, noDupNat_entryIds_ap_id, noDupNat_entryIds_decOrRemoveProg_id]
  · rename_i c _; have := sp s h _ c; omega
  · rename_i c _; have := sp s h _ c; have := h.2.2.2.2.2; omega
  · omega
  · grind [hasProg, incProgRef, decOrRemoveProg, incProgRef_len_le, incProgRef_len_eq, decOrRemoveProg_len_le, hasProg_ex_progId, hasProg_gx, hasProg_app_or, incProgRef_yw]
  · grind [hasProg, incProgRef, decOrRemoveProg, allPosRefs, allPosRefs_mem, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasProg_app_or, incProgRef_yw]
  · grind [noDupNat, entryIds, hasProg, incProgRef, decOrRemoveProg, incProgRef_len_le, incProgRef_len_eq, decOrRemoveProg_len_le, noDupNat_cat, hasProg_ex_progId, hasProg_gx, hasProg_app_or, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]
  · rename_i _ c d _; rw [(si _ _ d).1]; exact (sp s h _ (by simpa using c)).symm
  · omega
  · omega
  · grind [hasProg, incProgRef, decOrRemoveProg, incProgRef_len_le, incProgRef_len_eq, decOrRemoveProg_len_le, hasProg_ex_progId, hasProg_gx, hasProg_app_or, incProgRef_yw]
  · grind [hasProg, incProgRef, decOrRemoveProg, allPosRefs, allPosRefs_mem, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasProg_app_or, incProgRef_yw]
  · grind [noDupNat, entryIds, hasProg, incProgRef, decOrRemoveProg, incProgRef_len_le, incProgRef_len_eq, decOrRemoveProg_len_le, noDupNat_cat, hasProg_ex_progId, hasProg_gx, hasProg_app_or, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]
  · rename_i _ c d _; rw [(si _ _ d).1]; exact (sp s h _ (by simpa using c)).symm
  · omega
  · omega
  · grind [hasProg, decOrRemoveProg, decOrRemoveProg_len_le, hasProg_ex_progId, hasProg_gx, hasProg_app_or]
  · grind [hasProg, decOrRemoveProg, allPosRefs, allPosRefs_mem, allPosRefs_append, decOrRemoveProg_len_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasProg_app_or]
  · grind [noDupNat, entryIds, hasProg, decOrRemoveProg, decOrRemoveProg_len_le, noDupNat_cat, hasProg_ex_progId, hasProg_gx, hasProg_app_or, noDupNat_entryIds_ap_id, noDupNat_entryIds_decOrRemoveProg_id]
  · rename_i _ c _ _; rw [sa]; exact (sp s h _ (by simpa using c)).symm
  · omega
theorem run_ok (ops : List DispOp) : ∀ s, ValidDisp s → ValidDisp (runDisp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxIn : Nat) : ValidDisp (initDisp maxIn) := by
  first | (simp [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; done) | grind [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk] | (simp [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; omega)
theorem reach_ok (maxIn : Nat) (ops : List DispOp) : ValidDisp (runDisp (initDisp maxIn) ops) := run_ok ops _ (init_ok maxIn)
grind_pattern reach_ok => runDisp (initDisp maxIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; done) | grind [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk] | (simp [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; omega))
  · (simp_all [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, initDisp, stepDisp, runDisp, ValidDisp, dispWitnessOps, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; done)
  · (simp_all [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, initDisp, stepDisp, runDisp, ValidDisp, dispWitnessOps, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; done)
  · (simp_all [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, initDisp, stepDisp, runDisp, ValidDisp, dispWitnessOps, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; done)
  · rename_i s p h g; simp only [stepDisp]; rw [if_pos g]; exact (si _ _ g).2
  · exact (dt _ (by assumption) _ (by assumption)).1
  · exact (dt _ (by assumption) _ (by assumption)).2.1
  · exact (dt _ (by assumption) _ (by assumption)).2.2.1
  · exact (dt _ (by assumption) _ (by assumption)).2.2.2.1
  · exact (dt _ (by assumption) _ (by assumption)).2.2.2.2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDisp]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]))
  · (with_reducible apply run_ok; first | (simp [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; done) | grind [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk] | (simp [ValidDisp, initDisp, hasId, noDupNat, entryIds, hasProg, getProgRef, incProgRef, decOrRemoveProg, sumRefs, allPosRefs, hasId_iff, hasId_f, hasId_app, allPosRefs_mem, sumRefs_append, allPosRefs_append, incProgRef_len_le, incProgRef_len_eq, allPosRefs_incProgRef_p, decOrRemoveProg_len_le, sumRefs_decOrRemoveProg_le, allPosRefs_decOrRemoveProg_p, allPosRefs_cat, noDupNat_cat, hasProg_ex_progId, hasProg_gx, allPosRefs_gp, hasId_mt, hasId_app_or, hasProg_app_or, sumRefs_app_add, noDupNat_entryIds_ap_id, noDupNat_entryIds_incProgRef_id, noDupNat_entryIds_decOrRemoveProg_id, incProgRef_yw, incProgRef_noDupNat_yk]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
