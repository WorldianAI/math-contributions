/-
  AutoPrize (autoprize.org), problem linux-security-apparmor-ns-mode-hat-fsm
  Accepted 2026-12-31, proof id 60989, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findNs_mem (k : Nat) (l : List AaNamespace) (e : AaNamespace) (h : findNs k l = some e) : e ∈ l ∧ e.nsId = k := by
  induction l <;> first | grind [findNs] | grind (splits := 20) [findNs, Option.isSome]
theorem findNs_none (k : Nat) (l : List AaNamespace) (h : findNs k l = none) : ∀ e ∈ l, e.nsId ≠ k := by
  induction l <;> first | grind [findNs] | grind (splits := 20) [findNs, Option.isSome]
theorem findNs_isNone (k : Nat) (l : List AaNamespace) (h : (findNs k l).isSome = false) : findNs k l = none := by
  induction l <;> first | grind [findNs, Option.isSome] | grind (splits := 20) [findNs, Option.isSome, Option.isSome]
theorem findProf_mem (k : Nat) (l : List AaProfile) (e : AaProfile) (h : findProf k l = some e) : e ∈ l ∧ e.profId = k := by
  induction l <;> first | grind [findProf] | grind (splits := 20) [findProf, Option.isSome]
theorem findProf_none (k : Nat) (l : List AaProfile) (h : findProf k l = none) : ∀ e ∈ l, e.profId ≠ k := by
  induction l <;> first | grind [findProf] | grind (splits := 20) [findProf, Option.isSome]
theorem findProf_isNone (k : Nat) (l : List AaProfile) (h : (findProf k l).isSome = false) : findProf k l = none := by
  induction l <;> first | grind [findProf, Option.isSome] | grind (splits := 20) [findProf, Option.isSome, Option.isSome]
theorem updateProf_mem (k : Nat) (fn : AaProfile → AaProfile) (l : List AaProfile) (x : AaProfile) (h : x ∈ updateProf k fn l) : x ∈ l ∨ ∃ e, findProf k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findProf, updateProf] | grind (splits := 20) [findProf, updateProf, Option.isSome]
theorem updateProf_same (k : Nat) (fn : AaProfile → AaProfile) (l : List AaProfile) (hf : ∀ e, (fn e).profId = e.profId) : findProf k (updateProf k fn l) = (findProf k l).map fn := by
  induction l <;> first | grind [findProf, updateProf] | grind (splits := 20) [findProf, updateProf, Option.isSome]
theorem updateProf_other (k j : Nat) (fn : AaProfile → AaProfile) (l : List AaProfile) (hf : ∀ e, (fn e).profId = e.profId) (h : j ≠ k) : findProf j (updateProf k fn l) = findProf j l := by
  induction l <;> first | grind [findProf, updateProf] | grind (splits := 20) [findProf, updateProf, Option.isSome]
theorem updateProf_length (k : Nat) (fn : AaProfile → AaProfile) (l : List AaProfile) : (updateProf k fn l).length = l.length := by
  induction l <;> first | grind [updateProf] | grind (splits := 20) [updateProf, Option.isSome]
theorem findNs_gs (nid : Nat) (l : List AaNamespace) (x : AaNamespace) (h : findNs nid l = some x) : x ∈ l ∧ (x.nsId == nid) := by
  induction l <;> first | grind [findNs] | grind (splits := 20) [findNs, Option.isSome]
theorem findNs_gn (nid : Nat) (l : List AaNamespace) (h : findNs nid l = none) : ∀ x ∈ l, ¬(x.nsId == nid) := by
  induction l <;> first | grind [findNs] | grind (splits := 20) [findNs, Option.isSome]
theorem findProf_gs (pid : Nat) (l : List AaProfile) (x : AaProfile) (h : findProf pid l = some x) : x ∈ l ∧ (x.profId == pid) := by
  induction l <;> first | grind [findProf] | grind (splits := 20) [findProf, Option.isSome]
theorem findProf_gn (pid : Nat) (l : List AaProfile) (h : findProf pid l = none) : ∀ x ∈ l, ¬(x.profId == pid) := by
  induction l <;> first | grind [findProf] | grind (splits := 20) [findProf, Option.isSome]
theorem noDupNs_n_hh (l : List AaNamespace) : (noDupNs l) ↔ (l.map (·.nsId)).Nodup := by
  induction l with
  | nil => simp [noDupNs]
  | cons a0 t ih => simp only [noDupNs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupProf_n_hh (l : List AaProfile) : (noDupProf l) ↔ (l.map (·.profId)).Nodup := by
  induction l with
  | nil => simp [noDupProf]
  | cons a0 t ih => simp only [noDupProf, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupNs_ap_id (a : AaNamespace) (l : List AaNamespace) (h : noDupNs l) (h2 : ∀ x ∈ l, x.nsId ≠ a.nsId) : noDupNs (l ++ [a]) := by
  rw [noDupNs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem noDupProf_ap_id (a : AaProfile) (l : List AaProfile) (h : noDupProf l) (h2 : ∀ x ∈ l, x.profId ≠ a.profId) : noDupProf (l ++ [a]) := by
  rw [noDupProf_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateProf_profId_s_hh (pid : Nat) (f : AaProfile → AaProfile) (l : List AaProfile) (hf_f : ∀ x, (f x).profId = x.profId) : ((updateProf pid f l).map (·.profId)).Sublist (l.map (·.profId)) := by
  induction l with
  | nil => simp [updateProf]
  | cons a0 t ih =>
    simp only [updateProf, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupProf_updateProf_id (pid : Nat) (f : AaProfile → AaProfile) (l : List AaProfile) (hf_f : ∀ x, (f x).profId = x.profId) (h : noDupProf l) : noDupProf (updateProf pid f l) := by
  rw [noDupProf_n_hh] at h ⊢; exact h.sublist (updateProf_profId_s_hh pid f l hf_f)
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
theorem noDupNs_AaNamespace_nsId_uq_hh (l : List AaNamespace) (hn : noDupNs l) (x y : AaNamespace) (hx : x ∈ l) (hy : y ∈ l) (e : x.nsId = y.nsId) : x = y := by
  rw [noDupNs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupProf_AaProfile_profId_uq_hh (l : List AaProfile) (hn : noDupProf l) (x y : AaProfile) (hx : x ∈ l) (hy : y ∈ l) (e : x.profId = y.profId) : x = y := by
  rw [noDupProf_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateProf_yw (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (x : AaProfile) (h : x ∈ updateProf pid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.profId = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateProf] at h
  | cons a0 t ih => simp only [updateProf] at h; grind
theorem updateProf_yz_hh (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (h : ∀ y ∈ l, y.profId ≠ pid0) : updateProf pid0 f0 l = l := by
  induction l with
  | nil => simp [updateProf]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateProf, *]
theorem updateProf_profId_yk_hh (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (hf : ∀ y, (f0 y).profId = y.profId) (hn : (l.map (·.profId)).Nodup) (x : AaProfile) (h : x ∈ updateProf pid0 f0 l) : (x ∈ l ∧ x.profId ≠ pid0) ∨ ∃ y ∈ l, y.profId = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateProf] at h
  | cons a0 t ih => have hz := updateProf_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateProf] at h; grind
theorem updateProf_findProf_fs (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (hf : ∀ y, (f0 y).profId = y.profId) : findProf pid0 (updateProf pid0 f0 l) = (findProf pid0 l).map f0 := by
  induction l with
  | nil => simp [updateProf, findProf]
  | cons a0 t ih => by_cases c : a0.profId = pid0 <;> simp [updateProf, findProf, c, hf, ih]
theorem updateProf_findProf_fo (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (j : Nat) (hf : ∀ y, (f0 y).profId = y.profId) (hj : j ≠ pid0) : findProf j (updateProf pid0 f0 l) = findProf j l := by
  induction l with
  | nil => simp [updateProf, findProf]
  | cons a0 t ih => by_cases c : a0.profId = pid0 <;> by_cases c2 : a0.profId = j <;> first | (simp [updateProf, findProf, c, c2, hf, ih]; done) | (simp [updateProf, findProf, c, c2, hf, ih] <;> simp_all; done) | grind [updateProf, findProf]
theorem updateProf_noDupProf_yi_hh (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (y : AaProfile) (hn : noDupProf l) (h : y ∈ l) : (y ∈ updateProf pid0 f0 l ∧ y.profId ≠ pid0) ∨ (f0 y ∈ updateProf pid0 f0 l ∧ y.profId = pid0) := by
  rw [noDupProf_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateProf_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.profId = pid0
      · exact Or.inr ⟨by simp [updateProf, c], c⟩
      · exact Or.inl ⟨by simp [updateProf, c], c⟩
    · by_cases c : a0.profId = pid0
      · have e : y.profId ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateProf, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateProf, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateProf, c, q.1], q.2⟩
grind_pattern updateProf_noDupProf_yi_hh => updateProf pid0 f0 l, y ∈ l
theorem updateProf_noDupProf_ye_hh (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (e x : AaProfile) (hf : ∀ y, (f0 y).profId = y.profId) (hn : noDupProf l) (hm : e ∈ l) (hk : e.profId = pid0) (h : x ∈ updateProf pid0 f0 l) : (x ∈ l ∧ x.profId ≠ pid0) ∨ x = f0 e := by
  have q := hn; rw [noDupProf_n_hh] at q
  rcases updateProf_profId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupProf_AaProfile_profId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateProf_noDupProf_ye_hh => x ∈ updateProf pid0 f0 l, e ∈ l
theorem updateProf_noDupProf_yk (pid0 : Nat) (f0 : AaProfile → AaProfile) (l : List AaProfile) (hf : ∀ y, (f0 y).profId = y.profId) (hn : noDupProf l) (x : AaProfile) (h : x ∈ updateProf pid0 f0 l) : (x ∈ l ∧ x.profId ≠ pid0) ∨ ∃ y ∈ l, y.profId = pid0 ∧ x = f0 y := by
  rw [noDupProf_n_hh] at hn; exact updateProf_profId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findNs_pk_hh (nid0 : Nat) (l : List AaNamespace) (e : AaNamespace) (h : findNs nid0 l = some e) : e ∈ l ∧ (e.nsId == nid0) := by
  induction l generalizing e with
  | nil => simp [findNs] at h
  | cons a0 t ih => first | grind [findNs] | (simp only [findNs] at h; (repeat' split at h) <;> grind)
grind_pattern findNs_pk_hh => findNs nid0 l, some e
theorem findNs_pk (nid0 : Nat) (l : List AaNamespace) (e : AaNamespace) (h : findNs nid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findNs] at h
  | cons a0 t ih => first | grind [findNs] | (simp only [findNs] at h; (repeat' split at h) <;> grind)
theorem findProf_pk_hh (pid0 : Nat) (l : List AaProfile) (e : AaProfile) (h : findProf pid0 l = some e) : e ∈ l ∧ (e.profId == pid0) := by
  induction l generalizing e with
  | nil => simp [findProf] at h
  | cons a0 t ih => first | grind [findProf] | (simp only [findProf] at h; (repeat' split at h) <;> grind)
grind_pattern findProf_pk_hh => findProf pid0 l, some e
theorem findProf_pk (pid0 : Nat) (l : List AaProfile) (e : AaProfile) (h : findProf pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findProf] at h
  | cons a0 t ih => first | grind [findProf] | (simp only [findProf] at h; (repeat' split at h) <;> grind)
--auto
theorem nf (i : Nat) (l : List AaNamespace) : (∀ n, findNs i l = some n → n ∈ l ∧ n.nsId = i) ∧ (findNs i l = none → ∀ n ∈ l, n.nsId ≠ i) := by
  induction l with
  | nil => exact ⟨fun n h => (by cases h), fun _ n m => (by cases m)⟩
  | cons a r ih =>
    simp only [findNs]; split
    · rename_i z; exact ⟨fun n h => by cases h; exact ⟨by simp, by simpa using z⟩, fun h => (by cases h)⟩
    · rename_i z; refine ⟨fun n h => ⟨List.mem_cons_of_mem _ (ih.1 n h).1, (ih.1 n h).2⟩, fun h n m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; intro e; exact z (by simp [e])
      · exact ih.2 h n m
theorem no (l : List AaNamespace) (h : noDupNs l) (n : AaNamespace) (m : n ∈ l) : findNs n.nsId l = some n := by
  induction l with
  | nil => cases m
  | cons a r ih =>
    simp only [findNs]; rcases List.mem_cons.1 m with m | m
    · rw [m, if_pos (by simp)]
    · rw [if_neg (by have := h.1 n m; simp only [beq_iff_eq]; exact fun e => this e.symm)]; exact ih h.2 m
theorem pf (i : Nat) (l : List AaProfile) : (∀ n, findProf i l = some n → n ∈ l ∧ n.profId = i) ∧ (findProf i l = none → ∀ n ∈ l, n.profId ≠ i) := by
  induction l with
  | nil => exact ⟨fun n h => (by cases h), fun _ n m => (by cases m)⟩
  | cons a r ih =>
    simp only [findProf]; split
    · rename_i z; exact ⟨fun n h => by cases h; exact ⟨by simp, by simpa using z⟩, fun h => (by cases h)⟩
    · rename_i z; refine ⟨fun n h => ⟨List.mem_cons_of_mem _ (ih.1 n h).1, (ih.1 n h).2⟩, fun h n m => ?_⟩
      rcases List.mem_cons.1 m with m | m
      · rw [m]; intro e; exact z (by simp [e])
      · exact ih.2 h n m
def E (x y : AaProfile) : Prop := x.profId = y.profId ∧ x.nsId = y.nsId ∧ x.isHat = y.isHat ∧ x.parentProf = y.parentProf
theorem er (x : AaProfile) : E x x := ⟨rfl, rfl, rfl, rfl⟩
theorem u1 (i : Nat) (w : AaMode) (l : List AaProfile) : ∀ x ∈ updateProf i (fun x => { x with mode := w }) l, ∃ y ∈ l, E x y ∧ (x.mode = y.mode ∨ (findProf i l = some y ∧ x.mode = w)) := by
  induction l with
  | nil => intro x m; cases m
  | cons a r ih =>
    simp only [updateProf, findProf]; split
    · intro x m; rcases List.mem_cons.1 m with m | m
      · subst m; exact ⟨a, by simp, er a, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨x, List.mem_cons_of_mem _ m, er x, Or.inl rfl⟩
    · intro x m; rcases List.mem_cons.1 m with m | m
      · subst m; exact ⟨x, by simp, er x, Or.inl rfl⟩
      · obtain ⟨y, a, b⟩ := ih x m; exact ⟨y, List.mem_cons_of_mem _ a, b⟩
theorem u2 (i : Nat) (w : AaMode) (l : List AaProfile) : ∀ y ∈ l, ∃ x ∈ updateProf i (fun x => { x with mode := w }) l, E x y := by
  induction l with
  | nil => intro x m; cases m
  | cons a r ih =>
    simp only [updateProf]; split
    · intro x m; rcases List.mem_cons.1 m with m | m
      · subst m; exact ⟨_, List.mem_cons_self, er x⟩
      · exact ⟨x, List.mem_cons_of_mem _ m, er x⟩
    · intro x m; rcases List.mem_cons.1 m with m | m
      · subst m; exact ⟨x, by simp, er x⟩
      · obtain ⟨y, a, b⟩ := ih x m; exact ⟨y, List.mem_cons_of_mem _ a, b⟩
theorem u3 (i : Nat) (w : AaMode) (l : List AaProfile) (h : noDupProf l) : noDupProf (updateProf i (fun x => { x with mode := w }) l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    simp only [updateProf]; split
    · exact ⟨h.1, h.2⟩
    · refine ⟨fun x m => ?_, ih h.2⟩; obtain ⟨y, m, e, _⟩ := u1 i w r x m; rw [e.1]; exact h.1 y m
theorem step_ok (s : AaState) (o : AaOp) (h0 : ValidAa s) : ValidAa (stepAa s o) := by
  have h := h0; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases o with
  | createNs i j =>
    simp only [stepAa]; rcases c1 : findNs i s.namespaces with _ | n <;> rcases c2 : findNs j s.namespaces with _ | p <;> try exact h0
    have a1 := (nf _ _).2 c1; obtain ⟨p1, p2⟩ := (nf _ _).1 _ c2; obtain ⟨r, r1, r2, r3⟩ := h3
    have L : ∀ n ∈ s.namespaces, n ∈ (⟨i, some j, p.depth + 1⟩ :: s.namespaces : List AaNamespace) := fun n m => List.mem_cons_of_mem _ m
    refine ⟨⟨a1, h1⟩, h2, ⟨r, L _ r1, r2, r3⟩, fun n m => ?_, fun q m => ?_, h6, h7, h8⟩
    · rcases List.mem_cons.1 m with m | m
      · subst m; exact ⟨fun e => absurd (r2.trans e.symm) (a1 r r1), fun _ => ⟨j, p, rfl, L _ p1, p2, rfl⟩⟩
      · refine ⟨(h4 n m).1, fun e => ?_⟩; obtain ⟨a, b, c, d, e⟩ := (h4 n m).2 e; exact ⟨a, b, c, L _ d, e⟩
    · obtain ⟨⟨n, a, b⟩, c⟩ := h5 q m; exact ⟨⟨n, L _ a, b⟩, c⟩
  | loadProfile i j w =>
    simp only [stepAa]; split
    · rename_i z
      cases c1 : findProf i s.profiles with
      | some p => rw [c1] at z; exact Bool.noConfusion (show false = true from z)
      | none => cases c2 : findNs j s.namespaces with
        | none => rw [c1, c2] at z; exact Bool.noConfusion (show false = true from z)
        | some n =>
          have a1 := (pf _ _).2 c1; obtain ⟨p1, p2⟩ := (nf _ _).1 _ c2
          have L : ∀ n ∈ s.profiles, n ∈ (⟨i, j, w, false, none⟩ :: s.profiles : List AaProfile) := fun n m => List.mem_cons_of_mem _ m
          refine ⟨h1, ⟨a1, h2⟩, h3, h4, fun q m => ?_, ?_, h7, fun a b c d => ?_⟩
          · rcases List.mem_cons.1 m with m | m
            · subst m; exact ⟨⟨n, p1, p2⟩, fun e => (by cases e)⟩
            · refine ⟨(h5 q m).1, fun e => ?_⟩; obtain ⟨a, b, c, d, e⟩ := (h5 q m).2 e; exact ⟨a, b, c, d, L _ e.1, e.2⟩
          · obtain ⟨a, b, c⟩ := h6; exact ⟨a, L _ b, c⟩
          · obtain ⟨a, b, c, d⟩ := h8 a b c d; exact ⟨a, b, L _ c, d⟩
    · exact h0
  | loadHat i j w =>
    simp only [stepAa]; rcases c1 : findProf i s.profiles with _ | n <;> rcases c2 : findProf j s.profiles with _ | p <;> try exact h0
    simp only []; split
    · rename_i z
      have z1 : p.isHat = false := by cases c : p.isHat with
        | false => rfl
        | true => rw [c] at z; exact Bool.noConfusion (show false = true from z)
      have z2 : w ≠ .unconfined := by intro e; subst e; rw [z1] at z; exact Bool.noConfusion (show false = true from z)
      have a1 := (pf _ _).2 c1; obtain ⟨p1, p2⟩ := (pf _ _).1 _ c2
      have L : ∀ n ∈ s.profiles, n ∈ (⟨i, p.nsId, w, true, some j⟩ :: s.profiles : List AaProfile) := fun n m => List.mem_cons_of_mem _ m
      refine ⟨h1, ⟨a1, h2⟩, h3, h4, fun q m => ?_, ?_, h7, fun a b c d => ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · subst m; exact ⟨(h5 p p1).1, fun _ => ⟨z2, j, rfl, p, L _ p1, p2, z1, rfl⟩⟩
        · refine ⟨(h5 q m).1, fun e => ?_⟩; obtain ⟨a, b, c, d, e⟩ := (h5 q m).2 e; exact ⟨a, b, c, d, L _ e.1, e.2⟩
      · obtain ⟨a, b, c⟩ := h6; exact ⟨a, L _ b, c⟩
      · obtain ⟨a, b, c, d⟩ := h8 a b c d; exact ⟨a, b, L _ c, d⟩
    · exact h0
  | setProfileMode i w =>
    simp only [stepAa]; rcases c1 : findProf i s.profiles with _ | p
    · exact h0
    · simp only []; split
      · rename_i z; have z := (Bool.and_eq_true_iff.1 z).2
        have z1 : p.isHat = true → w ≠ .unconfined := by intro a b; subst b; rw [a] at z; exact Bool.noConfusion (show false = true from z)
        have U := u2 i w s.profiles
        refine ⟨h1, u3 _ _ _ h2, h3, h4, fun q m => ?_, ?_, h7, fun a b c d => ?_⟩
        · obtain ⟨y, m, ⟨e1, e2, e3, e4⟩, g⟩ := u1 _ _ _ q m; refine ⟨by rw [e2]; exact (h5 y m).1, fun e => ?_⟩
          rw [e3] at e; obtain ⟨a, b, c, d, d1, d2, d3, d4⟩ := (h5 y m).2 e
          obtain ⟨x, x1, x2, x3, x4, x5⟩ := U d d1
          refine ⟨?_, b, by rw [e4]; exact c, x, x1, by rw [x2, d2], by rw [x4, d3], by rw [x3, d4, e2]⟩
          rcases g with g | ⟨g, k⟩
          · rw [g]; exact a
          · rw [c1] at g; cases g; rw [k]; exact z1 e
        · obtain ⟨a, b, c⟩ := h6; obtain ⟨x, x1, x2, _⟩ := U a b; exact ⟨x, x1, x2.trans c⟩
        · obtain ⟨a, b, c, d, e, f⟩ := h8 a b c d; obtain ⟨x, x1, x2, x3, x4, x5⟩ := U b c; exact ⟨a, x, x1, x2.trans d, x4.trans e, x5.trans f⟩
      · exact h0
  | changeProfile i =>
    simp only [stepAa]; split
    · exact h0
    · rename_i z
      have z : s.task.hatToken = none := by cases c : s.task.hatToken with
        | none => rfl
        | some t => rw [c] at z; exact absurd rfl z
      rcases c1 : findProf s.task.curProf s.profiles with _ | a <;> rcases c2 : findProf i s.profiles with _ | p <;> try exact h0
      simp only []; split
      · exact ⟨h1, h2, h3, h4, h5, ⟨p, (pf _ _).1 _ c2⟩, h7, fun a b c d => by rw [show s.task.hatToken = some a from c] at z; cases z⟩
      · exact h0
  | changeHatEnter i t =>
    simp only [stepAa]; split
    · rename_i z; have z := (Bool.and_eq_true_iff.1 z).2
      rcases c1 : findProf i s.profiles with _ | p
      · exact h0
      · simp only []; split
        · rename_i y; obtain ⟨y1, y2⟩ := Bool.and_eq_true_iff.1 y; obtain ⟨p1, p2⟩ := (pf _ _).1 _ c1
          refine ⟨h1, h2, h3, h4, h5, ⟨p, p1, p2⟩, ⟨fun e => (by cases e), fun e => (by cases e)⟩, fun a b c d => ?_⟩
          cases c; cases d; exact ⟨by simpa using z, p, p1, p2, y1, by simpa using y2⟩
        · exact h0
    · exact h0
  | changeHatExit t =>
    simp only [stepAa]; rcases c1 : s.task.hatToken with _ | a <;> rcases c2 : s.task.prevProf with _ | p <;> try exact h0
    simp only []; split
    · obtain ⟨_, b, b1, b2, b3, b4⟩ := h8 _ _ c1 c2; obtain ⟨_, d, d1, x, x1, x2, x3⟩ := (h5 b b1).2 b3
      rw [b4] at d1; cases d1
      exact ⟨h1, h2, h3, h4, h5, ⟨x, x1, x2⟩, ⟨fun _ => rfl, fun _ => rfl⟩, fun a b c d => (by cases c)⟩
    · exact h0
theorem an (s : AaState) (h : ValidAa s) (a : AaNamespace) (ha : a ∈ s.namespaces) (f : Nat) (c : AaNamespace) (hc : c ∈ s.namespaces) (d : c.depth < a.depth) : isNsAncestor s.namespaces f a.nsId c.nsId = false := by
  obtain ⟨h1, _, _, h4, _⟩ := h
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    simp only [isNsAncestor, no _ h1 c hc]; rw [if_neg]
    · rcases k : c.parentNs with _ | p
      · rfl
      · have z : c.nsId ≠ 0 := fun e => by have := ((h4 c hc).1 e).1; rw [k] at this; cases this
        obtain ⟨q, x, e1, e2, e3, e4⟩ := (h4 c hc).2 z; rw [k] at e1; cases e1; subst e3; exact ih x e2 (by omega)
    · simp only [beq_iff_eq]; intro e
      have a1 := no _ h1 a ha; have a2 := no _ h1 c hc; rw [e, a2] at a1; cases a1; omega
theorem ini : ValidAa initAa := by
  refine ⟨⟨fun _ m => (by cases m), trivial⟩, ⟨fun _ m => (by cases m), trivial⟩, ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩, fun n m => ?_, fun p m => ?_, ⟨_, List.mem_cons_self, rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, fun a b c d => (by cases c)⟩
  · have m := List.mem_singleton.1 m; subst m; exact ⟨fun _ => ⟨rfl, rfl⟩, fun e => absurd rfl e⟩
  · have m := List.mem_singleton.1 m; subst m; exact ⟨⟨_, List.mem_cons_self, rfl⟩, fun e => (by cases e)⟩
--nohint nf
--nohint no
--nohint pf
--nohint E
--nohint er
--nohint u1
--nohint u2
--nohint u3
--nohint an
--nohint ini



theorem run_ok (ops : List AaOp) : ∀ s, ValidAa s → ValidAa (runAa s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidAa (initAa ) := by
  first | (simp [ValidAa, initAa, validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk]; done) | grind [ValidAa, initAa, validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk] | (simp [ValidAa, initAa, validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk]; omega)
theorem reach_ok  (ops : List AaOp) : ValidAa (runAa (initAa ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runAa (initAa ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · rename_i s n p h m e
    have z : n.nsId ≠ 0 := fun k => by have := ((h.2.2.2.1 n m).1 k).1; rw [e] at this; cases this
    obtain ⟨q, x, e1, e2, e3, e4⟩ := (h.2.2.2.1 n m).2 z; rw [e] at e1; cases e1; subst e3; exact an s h n m _ x e2 (by omega)
  · (simp_all [validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, initAa, stepAa, runAa, ValidAa, aaWitnessTrace, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk]; done)
  · (simp_all [validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, initAa, stepAa, runAa, ValidAa, aaWitnessTrace, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk]; done)
  · (simp_all [validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, initAa, stepAa, runAa, ValidAa, aaWitnessTrace, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk]; done)
  · (simp_all [validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, initAa, stepAa, runAa, ValidAa, aaWitnessTrace, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk]; done)
  · (simp_all [validModeTransition, findNs, findProf, updateProf, noDupNs, noDupProf, isNsAncestor, initAa, stepAa, runAa, ValidAa, aaWitnessTrace, findNs_mem, findNs_none, findNs_isNone, findProf_mem, findProf_none, findProf_isNone, updateProf_mem, updateProf_same, updateProf_other, updateProf_length, findNs_gs, findNs_gn, findProf_gs, findProf_gn, noDupNs_ap_id, noDupProf_ap_id, noDupProf_updateProf_id, updateProf_yw, updateProf_findProf_fs, updateProf_findProf_fo, updateProf_noDupProf_yk, findNs_pk, findProf_pk]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
