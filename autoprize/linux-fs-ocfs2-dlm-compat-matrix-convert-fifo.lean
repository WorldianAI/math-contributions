/-
  AutoPrize (autoprize.org), problem linux-fs-ocfs2-dlm-compat-matrix-convert-fifo
  Accepted 2026-12-31, proof id 61199, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findLock_mem (k : Nat) (l : List DlmLock) (e : DlmLock) (h : findLock k l = some e) : e ∈ l ∧ e.lockId = k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_none (k : Nat) (l : List DlmLock) (h : findLock k l = none) : ∀ e ∈ l, e.lockId ≠ k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_isNone (k : Nat) (l : List DlmLock) (h : (findLock k l).isSome = false) : findLock k l = none := by
  induction l <;> first | grind [findLock, Option.isSome] | grind (splits := 20) [findLock, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem updateLock_len_le (lid : Nat) (fn : DlmLock → DlmLock) (l : List DlmLock) : (updateLock lid fn l).length ≤ l.length := by
  induction l <;> first | grind [updateLock] | grind (splits := 20) [updateLock, Option.isSome]
theorem updateLock_len_eq (lid : Nat) (fn : DlmLock → DlmLock) (l : List DlmLock) : (updateLock lid fn l).length = l.length := by
  induction l <;> first | grind [updateLock] | grind (splits := 20) [updateLock, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findLock_gs (lid : Nat) (l : List DlmLock) (x : DlmLock) (h : findLock lid l = some x) : x ∈ l ∧ (x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_gn (lid : Nat) (l : List DlmLock) (h : findLock lid l = none) : ∀ x ∈ l, ¬(x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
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
theorem updateLock_granted_s_hh (lid : Nat) (fn : DlmLock → DlmLock) (l : List DlmLock) (hf_fn : ∀ x, (fn x).granted = x.granted) : ((updateLock lid fn l).map (·.granted)).Sublist (l.map (·.granted)) := by
  induction l with
  | nil => simp [updateLock]
  | cons a0 t ih =>
    simp only [updateLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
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
theorem NoDupNat_DlmLock_lockId_uq_hh (l : List DlmLock) (hn : NoDupNat (l.map (·.lockId))) (x y : DlmLock) (hx : x ∈ l) (hy : y ∈ l) (e : x.lockId = y.lockId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_DlmLock_lockId_ax_hh (l : List DlmLock) (a : DlmLock) (hn : NoDupNat (l.map (·.lockId))) (h : ∀ y ∈ l, y.lockId ≠ a.lockId) : NoDupNat ((l ++ [a]).map (·.lockId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem updateLock_yw (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (x : DlmLock) (h : x ∈ updateLock lid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.lockId = lid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateLock] at h
  | cons a0 t ih => simp only [updateLock] at h; grind
theorem updateLock_yz_hh (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (h : ∀ y ∈ l, y.lockId ≠ lid0) : updateLock lid0 fn0 l = l := by
  induction l with
  | nil => simp [updateLock]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateLock, *]
theorem updateLock_lockId_yk_hh (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (hf : ∀ y, (fn0 y).lockId = y.lockId) (hn : (l.map (·.lockId)).Nodup) (x : DlmLock) (h : x ∈ updateLock lid0 fn0 l) : (x ∈ l ∧ x.lockId ≠ lid0) ∨ ∃ y ∈ l, y.lockId = lid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updateLock] at h
  | cons a0 t ih => have hz := updateLock_yz_hh lid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateLock] at h; grind
theorem updateLock_findLock_fs (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (hf : ∀ y, (fn0 y).lockId = y.lockId) : findLock lid0 (updateLock lid0 fn0 l) = (findLock lid0 l).map fn0 := by
  induction l with
  | nil => simp [updateLock, findLock]
  | cons a0 t ih => by_cases c : a0.lockId = lid0 <;> simp [updateLock, findLock, c, hf, ih]
theorem updateLock_findLock_fo (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (j : Nat) (hf : ∀ y, (fn0 y).lockId = y.lockId) (hj : j ≠ lid0) : findLock j (updateLock lid0 fn0 l) = findLock j l := by
  induction l with
  | nil => simp [updateLock, findLock]
  | cons a0 t ih => by_cases c : a0.lockId = lid0 <;> by_cases c2 : a0.lockId = j <;> first | (simp [updateLock, findLock, c, c2, hf, ih]; done) | (simp [updateLock, findLock, c, c2, hf, ih] <;> simp_all; done) | grind [updateLock, findLock]
theorem updateLock_NoDupNat_yi_hh (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (y : DlmLock) (hn : NoDupNat (l.map (·.lockId))) (h : y ∈ l) : (y ∈ updateLock lid0 fn0 l ∧ y.lockId ≠ lid0) ∨ (fn0 y ∈ updateLock lid0 fn0 l ∧ y.lockId = lid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateLock_yz_hh lid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.lockId = lid0
      · exact Or.inr ⟨by simp [updateLock, c], c⟩
      · exact Or.inl ⟨by simp [updateLock, c], c⟩
    · by_cases c : a0.lockId = lid0
      · have e : y.lockId ≠ lid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateLock, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateLock, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateLock, c, q.1], q.2⟩
grind_pattern updateLock_NoDupNat_yi_hh => updateLock lid0 fn0 l, y ∈ l
theorem updateLock_NoDupNat_ye_hh (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (e x : DlmLock) (hf : ∀ y, (fn0 y).lockId = y.lockId) (hn : NoDupNat (l.map (·.lockId))) (hm : e ∈ l) (hk : e.lockId = lid0) (h : x ∈ updateLock lid0 fn0 l) : (x ∈ l ∧ x.lockId ≠ lid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases updateLock_lockId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_DlmLock_lockId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateLock_NoDupNat_ye_hh => x ∈ updateLock lid0 fn0 l, e ∈ l
theorem updateLock_NoDupNat_yk (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (hf : ∀ y, (fn0 y).lockId = y.lockId) (hn : NoDupNat (l.map (·.lockId))) (x : DlmLock) (h : x ∈ updateLock lid0 fn0 l) : (x ∈ l ∧ x.lockId ≠ lid0) ∨ ∃ y ∈ l, y.lockId = lid0 ∧ x = fn0 y := by
  rw [NoDupNat_n_hh] at hn; exact updateLock_lockId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findLock_pk_hh (lid0 : Nat) (l : List DlmLock) (e : DlmLock) (h : findLock lid0 l = some e) : e ∈ l ∧ (e.lockId == lid0) := by
  induction l generalizing e with
  | nil => simp [findLock] at h
  | cons a0 t ih => first | grind [findLock] | (simp only [findLock] at h; (repeat' split at h) <;> grind)
grind_pattern findLock_pk_hh => findLock lid0 l, some e
theorem findLock_pk (lid0 : Nat) (l : List DlmLock) (e : DlmLock) (h : findLock lid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findLock] at h
  | cons a0 t ih => first | grind [findLock] | (simp only [findLock] at h; (repeat' split at h) <;> grind)
theorem updateLock_mp_hh (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) : updateLock lid0 fn0 l = l.map (fun y => (if y.lockId == lid0 then fn0 y else y)) := by
  induction l with
  | nil => rfl
  | cons a0 t ih => simp only [updateLock, List.map_cons, ih]
theorem updateLock_mp_e_hh (lid0 : Nat) (fn0 : DlmLock → DlmLock) (l : List DlmLock) (x : DlmLock) (h : x ∈ updateLock lid0 fn0 l) : ∃ y ∈ l, x = (if y.lockId == lid0 then fn0 y else y) := by
  rw [updateLock_mp_hh] at h; obtain ⟨y, y1, y2⟩ := List.mem_map.1 h; exact ⟨y, y1, y2.symm⟩
grind_pattern updateLock_mp_e_hh => x ∈ updateLock lid0 fn0 l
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
theorem pn (l r : List Nat) (h : l.Perm r) (g : NoDupNat r) : NoDupNat l := (nd _).2 ((h.pairwise_iff (fun h => Ne.symm h)).2 ((nd _).1 g))
theorem mc (a b : DlmMode) : modeCompat a b = modeCompat b a := by cases a <;> cases b <;> rfl
def R (a b : DlmMode) : Prop := modeCompat a b = true
theorem Rs {a b : DlmMode} (h : R a b) : R b a := by unfold R at *; rw [mc]; exact h
theorem pc (l : List DlmLock) : PairwiseCompat l ↔ (l.map (·.granted)).Pairwise R := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a t ih => rw [List.map_cons, List.pairwise_cons, ← ih]; refine and_congr_left fun _ => ⟨fun h x m => ?_, fun h x m => h _ (List.mem_map.2 ⟨x, m, rfl⟩)⟩
                   obtain ⟨y, m, q⟩ := List.mem_map.1 m; rw [← q]; exact h y m
theorem ff (i : Nat) (l : List DlmLock) (h : i ∉ l.map (·.lockId)) (f : DlmLock → DlmLock) : l.filter (·.lockId != i) = l ∧ updateLock i f l = l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h; obtain ⟨a1, a2⟩ := ih h.2; have z : ¬ a.lockId = i := fun e => h.1 e.symm
                   exact ⟨by rw [List.filter_cons, if_pos (by simp [z]), a1], by simp only [updateLock]; rw [if_neg (by simpa using z), a2]⟩
theorem fu (i : Nat) (l : List DlmLock) (p : DlmLock) (e : findLock i l = some p) (h : NoDupNat (l.map (·.lockId))) (f : DlmLock → DlmLock) : p.lockId = i ∧ l.Perm (p :: l.filter (·.lockId != i)) ∧ (updateLock i f l).Perm (f p :: l.filter (·.lockId != i)) := by
  induction l with
  | nil => cases e
  | cons a t ih =>
    simp only [findLock] at e; split at e
    · rename_i z; have z' : a.lockId = i := by simpa using z
      cases e; obtain ⟨a1, a2⟩ := ff i t (by rw [← z']; exact h.1) f; simp only [updateLock]; rw [List.filter_cons, if_neg (by simp [z']), if_pos z, a1, a2]; exact ⟨z', List.Perm.refl _, List.Perm.refl _⟩
    · rename_i z; have z' : a.lockId ≠ i := by simpa using z
      obtain ⟨a1, a2, a3⟩ := ih e h.2; simp only [updateLock]; rw [List.filter_cons, if_pos (by simp [z']), if_neg z]
      exact ⟨a1, (a2.cons a).trans (List.Perm.swap _ _ _), (a3.cons a).trans (List.Perm.swap _ _ _)⟩
theorem ca (m : DlmMode) (l : List DlmLock) (h : compatWithAll m l = true) : ∀ x ∈ l.map (·.granted), R m x := fun x k => by
  obtain ⟨y, k, q⟩ := List.mem_map.1 k; rw [← q]; exact List.all_eq_true.1 h y k
theorem mk (s : DlmLockres) (h : ValidDlm s) (G C B : List DlmLock) (n a b c d : Nat) (p : ((G ++ C ++ B).map (·.lockId)).Perm ((s.grantedQ ++ s.convertingQ ++ s.blockedQ).map (·.lockId))) (e : n = s.nextLockId) (q : ((G ++ C).map (·.granted)).Pairwise R) (h4 : ∀ l ∈ G, l.convertTo = none) (h5 : ∀ l ∈ C, l.convertTo ≠ none) (h6 : ∀ l ∈ B, l.granted = .nl ∧ l.convertTo ≠ none) : ValidDlm ⟨G, C, B, n, a, b, c, d⟩ := by
  refine ⟨pn _ _ p h.1, fun l m => ?_, (pc _).2 q, h4, h5, h6⟩
  obtain ⟨y, m, k⟩ := List.mem_map.1 (p.mem_iff.1 (List.mem_map.2 ⟨l, m, rfl⟩)); (try dsimp only); rw [e]; have := h.2.1 y m; (try dsimp only at k); omega
theorem step_ok (s : DlmLockres) (o : DlmOp) (h : ValidDlm s) : ValidDlm (stepDlm s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h; have q := (pc _).1 h3
  have nG : NoDupNat (s.grantedQ.map (·.lockId)) := ns _ _ h1 (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).map _)
  have fresh : s.nextLockId ∉ (s.grantedQ ++ s.convertingQ ++ s.blockedQ).map (·.lockId) := fun m => by obtain ⟨x, m, k⟩ := List.mem_map.1 m; have := h2 x m; (try dsimp only at k); omega
  cases o with
  | requestLock n r =>
    simp only [stepDlm]; split
    · rename_i z; simp only [Bool.and_eq_true, List.isEmpty_iff] at z; obtain ⟨⟨z1, z2⟩, z3⟩ := z
      rw [z1, z2] at h1 h2 fresh; rw [z1] at q; simp only [List.append_nil] at h1 h2 fresh q
      refine ⟨by (try dsimp only); rw [z1, z2]; simp only [List.append_nil, List.map_append]; exact na _ _ h1 fresh, fun l m => ?_, ?_, fun l m => ?_, h5, h6⟩
      · (try dsimp only at m); rw [z1, z2] at m; simp only [List.append_nil] at m; rcases List.mem_append.1 m with m | m
        · exact Nat.lt_succ_of_lt (h2 l m)
        · rw [List.mem_singleton.1 m]; exact Nat.lt_succ_self _
      · (try dsimp only); rw [z1, List.append_nil, pc, List.map_append]; exact List.pairwise_append.2 ⟨q, List.pairwise_singleton _ _, fun x m y k => by rw [List.mem_singleton.1 k]; exact Rs (ca _ _ z3 x m)⟩
      · rcases List.mem_append.1 m with m | m
        · exact h4 l m
        · rw [List.mem_singleton.1 m]
    · refine ⟨by (try dsimp only); rw [← List.append_assoc, List.map_append]; exact na _ _ h1 fresh, fun l m => ?_, h3, h4, h5, fun l m => ?_⟩
      · (try dsimp only at m); rw [← List.append_assoc] at m; rcases List.mem_append.1 m with m | m
        · exact Nat.lt_succ_of_lt (h2 l m)
        · rw [List.mem_singleton.1 m]; exact Nat.lt_succ_self _
      · rcases List.mem_append.1 m with m | m
        · exact h6 l m
        · rw [List.mem_singleton.1 m]; exact ⟨rfl, fun k => (by cases k)⟩
  | requestConvert i t =>
    simp only [stepDlm]; split
    · exact h
    · rename_i p e; split
      · exact h
      · obtain ⟨a1, a2, a3⟩ := fu i _ p e nG (fun x => { x with granted := t }); split
        · rename_i z; simp only [Bool.and_eq_true, List.isEmpty_iff] at z; rw [z.1, List.append_nil] at q
          have q2 := List.pairwise_cons.1 (((a2.map (·.granted)).pairwise_iff Rs).1 q)
          refine mk s h _ _ _ _ _ _ _ _ ?_ (by rfl) ?_ (fun l m => ?_) h5 h6
          · have c := (a2.map (·.lockId)); have d := (a3.map (·.lockId)); refine List.perm_iff_count.2 fun x => ?_; have c := c.count_eq x; have d := d.count_eq x; simp only [List.map_append, List.map_cons, List.count_append, List.count_cons] at c d ⊢; omega
          · rw [z.1, List.append_nil]; refine ((a3.map (·.granted)).pairwise_iff Rs).2 (List.pairwise_cons.2 ⟨fun x m => ?_, q2.2⟩); obtain ⟨y, m, k⟩ := List.mem_map.1 m; have m := List.mem_filter.1 m
            have w := List.all_eq_true.1 z.2 y m.1; have m2 := m.2; simp only [bne_iff_ne, ne_eq] at m2; rw [← k]; simp only [Bool.or_eq_true, beq_iff_eq] at w; exact w.resolve_left m2
          · rcases List.mem_cons.1 (a3.mem_iff.1 m) with m | m
            · rw [m]; exact h4 p (a2.mem_iff.2 (by simp))
            · exact h4 l (List.mem_filter.1 m).1
        · refine mk s h _ _ _ _ _ _ _ _ ?_ (by rfl) ?_ (fun l m => h4 l (List.mem_filter.1 m).1) (fun l m => ?_) h6
          · have c := (a2.map (·.lockId)); refine List.perm_iff_count.2 fun x => ?_; have c := c.count_eq x; simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at c ⊢; omega
          · refine (List.Perm.pairwise_iff Rs (List.perm_iff_count.2 fun x => ?_)).2 q; have c := (a2.map (·.granted)).count_eq x; simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at c ⊢; omega
          · rcases List.mem_append.1 m with m | m
            · exact h5 l m
            · rw [List.mem_singleton.1 m]; exact fun k => (by cases k)
  | unlockLock i =>
    simp only [stepDlm]; split
    · exact h
    · have S : (s.grantedQ.filter (·.lockId != i)).Sublist s.grantedQ := List.filter_sublist
      have S2 := S.append (List.Sublist.refl s.convertingQ); have S3 := S2.append (List.Sublist.refl s.blockedQ)
      exact ⟨ns _ _ h1 (S3.map _), fun l m => h2 l (S3.subset m), (pc _).2 (q.sublist (S2.map _)), fun l m => h4 l (S.subset m), h5, h6⟩
  | shuffleConvert =>
    simp only [stepDlm]; split
    · exact h
    · rename_i a r E; split
      · exact h
      · rename_i t e; split
        · rename_i z; have z := ca _ _ z; rw [E] at q h5
          have q2 : ((a :: (s.grantedQ ++ r)).map (·.granted)).Pairwise R := (List.Perm.pairwise_iff Rs ((List.perm_middle).map _)).1 q
          refine mk s h _ _ _ _ _ _ _ _ ?_ (by rfl) ?_ (fun l m => ?_) (fun l m => h5 l (List.mem_cons_of_mem _ m)) h6
          · rw [E]; refine List.perm_iff_count.2 fun x => ?_; simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega
          · have w : ((⟨a.lockId, a.nodeId, t, none⟩ :: (s.grantedQ ++ r)).map (·.granted)).Pairwise R := List.pairwise_cons.2 ⟨z, (List.pairwise_cons.1 q2).2⟩
            rw [List.append_assoc]; exact (List.Perm.pairwise_iff Rs ((List.perm_middle).map _)).2 w
          · rcases List.mem_append.1 m with m | m
            · exact h4 l m
            · rw [List.mem_singleton.1 m]
        · exact h
  | shuffleBlocked =>
    simp only [stepDlm]; split
    · exact h
    · rename_i y; have y : s.convertingQ = [] := by simpa using y
      split
      · exact h
      · rename_i a r E; split
        · exact h
        · rename_i t e; split
          · rename_i z; have z := ca _ _ z; rw [y, List.append_nil] at q; rw [E] at h6
            refine mk s h _ _ _ _ _ _ _ _ ?_ (by rfl) ?_ (fun l m => ?_) h5 (fun l m => h6 l (List.mem_cons_of_mem _ m))
            · rw [E]; refine List.perm_iff_count.2 fun x => ?_; simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega
            · rw [y, List.append_nil, List.map_append]; exact List.pairwise_append.2 ⟨q, List.pairwise_singleton _ _, fun x m y k => by rw [List.mem_singleton.1 k]; exact Rs (z x m)⟩
            · rcases List.mem_append.1 m with m | m
              · exact h4 l m
              · rw [List.mem_singleton.1 m]
          · exact h
theorem pf (l : List DlmLock) (h : (l.map (·.granted)).Pairwise R) (a b : DlmLock) (ha : a ∈ l) (hb : b ∈ l) (n : a ≠ b) : R a.granted b.granted := by
  induction l with
  | nil => cases ha
  | cons c t ih =>
    have q := List.pairwise_cons.1 h; rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact absurd (ha.trans hb.symm) n
    · rw [ha]; exact q.1 _ (List.mem_map.2 ⟨b, hb, rfl⟩)
    · rw [hb]; exact Rs (q.1 _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    · exact ih q.2 ha hb
theorem xn (m : DlmMode) (h : R .ex m) : m = .nl := by cases m <;> first | rfl | cases h
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint pn
--nohint mc
--nohint R
--nohint Rs
--nohint pc
--nohint ff
--nohint fu
--nohint ca
--nohint mk
--nohint pf
--nohint xn



theorem run_ok (ops : List DlmOp) : ∀ s, ValidDlm s → ValidDlm (runDlm s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDlm (initDlm ) := by
  first | (simp [ValidDlm, initDlm, NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done) | grind [ValidDlm, initDlm, NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk] | (simp [ValidDlm, initDlm, NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; omega)
theorem reach_ok  (ops : List DlmOp) : ValidDlm (runDlm (initDlm ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDlm (initDlm ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDlm, initDlm, NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done) | grind [ValidDlm, initDlm, NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk] | (simp [ValidDlm, initDlm, NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; omega))
  · ((try simp only [ValidDlm, stepDlm] at *); (repeat' split) <;> grind [Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, PairwiseCompat, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk, cases DlmMode])
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rename_i h a b c d; have := pf _ ((pc _).1 h.2.2.1) _ _ a b c; rw [d] at this; exact xn _ this
  · (simp_all [NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, initDlm, stepDlm, runDlm, PairwiseCompat, ValidDlm, dlmWitness, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done)
  · (simp_all [NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, initDlm, stepDlm, runDlm, PairwiseCompat, ValidDlm, dlmWitness, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done)
  · (simp_all [NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, initDlm, stepDlm, runDlm, PairwiseCompat, ValidDlm, dlmWitness, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done)
  · (simp_all [NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, initDlm, stepDlm, runDlm, PairwiseCompat, ValidDlm, dlmWitness, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done)
  · (simp_all [NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, initDlm, stepDlm, runDlm, PairwiseCompat, ValidDlm, dlmWitness, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done)
  · (simp_all [NoDupNat, modeCompat, findLock, updateLock, compatWithAll, compatWithOthers, initDlm, stepDlm, runDlm, PairwiseCompat, ValidDlm, dlmWitness, findLock_mem, findLock_none, findLock_isNone, NoDupNat_append, updateLock_len_le, updateLock_len_eq, NoDupNat_app, NoDupNat_cat, findLock_gs, findLock_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, updateLock_yw, updateLock_findLock_fs, updateLock_findLock_fo, updateLock_NoDupNat_yk, findLock_pk]; done)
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
