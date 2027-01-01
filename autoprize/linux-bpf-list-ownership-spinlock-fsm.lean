/-
  AutoPrize (autoprize.org), problem linux-bpf-list-ownership-spinlock-fsm
  Accepted 2026-12-31, proof id 59654, first solver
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
theorem removeId_hasId_len (k : Nat) (l : List Nat) (h : hasId k l = true) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [hasId, removeId] | grind (splits := 20) [hasId, removeId, Option.isSome]
theorem removeId_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeId k l = l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeId k l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem noDupId_removeId (k : Nat) (l : List Nat) (h : noDupId l) : noDupId (removeId k l) := by
  induction l <;> first | grind [removeId, noDupId, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, noDupId, removeId_mem, hasId_iff, Option.isSome]
theorem removeId_not (k : Nat) (l : List Nat) (h : noDupId l) : k ∉ removeId k l := by
  induction l <;> first | grind [removeId, noDupId, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, noDupId, removeId_mem, hasId_iff, Option.isSome]
theorem noDupId_cat (l m : List Nat) : noDupId (l ++ m) ↔ noDupId l ∧ noDupId m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupId, hasId_iff] | grind (splits := 20) [noDupId, hasId_iff, Option.isSome]
theorem allLtId_cat (k : Nat) (l m : List Nat) : allLtId k (l ++ m) ↔ allLtId k l ∧ allLtId k m := by
  induction l <;> first | grind [allLtId] | grind (splits := 20) [allLtId, Option.isSome]
theorem allLtId_removeId_p (k : Nat) (q : Nat) (l : List Nat) (h : allLtId k l) : allLtId k (removeId q l) := by
  induction l <;> first | grind [allLtId, removeId] | grind (splits := 20) [allLtId, removeId, Option.isSome]
theorem allLtId_mono (k j : Nat) (l : List Nat) (h : allLtId k l) (hj : k ≤ j) : allLtId j l := by
  induction l <;> first | grind [allLtId] | grind (splits := 20) [allLtId, Option.isSome]
theorem allLtId_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLtId k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLtId] | grind (splits := 20) [allLtId, Option.isSome]
theorem allLtId_gp (bound : Nat) (l : List Nat) : allLtId bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allLtId] | grind (splits := 20) [allLtId, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_sub (k x : Nat) (l : List Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_noDupId_hr (k : Nat) (l : List Nat) (h : noDupId l) : noDupId (removeId k l) := by
  induction l <;> first | grind [removeId, noDupId, hasId_mt, removeId_sub] | grind (splits := 20) [removeId, noDupId, hasId_mt, removeId_sub, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_hasId_z (k : Nat) (l : List Nat) (h : hasId k l = false) : removeId k l = l := by
  induction l <;> first | grind [removeId, hasId] | grind (splits := 20) [removeId, hasId, Option.isSome]
theorem removeId_hasId_r (k x : Nat) (l : List Nat) (h : hasId x l = false) : hasId x (removeId k l) = false := by
  induction l <;> first | grind [removeId, hasId] | grind (splits := 20) [removeId, hasId, Option.isSome]
theorem noDupId_removeId_u (k : Nat) (l : List Nat) (h : noDupId l) : noDupId (removeId k l) := by
  induction l <;> first | grind [noDupId, removeId, removeId_hasId_r] | grind (splits := 20) [noDupId, removeId, removeId_hasId_r, Option.isSome]
theorem removeId_hasId_l (k : Nat) (l : List Nat) (h : noDupId l) (h2 : hasId k l = true) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [noDupId, removeId, hasId, removeId_hasId_z] | grind (splits := 20) [noDupId, removeId, hasId, removeId_hasId_z, Option.isSome]
theorem hi (x : Nat) (l : List Nat) : hasId x l = false ↔ l.count x = 0 := by
  rw [List.count_eq_zero]
  induction l with
  | nil => simp [hasId]
  | cons a t ih => simp only [hasId, List.mem_cons, not_or]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih]; exact ⟨fun h => ⟨fun e => c e.symm, h⟩, fun h => h.2⟩
theorem ht (x : Nat) (l : List Nat) : hasId x l = true ↔ 0 < l.count x := by
  rw [← Bool.not_eq_false, hi]; omega
theorem nd (l : List Nat) : noDupId l ↔ ∀ a, l.count a ≤ 1 := by
  rw [← List.nodup_iff_count]
  induction l with
  | nil => simp [noDupId]
  | cons a t ih => simp only [noDupId, List.nodup_cons, ih, hi, List.count_eq_zero]
theorem dj (l m : List Nat) : disjointId l m ↔ ∀ a, l.count a = 0 ∨ m.count a = 0 := by
  induction l with
  | nil => simp [disjointId]
  | cons b t ih =>
    simp only [disjointId, hi, ih, List.count_cons]
    constructor
    · intro h a; have := h.2 a
      by_cases c : b = a
      · subst c; exact Or.inr h.1
      · simp [c]; exact this
    · intro h; refine ⟨?_, fun a => ?_⟩
      · have := h b; simp at this; exact this
      · have := h a; omega
theorem lt (b : Nat) (l : List Nat) : allLtId b l ↔ ∀ a, l.count a = 0 ∨ a < b := by
  have : allLtId b l ↔ ∀ x ∈ l, x < b := by induction l <;> simp_all [allLtId]
  rw [this]; exact ⟨fun h a => by by_cases c : a ∈ l
                                  · exact Or.inr (h a c)
                                  · exact Or.inl (List.count_eq_zero.2 c), fun h a ha => by
                                    rcases h a with h | h
                                    · exact absurd ha (List.count_eq_zero.1 h)
                                    · exact h⟩
theorem va (s : BpfListState) : ValidBpfList s ↔ (∀ a, s.owned.count a + s.nodes.count a + s.freed.count a ≤ 1 ∧ (s.owned.count a + s.nodes.count a + s.freed.count a = 0 ∨ a < s.nextId)) ∧ s.owned.length + s.nodes.length + s.freed.length = s.nextId ∧ s.freed.length = s.dropCount ∧ s.nodes.length + s.popCount = s.pushCount := by
  simp only [ValidBpfList, nd, dj, lt]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, r⟩
    refine ⟨fun a => ?_, r⟩
    have := a1 a; have := a2 a; have := a3 a; have := a4 a; have := a5 a; have := a6 a; have := a7 a; have := a8 a; have := a9 a
    omega
  · rintro ⟨h, r⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r⟩ <;> intro a <;> have := h a <;> omega
theorem rc (x : Nat) (l : List Nat) (h : hasId x l = true) : (removeId x l).length + 1 = l.length ∧ ∀ a, (removeId x l).count a + (if x == a then 1 else 0) = l.count a := by
  induction l with
  | nil => simp [hasId] at h
  | cons b t ih =>
    simp only [hasId] at h; simp only [removeId]
    split
    · rename_i c; simp at c; subst c; exact ⟨rfl, fun a => by rw [List.count_cons]⟩
    · rename_i c; rw [if_neg c] at h; have := ih h
      refine ⟨by simp only [List.length_cons]; omega, fun a => ?_⟩
      have := this.2 a; simp only [List.count_cons]; omega
theorem pl (l : List Nat) (x : Nat) : popLastId (l ++ [x]) = some (x, l) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t with
                   | nil => rfl
                   | cons b t => simp only [List.cons_append, popLastId] at ih ⊢; rw [ih]
theorem pe (l : List Nat) (x : Nat) (r : List Nat) (h : popLastId l = some (x, r)) : l = r ++ [x] := by
  rcases List.eq_nil_or_concat l with e | ⟨r2, y, e⟩
  · subst e; simp [popLastId] at h
  · subst e; simp only [List.concat_eq_append, pl] at h; simp at h; simp [h.1, h.2]
theorem step_ok (s : BpfListState) (op : BpfListOp) (h : ValidBpfList s) : ValidBpfList (stepBpfList s op) := by
  have h0 := h
  rw [va] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases op with
  | lock => exact ⟨h1, h2, h3, h4⟩
  | unlock => exact ⟨h1, h2, h3, h4⟩
  | objNew =>
    simp only [stepBpfList]
    refine ⟨fun a => ?_, ?_, h3, h4⟩
    · have := h1 a; (try dsimp only); rw [List.count_cons]
      by_cases c : s.nextId = a
      · subst c; simp; omega
      · have : (s.nextId == a) = false := by simpa using c
        rw [this]; simp; omega
    · (try dsimp only); simp only [List.length_cons]; omega
  | pushFront i =>
    simp only [stepBpfList]; split
    · rename_i c; rw [Bool.and_eq_true] at c; have r := rc _ _ c.2
      refine ⟨fun a => ?_, ?_, h3, ?_⟩
      · have := h1 a; have := r.2 a; (try dsimp only); rw [List.count_cons]; omega
      · (try dsimp only); simp only [List.length_cons]; omega
      · (try dsimp only); simp only [List.length_cons]; omega
    · exact ⟨h1, h2, h3, h4⟩
  | pushBack i =>
    simp only [stepBpfList]; split
    · rename_i c; rw [Bool.and_eq_true] at c; have r := rc _ _ c.2
      refine ⟨fun a => ?_, ?_, h3, ?_⟩
      · have := h1 a; have := r.2 a; (try dsimp only); rw [List.count_append, List.count_cons, List.count_nil]; omega
      · (try dsimp only); simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · (try dsimp only); simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · exact ⟨h1, h2, h3, h4⟩
  | popFront =>
    simp only [stepBpfList]; split
    · split
      · exact ⟨h1, h2, h3, h4⟩
      · rename_i x r e; rw [e] at h1 h2 h4
        simp only [List.length_cons] at h2 h4
        refine ⟨fun a => ?_, ?_, h3, ?_⟩
        · have := h1 a; (try dsimp only); rw [List.count_cons] at *; omega
        · (try dsimp only); simp only [List.length_cons]; omega
        · (try dsimp only); omega
    · exact ⟨h1, h2, h3, h4⟩
  | popBack =>
    simp only [stepBpfList]; split
    · split
      · exact ⟨h1, h2, h3, h4⟩
      · rename_i x r e; rw [pe _ _ _ e] at h1 h2 h4
        simp only [List.length_append, List.length_cons, List.length_nil] at h2 h4
        refine ⟨fun a => ?_, ?_, h3, ?_⟩
        · have := h1 a; (try dsimp only); rw [List.count_append, List.count_cons, List.count_nil] at this; rw [List.count_cons]; omega
        · (try dsimp only); simp only [List.length_cons]; omega
        · (try dsimp only); omega
    · exact ⟨h1, h2, h3, h4⟩
  | objDrop i =>
    simp only [stepBpfList]; split
    · rename_i c; have r := rc _ _ c
      refine ⟨fun a => ?_, ?_, ?_, h4⟩
      · have := h1 a; have := r.2 a; (try dsimp only); rw [List.count_cons]; omega
      · (try dsimp only); simp only [List.length_cons]; omega
      · (try dsimp only); simp only [List.length_cons]; omega
    · exact ⟨h1, h2, h3, h4⟩
theorem pp (s : BpfListState) (i : Nat) (h : s.locked = true) (h2 : hasId i s.owned = true) : stepBpfList (stepBpfList s (.pushBack i)) .popBack = { s with owned := i :: removeId i s.owned, pushCount := s.pushCount + 1, popCount := s.popCount + 1 } := by
  simp [stepBpfList, h, h2, pl]
--nohint hi
--nohint ht
--nohint nd
--nohint dj
--nohint lt
--nohint va
--nohint rc
--nohint pl
--nohint pe
--nohint pp


theorem run_ok (ops : List BpfListOp) : ∀ s, ValidBpfList s → ValidBpfList (runBpfList s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidBpfList (initBpfList ) := by
  first | (simp [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done) | grind [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l] | (simp [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; omega)
theorem reach_ok  (ops : List BpfListOp) : ValidBpfList (runBpfList (initBpfList ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runBpfList (initBpfList ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done) | grind [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l] | (simp [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; omega))
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · rename_i s i h h1
    have := ((va s).1 h).1 i; have h2 := (ht _ _).1 h1
    have : hasId i s.owned = false := (hi _ _).2 (by omega)
    simp [stepBpfList, this]
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupId, disjointId, allLtId, removeId, popLastId, initBpfList, stepBpfList, runBpfList, ValidBpfList, bpfListWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done)
  · rw [pp _ _ ‹_› ‹_›]
  · rw [pp _ _ ‹_› ‹_›]; simp [hasId]
  · grind [ValidBpfList, stepBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]
  · rw [pp _ _ ‹_› ‹_›]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepBpfList]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]))
  · (with_reducible apply run_ok; first | (simp [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; done) | grind [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l] | (simp [ValidBpfList, initBpfList, hasId, noDupId, disjointId, allLtId, removeId, popLastId, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupId_removeId, removeId_not, noDupId_cat, allLtId_cat, allLtId_removeId_p, allLtId_mono, allLtId_lt, allLtId_gp, hasId_mt, removeId_sub, removeId_noDupId_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupId_removeId_u, removeId_hasId_l]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
