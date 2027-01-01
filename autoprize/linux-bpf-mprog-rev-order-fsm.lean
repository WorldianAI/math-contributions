/-
  AutoPrize (autoprize.org), problem linux-bpf-mprog-rev-order-fsm
  Accepted 2026-12-31, proof id 59838, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeId_hasNat_len (k : Nat) (l : List Nat) (h : hasNat k l = true) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [hasNat, removeId] | grind (splits := 20) [hasNat, removeId, Option.isSome]
theorem removeId_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeId k l = l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeId k l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem noDupNat_removeId (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [removeId, noDupNat, removeId_mem, hasNat_iff] | grind (splits := 20) [removeId, noDupNat, removeId_mem, hasNat_iff, Option.isSome]
theorem removeId_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeId k l := by
  induction l <;> first | grind [removeId, noDupNat, removeId_mem, hasNat_iff] | grind (splits := 20) [removeId, noDupNat, removeId_mem, hasNat_iff, Option.isSome]
theorem allPosNat_mem (l : List Nat) (e : Nat) (h : allPosNat l) (hm : e ∈ l) : 1 ≤ e := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem allPosNat_append (l m : List Nat) : allPosNat (l ++ m) ↔ allPosNat l ∧ allPosNat m := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem replaceId_len_le (target newPid : Nat) (l : List Nat) : (replaceId target newPid l).length ≤ l.length := by
  induction l <;> first | grind [replaceId] | grind (splits := 20) [replaceId, Option.isSome]
theorem replaceId_len_eq (target newPid : Nat) (l : List Nat) : (replaceId target newPid l).length = l.length := by
  induction l <;> first | grind [replaceId] | grind (splits := 20) [replaceId, Option.isSome]
theorem allPosNat_cat (l m : List Nat) : allPosNat (l ++ m) ↔ allPosNat l ∧ allPosNat m := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem allPosNat_gp  (l : List Nat) (x : Nat) (h : allPosNat l) (hm : x ∈ l) : (1 ≤ x) := by
  induction l <;> first | grind [allPosNat] | grind (splits := 20) [allPosNat, Option.isSome]
theorem removeId_gm (pid : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeId pid l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_gk (pid : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == pid)) : x ∈ removeId pid l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeId_sub (k x : Nat) (l : List Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_noDupNat_hr (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [removeId, noDupNat, hasNat_mt, removeId_sub] | grind (splits := 20) [removeId, noDupNat, hasNat_mt, removeId_sub, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeId_hasNat_z (k : Nat) (l : List Nat) (h : hasNat k l = false) : removeId k l = l := by
  induction l <;> first | grind [removeId, hasNat] | grind (splits := 20) [removeId, hasNat, Option.isSome]
theorem removeId_hasNat_r (k x : Nat) (l : List Nat) (h : hasNat x l = false) : hasNat x (removeId k l) = false := by
  induction l <;> first | grind [removeId, hasNat] | grind (splits := 20) [removeId, hasNat, Option.isSome]
theorem noDupNat_removeId_u (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [noDupNat, removeId, removeId_hasNat_r] | grind (splits := 20) [noDupNat, removeId, removeId_hasNat_r, Option.isSome]
theorem removeId_hasNat_l (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : hasNat k l = true) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, removeId, hasNat, removeId_hasNat_z] | grind (splits := 20) [noDupNat, removeId, hasNat, removeId_hasNat_z, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
--w140
theorem hn (k : Nat) (l : List Nat) : (hasNat k l = false ↔ k ∉ l) ∧ (hasNat k l = true ↔ k ∈ l) := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, Ne.symm c]
theorem ndi (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, ih, (hn _ _).1, List.nodup_cons]
theorem po (l : List Nat) : allPosNat l ↔ ∀ x ∈ l, 1 ≤ x := by
  induction l with
  | nil => simp [allPosNat]
  | cons a t ih => simp [allPosNat, ih]
theorem ib (a p : Nat) (l : List Nat) (h : a ∈ l) : (insertBefore a p l).Perm (p :: l) ∧ (insertAfter a p l).Perm (p :: l) := by
  induction l with
  | nil => simp at h
  | cons b t ih => simp only [insertBefore, insertAfter]; split
                   · exact ⟨List.Perm.refl _, List.Perm.swap _ _ _⟩
                   · rename_i c; simp at c; have q := ih ((List.mem_cons.1 h).resolve_left (Ne.symm c)); exact ⟨(q.1.cons b).trans (List.Perm.swap _ _ _), (q.2.cons b).trans (List.Perm.swap _ _ _)⟩
theorem ri (k : Nat) (l : List Nat) (h : k ∈ l) : (removeId k l).Sublist l ∧ l.length = (removeId k l).length + 1 := by
  induction l with
  | nil => simp at h
  | cons b t ih => simp only [removeId]; split
                   · exact ⟨List.sublist_cons_self _ _, rfl⟩
                   · rename_i c; simp at c; have q := ih ((List.mem_cons.1 h).resolve_left (Ne.symm c)); exact ⟨q.1.cons_cons _, by simp [q.2]⟩
theorem rp (k p : Nat) (l : List Nat) : (replaceId k p l).length = l.length ∧ (∀ x ∈ replaceId k p l, x ∈ l ∨ x = p) ∧ (p ∉ l → l.Nodup → (replaceId k p l).Nodup) := by
  induction l with
  | nil => simp [replaceId]
  | cons b t ih => obtain ⟨a1, a2, a3⟩ := ih; simp only [replaceId]; split
                   · refine ⟨rfl, fun x hx => ?_, fun h1 h2 => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g <;> simp [g]
                     · simp at h1 h2 ⊢; exact ⟨h1.2, h2.2⟩
                   · refine ⟨by simp [a1], fun x hx => ?_, fun h1 h2 => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a2 x g with r | r <;> simp [r]
                     · simp only [List.mem_cons, not_or, List.nodup_cons] at h1 h2 ⊢; exact ⟨fun g => (a2 b g).elim h2.1 (fun e => h1.1 e.symm), a3 h1.2 h2.2⟩
theorem att (s : MprogState) (p : Nat) (l : List Nat) (h : ValidMprog s) (h1 : p ≠ 0) (h2 : hasNat p s.progs = false) (h3 : ¬ s.maxProgs ≤ s.progs.length) (h4 : l.Perm (p :: s.progs)) : ValidMprog { s with progs := l, revision := s.revision + 1, attached := s.attached + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have L := h4.length_eq; simp at L
  refine ⟨b1, by dsimp only; omega, by dsimp only; omega, (po _).2 fun x hx => ?_, (ndi _).2 (h4.nodup_iff.2 (List.nodup_cons.2 ⟨(hn _ _).1.1 h2, (ndi _).1 b5⟩)), by dsimp only; omega, by dsimp only; omega⟩
  rcases List.mem_cons.1 (h4.subset hx) with g | g
  · omega
  · exact (po _).1 b4 x g
theorem step_ok (s : MprogState) (op : MprogOp) (h : ValidMprog s) : ValidMprog (stepMprog s op) := by
  simp only [stepMprog]; split
  · exact h
  · split <;> split
    · exact h
    · rename_i c; simp at c; exact att s _ _ h c.1.1 c.1.2 (by omega) (List.Perm.refl _)
    · exact h
    · rename_i c; simp at c; exact att s _ _ h c.1.1 c.1.2 (by omega) List.perm_append_comm
    · exact h
    · rename_i c; simp at c; exact att s _ _ h c.1.1.1 c.1.1.2 (by omega) (ib _ _ _ ((hn _ _).2.1 c.1.2)).1
    · exact h
    · rename_i c; simp at c; exact att s _ _ h c.1.1.1 c.1.1.2 (by omega) (ib _ _ _ ((hn _ _).2.1 c.1.2)).2
    · exact h
    · rename_i t p _ c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have q := rp t p s.progs
      refine ⟨b1, by dsimp only; omega, by dsimp only; omega, (po _).2 fun x hx => ?_, (ndi _).2 (q.2.2 ((hn _ _).1.1 c.1.2) ((ndi _).1 b5)), by dsimp only; omega, by dsimp only; omega⟩
      rcases q.2.1 x hx with g | g
      · exact (po _).1 b4 x g
      · omega
    · exact h
    · rename_i p _ c; simp at c; obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h; have q := ri p s.progs ((hn _ _).2.1 c)
      exact ⟨b1, by dsimp only; omega, by dsimp only; omega, (po _).2 fun x hx => (po _).1 b4 x (q.1.subset hx), (ndi _).2 (((ndi _).1 b5).sublist q.1), by dsimp only; omega, by dsimp only; omega⟩

--nohint hn
--nohint ndi
--nohint po
--nohint ib
--nohint ri
--nohint rp
--nohint att
--nohint step_ok
theorem rq (k p : Nat) (l : List Nat) (h : k ≠ p) (hk : k ∈ l) (hn : l.Nodup) : k ∉ replaceId k p l ∧ p ∈ replaceId k p l := by
  induction l with
  | nil => simp at hk
  | cons b t ih => rw [List.nodup_cons] at hn; simp only [replaceId]; split
                   · rename_i c; simp at c; subst c; simp [h, hn.1]
                   · rename_i c; simp at c; have q := ih ((List.mem_cons.1 hk).resolve_left (Ne.symm c)) hn.2; simp [q, Ne.symm c]
theorem ac (a b x : Nat) (l : List Nat) (h : isAdjacent a b l = true) : isAdjacent a b (x :: l) = true := by
  cases l with
  | nil => simp [isAdjacent] at h
  | cons y t => simp only [isAdjacent]; split
                · rfl
                · exact h
theorem ib2 (a p : Nat) (l : List Nat) (h : a ∈ l) : isAdjacent p a (insertBefore a p l) = true ∧ isAdjacent a p (insertAfter a p l) = true := by
  induction l with
  | nil => simp at h
  | cons b t ih => simp only [insertBefore, insertAfter]; split
                   · rename_i c; simp at c; subst c; simp [isAdjacent]
                   · rename_i c; simp at c; have q := ih ((List.mem_cons.1 h).resolve_left (Ne.symm c)); exact ⟨ac _ _ _ _ q.1, ac _ _ _ _ q.2⟩


theorem run_ok (ops : List MprogOp) : ∀ s, ValidMprog s → ValidMprog (runMprog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidMprog (initMprog cap) := by
  first | (simp [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done) | grind [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2] | (simp [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; omega)
theorem reach_ok (cap : Nat) (ops : List MprogOp) : ValidMprog (runMprog (initMprog cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runMprog (initMprog cap) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done) | grind [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2] | (simp [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; omega))
  · (simp_all [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, initMprog, revMatches, stepMprog, runMprog, ValidMprog, mprogWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done)
  · (simp_all [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, initMprog, revMatches, stepMprog, runMprog, ValidMprog, mprogWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done)
  · (simp_all [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, initMprog, revMatches, stepMprog, runMprog, ValidMprog, mprogWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done)
  · (simp_all [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, initMprog, revMatches, stepMprog, runMprog, ValidMprog, mprogWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done)
  · (simp_all [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, initMprog, revMatches, stepMprog, runMprog, ValidMprog, mprogWitnessOps, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done)
  · grind [ValidMprog, stepMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]
  · rename_i s p k n h h1 h2 h3 h4
    have z : n ≠ 0 := by omega
    have k1 := (hn _ _).2.1 h4
    have q := rq k n s.progs (fun e => (hn _ _).1.1 h3 (e ▸ k1)) k1 ((ndi _).1 h.2.2.2.2.1)
    simp [stepMprog, revMatches, z, h3, h4]; exact (hn _ _).1.2 q.1
  · rename_i s p k n h h1 h2 h3 h4
    have z : n ≠ 0 := by omega
    have k1 := (hn _ _).2.1 h4
    have q := rq k n s.progs (fun e => (hn _ _).1.1 h3 (e ▸ k1)) k1 ((ndi _).1 h.2.2.2.2.1)
    simp [stepMprog, revMatches, z, h3, h4]; exact (hn _ _).2.2 q.2
  · grind [ValidMprog, stepMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]
  · grind [ValidMprog, stepMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]
  · grind [ValidMprog, stepMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]
  · rename_i s a p h h1 h2 h3 h4
    have z : p ≠ 0 := by omega
    simp [stepMprog, revMatches, z, h3, h4, Nat.not_le_of_lt h2]; exact (ib2 a p _ ((hn _ _).2.1 h4)).2
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]))
  · (with_reducible apply run_ok; first | (simp [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; done) | grind [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2] | (simp [ValidMprog, initMprog, hasNat, noDupNat, allPosNat, insertBefore, insertAfter, replaceId, removeId, isAdjacent, revMatches, hasNat_iff, hasNat_f, hasNat_app, removeId_hasNat_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, allPosNat_mem, allPosNat_append, replaceId_len_le, replaceId_len_eq, allPosNat_cat, noDupNat_cat, allPosNat_gp, removeId_gm, removeId_gk, hasNat_mt, removeId_sub, removeId_noDupNat_hr, hasNat_app_or, removeId_hasNat_z, removeId_hasNat_r, noDupNat_removeId_u, removeId_hasNat_l, rq, ac, ib2]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
