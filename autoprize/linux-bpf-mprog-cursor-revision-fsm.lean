/-
  AutoPrize (autoprize.org), problem linux-bpf-mprog-cursor-revision-fsm
  Accepted 2026-12-31, proof id 59683, first solver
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
theorem noDupNat_removeId (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [removeId, noDupNat, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, noDupNat, removeId_mem, hasId_iff, Option.isSome]
theorem removeId_not (k : Nat) (l : List Nat) (h : noDupNat l) : k ∉ removeId k l := by
  induction l <;> first | grind [removeId, noDupNat, removeId_mem, hasId_iff] | grind (splits := 20) [removeId, noDupNat, removeId_mem, hasId_iff, Option.isSome]
theorem replaceId_len_le (oldPid newPid : Nat) (l : List Nat) : (replaceId oldPid newPid l).length ≤ l.length := by
  induction l <;> first | grind [replaceId] | grind (splits := 20) [replaceId, Option.isSome]
theorem replaceId_len_eq (oldPid newPid : Nat) (l : List Nat) : (replaceId oldPid newPid l).length = l.length := by
  induction l <;> first | grind [replaceId] | grind (splits := 20) [replaceId, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
theorem removeId_gm (pid : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeId pid l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_gk (pid : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == pid)) : x ∈ removeId pid l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem hasId_mt (k : Nat) (l : List Nat) : hasId k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_sub (k x : Nat) (l : List Nat) (h : x ∈ removeId k l) : x ∈ l := by
  induction l <;> first | grind [removeId] | grind (splits := 20) [removeId, Option.isSome]
theorem removeId_noDupNat_hr (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [removeId, noDupNat, hasId_mt, removeId_sub] | grind (splits := 20) [removeId, noDupNat, hasId_mt, removeId_sub, Option.isSome]
theorem hasId_app_or (x : Nat) (l m : List Nat) : hasId x (l ++ m) = (hasId x l || hasId x m) := by
  induction l <;> first | grind [hasId] | grind (splits := 20) [hasId, Option.isSome]
theorem removeId_hasId_z (k : Nat) (l : List Nat) (h : hasId k l = false) : removeId k l = l := by
  induction l <;> first | grind [removeId, hasId] | grind (splits := 20) [removeId, hasId, Option.isSome]
theorem removeId_hasId_r (k x : Nat) (l : List Nat) (h : hasId x l = false) : hasId x (removeId k l) = false := by
  induction l <;> first | grind [removeId, hasId] | grind (splits := 20) [removeId, hasId, Option.isSome]
theorem noDupNat_removeId_u (k : Nat) (l : List Nat) (h : noDupNat l) : noDupNat (removeId k l) := by
  induction l <;> first | grind [noDupNat, removeId, removeId_hasId_r] | grind (splits := 20) [noDupNat, removeId, removeId_hasId_r, Option.isSome]
theorem removeId_hasId_l (k : Nat) (l : List Nat) (h : noDupNat l) (h2 : hasId k l = true) : (removeId k l).length + 1 = l.length := by
  induction l <;> first | grind [noDupNat, removeId, hasId, removeId_hasId_z] | grind (splits := 20) [noDupNat, removeId, hasId, removeId_hasId_z, Option.isSome]
theorem hm (x : Nat) (l : List Nat) : hasId x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasId]
  | cons a t ih => simp only [hasId]; split <;> grind
theorem hf (x : Nat) (l : List Nat) : hasId x l = false ↔ x ∉ l := by
  rw [← hm, Bool.not_eq_true]
theorem nd (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, hf]
theorem ib (a p : Nat) (l : List Nat) (h : a ∈ l) : (insertBefore a p l).Perm (p :: l) := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [insertBefore]; split
    · exact List.Perm.refl _
    · rename_i e; simp at e
      have : a ∈ t := by rcases List.mem_cons.1 h with q | q; exact absurd q.symm e; exact q
      exact ((ih this).cons b).trans (List.Perm.swap _ _ _)
theorem ia (a p : Nat) (l : List Nat) (h : a ∈ l) : (insertAfter a p l).Perm (p :: l) := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    simp only [insertAfter]; split
    · exact List.Perm.swap _ _ _
    · rename_i e; simp at e
      have : a ∈ t := by rcases List.mem_cons.1 h with q | q; exact absurd q.symm e; exact q
      exact ((ih this).cons b).trans (List.Perm.swap _ _ _)
theorem rmm (o n x : Nat) (l : List Nat) (h : x ∈ replaceId o n l) : x = n ∨ x ∈ l := by
  induction l with
  | nil => simp [replaceId] at h
  | cons b t ih => simp only [replaceId] at h; split at h <;> grind
theorem rl (o n : Nat) (l : List Nat) : (replaceId o n l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [replaceId]; split <;> simp_all
theorem rn (o n : Nat) (l : List Nat) (hn : l.Nodup) (h : n ∉ l ∨ n = o) : (replaceId o n l).Nodup := by
  induction l with
  | nil => simp [replaceId]
  | cons b t ih =>
    rw [List.nodup_cons] at hn
    simp only [replaceId]; split
    · rename_i e; simp at e; rw [List.nodup_cons]; grind
    · rename_i e; simp at e; rw [List.nodup_cons]
      exact ⟨fun q => by rcases rmm _ _ _ _ q with q | q <;> grind, ih hn.2 (by grind)⟩
theorem dl (p : Nat) (l : List Nat) (h : p ∈ l) : (removeId p l).length + 1 = l.length := by
  induction l with
  | nil => simp at h
  | cons b t ih => simp only [removeId]; split <;> grind
theorem dm (p x : Nat) (l : List Nat) (h : x ∈ removeId p l) : x ∈ l := by
  induction l with
  | nil => simp [removeId] at h
  | cons b t ih => simp only [removeId] at h; split at h <;> grind
theorem dn (p : Nat) (l : List Nat) (hn : l.Nodup) : (removeId p l).Nodup := by
  induction l with
  | nil => simp [removeId]
  | cons b t ih =>
    rw [List.nodup_cons] at hn
    simp only [removeId]; split
    · exact hn.2
    · rw [List.nodup_cons]; exact ⟨fun q => hn.1 (dm _ _ _ q), ih hn.2⟩
theorem xb (a p : Nat) (l : List Nat) (h : a ∈ l) (hp : p ∉ l) : indexOf p (insertBefore a p l) + 1 = indexOf a (insertBefore a p l) := by
  induction l with
  | nil => simp at h
  | cons b t ih => simp only [insertBefore]; split <;> grind [indexOf]
theorem xa (a p : Nat) (l : List Nat) (h : a ∈ l) (hp : p ∉ l) : indexOf a (insertAfter a p l) + 1 = indexOf p (insertAfter a p l) := by
  induction l with
  | nil => simp at h
  | cons b t ih => simp only [insertAfter]; split <;> grind [indexOf]
theorem xr (o n : Nat) (l : List Nat) (h : o ∈ l) (hp : n ∉ l) : indexOf n (replaceId o n l) = indexOf o l ∧ n ∈ replaceId o n l := by
  induction l with
  | nil => simp at h
  | cons b t ih => simp only [replaceId]; split <;> grind [indexOf]
theorem ro (o n : Nat) (l : List Nat) (hl : l.Nodup) (h : o ≠ n) : o ∉ replaceId o n l := by
  induction l with
  | nil => simp [replaceId]
  | cons b t ih => rw [List.nodup_cons] at hl; simp only [replaceId]; split <;> grind
theorem step_ok (s : MprogState) (op : MprogOp) (h : ValidMprog s) : ValidMprog (stepMprog s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [nd] at h3
  simp only [stepMprog]; split
  · exact h0
  · cases op with
    | attachEnd p r =>
      dsimp only; split
      · exact h0
      · split
        · rename_i a b; rw [hm] at a
          refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
          · simp; omega
          · rw [nd]; have := (List.perm_append_singleton p s.progs).nodup_iff.2 (List.nodup_cons.2 ⟨a, h3⟩); exact this
          · omega
          · omega
          · simp; omega
        · exact h0
    | attachBefore p a r =>
      dsimp only; split
      · exact h0
      · split
        · exact h0
        · split
          · rename_i x y z; simp only [Bool.not_eq_true', Bool.not_eq_false] at y; rw [hm] at x y
            have q := ib a p _ y; have ql := q.length_eq; simp only [List.length_cons] at ql
            refine ⟨h1, ?_, (nd _).2 (q.nodup_iff.2 (List.nodup_cons.2 ⟨x, h3⟩)), ?_, ?_, ?_⟩ <;> dsimp only <;> omega
          · exact h0
    | attachAfter p a r =>
      dsimp only; split
      · exact h0
      · split
        · exact h0
        · split
          · rename_i x y z; simp only [Bool.not_eq_true', Bool.not_eq_false] at y; rw [hm] at x y
            have q := ia a p _ y; have ql := q.length_eq; simp only [List.length_cons] at ql
            refine ⟨h1, ?_, (nd _).2 (q.nodup_iff.2 (List.nodup_cons.2 ⟨x, h3⟩)), ?_, ?_, ?_⟩ <;> dsimp only <;> omega
          · exact h0
    | replaceProg o n r =>
      dsimp only; split
      · exact h0
      · split
        · exact h0
        · rename_i x y
          have q := rl o n s.progs
          refine ⟨h1, ?_, (nd _).2 (rn _ _ _ h3 ?_), ?_, ?_, ?_⟩ <;> (try dsimp only) <;> (try omega)
          by_cases e : n = o
          · exact Or.inr e
          · left; intro hh; apply y; simp [(hm _ _).2 hh]; exact fun c => e c.symm
    | detachProg p r =>
      dsimp only; split
      · exact h0
      · rename_i y; simp only [Bool.not_eq_true', Bool.not_eq_false] at y; rw [hm] at y
        have q := dl _ _ y
        refine ⟨h1, ?_, (nd _).2 (dn _ _ h3), ?_, ?_, ?_⟩ <;> dsimp only <;> omega
--nohint hm
--nohint hf
--nohint nd
--nohint ib
--nohint ia
--nohint rmm
--nohint rl
--nohint rn
--nohint dl
--nohint dm
--nohint dn
--nohint xb
--nohint xa
--nohint xr
--nohint ro


theorem run_ok (ops : List MprogOp) : ∀ s, ValidMprog s → ValidMprog (runMprog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxIn : Nat) : ValidMprog (initMprog maxIn) := by
  first | (simp [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done) | grind [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l] | (simp [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; omega)
theorem reach_ok (maxIn : Nat) (ops : List MprogOp) : ValidMprog (runMprog (initMprog maxIn) ops) := run_ok ops _ (init_ok maxIn)
grind_pattern reach_ok => runMprog (initMprog maxIn) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done) | grind [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l] | (simp [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; omega))
  · ((try simp only [stepMprog]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidMprog, stepMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
  · ((try simp only [stepMprog]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidMprog, stepMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
  · ((try simp only [stepMprog]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidMprog, stepMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
  · rename_i s p a h h1 h2 h3
    have y := (hm _ _).1 h2; have x := (hf _ _).1 h1
    have e : (stepMprog s (.attachBefore p a (some s.revision))).progs = insertBefore a p s.progs := by simp [stepMprog, opExpRev, revOk, h1, h2, h3]
    rw [e]; exact (ib _ _ _ y).length_eq
  · grind [ValidMprog, stepMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]
  · rename_i s p a h h1 h2 h3
    have y := (hm _ _).1 h2; have x := (hf _ _).1 h1
    have e : (stepMprog s (.attachBefore p a (some s.revision))).progs = insertBefore a p s.progs := by simp [stepMprog, opExpRev, revOk, h1, h2, h3]
    rw [e]; exact xb _ _ _ y x
  · rename_i s p a h h1 h2 h3
    have y := (hm _ _).1 h2; have x := (hf _ _).1 h1
    have e : (stepMprog s (.attachAfter p a (some s.revision))).progs = insertAfter a p s.progs := by simp [stepMprog, opExpRev, revOk, h1, h2, h3]
    rw [e]; exact (ia _ _ _ y).length_eq
  · grind [ValidMprog, stepMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]
  · rename_i s p a h h1 h2 h3
    have y := (hm _ _).1 h2; have x := (hf _ _).1 h1
    have e : (stepMprog s (.attachAfter p a (some s.revision))).progs = insertAfter a p s.progs := by simp [stepMprog, opExpRev, revOk, h1, h2, h3]
    rw [e]; exact xa _ _ _ y x
  · grind [ValidMprog, stepMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]
  · grind [ValidMprog, stepMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]
  · rename_i s o n h h1 h2
    have y := (hm _ _).1 h1; have x := (hf _ _).1 h2
    have ne : o ≠ n := fun q => x (q ▸ y)
    have e : (stepMprog s (.replaceProg o n (some s.revision))).progs = replaceId o n s.progs := by simp [stepMprog, opExpRev, revOk, h1, h2]
    rw [e]; exact (hf _ _).2 (ro _ _ _ ((nd _).1 h.2.2.1) ne)
  · rename_i s o n h h1 h2
    have y := (hm _ _).1 h1; have x := (hf _ _).1 h2
    have ne : o ≠ n := fun q => x (q ▸ y)
    have e : (stepMprog s (.replaceProg o n (some s.revision))).progs = replaceId o n s.progs := by simp [stepMprog, opExpRev, revOk, h1, h2]
    rw [e]; exact (hm _ _).2 (xr _ _ _ y x).2
  · rename_i s o n h h1 h2
    have y := (hm _ _).1 h1; have x := (hf _ _).1 h2
    have ne : o ≠ n := fun q => x (q ▸ y)
    have e : (stepMprog s (.replaceProg o n (some s.revision))).progs = replaceId o n s.progs := by simp [stepMprog, opExpRev, revOk, h1, h2]
    rw [e]; exact (xr _ _ _ y x).1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMprog]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (with_reducible apply run_ok; first | (simp [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done) | grind [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l] | (simp [ValidMprog, initMprog, hasId, noDupNat, indexOf, insertBefore, insertAfter, replaceId, removeId, revOk, opExpRev, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, replaceId_len_le, replaceId_len_eq, noDupNat_cat, removeId_gm, removeId_gk, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
