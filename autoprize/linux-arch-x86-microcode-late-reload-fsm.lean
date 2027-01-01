/-
  AutoPrize (autoprize.org), problem linux-arch-x86-microcode-late-reload-fsm
  Accepted 2026-12-31, proof id 59950, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem AllFalse_mem (l : List Bool) (e : Bool) (h : AllFalse l) (hm : e ∈ l) : e = false := by
  induction l <;> first | grind [AllFalse] | grind (splits := 20) [AllFalse, Option.isSome]
theorem AllFalse_append (l m : List Bool) : AllFalse (l ++ m) ↔ AllFalse l ∧ AllFalse m := by
  induction l <;> first | grind [AllFalse] | grind (splits := 20) [AllFalse, Option.isSome]
theorem AllFalse_cat (l m : List Bool) : AllFalse (l ++ m) ↔ AllFalse l ∧ AllFalse m := by
  induction l <;> first | grind [AllFalse] | grind (splits := 20) [AllFalse, Option.isSome]
theorem AllEqNat_cat (k : Nat) (l m : List Nat) : AllEqNat k (l ++ m) ↔ AllEqNat k l ∧ AllEqNat k m := by
  induction l <;> first | grind [AllEqNat] | grind (splits := 20) [AllEqNat, Option.isSome]
theorem AllEqNat_ge (k : Nat) (l : List Nat) (e : Nat) (h : AllEqNat k l) (hm : e ∈ l) : k ≤ e := by
  induction l <;> first | grind [AllEqNat] | grind (splits := 20) [AllEqNat, Option.isSome]
theorem AllGeNat_cat (k : Nat) (l m : List Nat) : AllGeNat k (l ++ m) ↔ AllGeNat k l ∧ AllGeNat k m := by
  induction l <;> first | grind [AllGeNat] | grind (splits := 20) [AllGeNat, Option.isSome]
theorem AllGeNat_ge (k : Nat) (l : List Nat) (e : Nat) (h : AllGeNat k l) (hm : e ∈ l) : k ≤ e := by
  induction l <;> first | grind [AllGeNat] | grind (splits := 20) [AllGeNat, Option.isSome]
theorem AllFalse_gp  (l : List Bool) (x : Bool) (h : AllFalse l) (hm : x ∈ l) : (x = false) := by
  induction l <;> first | grind [AllFalse] | grind (splits := 20) [AllFalse, Option.isSome]
theorem AllGeNat_gp (v : Nat) (l : List Nat) : AllGeNat v l ↔ ∀ x ∈ l, (v ≤ x) := by
  induction l <;> first | grind [AllGeNat] | grind (splits := 20) [AllGeNat, Option.isSome]
theorem allTrue_app_and  (l m : List Bool) : allTrue  (l ++ m) = (allTrue  l && allTrue  m) := by
  induction l <;> first | grind [allTrue] | grind (splits := 20) [allTrue, Option.isSome]
--w133
theorem rf (n : Nat) : AllFalse (List.replicate n false) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih⟩
theorem co (v z : Nat) (b : List Bool) : ∀ r, b.length = r.length → AllFalse b → AllEqNat v r → CpuRevCoherence v z b r := by
  induction b with
  | nil => intro r h _ _; cases r with
    | nil => trivial
    | cons _ _ => simp at h
  | cons a t ih => intro r h h1 h2; cases r with
    | nil => simp at h
    | cons c d => refine ⟨?_, ih d (by simpa using h) h1.2 h2.2⟩; rw [if_neg (by rw [h1.1]; simp)]; exact h2.1
theorem st (v z : Nat) (b : List Bool) : ∀ r k, CpuRevCoherence v z b r → CpuRevCoherence v z (setBool k true b) (setNat k z r) := by
  induction b with
  | nil => intro r k h; cases r with
    | nil => simp only [setBool, setNat]; trivial
    | cons _ _ => exact h.elim
  | cons a t ih => intro r k h; cases r with
    | nil => exact h.elim
    | cons c d => cases k with
      | zero => exact ⟨by simp, h.2⟩
      | succ k => exact ⟨h.1, ih d k h.2⟩
theorem ct (v z : Nat) (b : List Bool) : ∀ r, allTrue b = true → CpuRevCoherence v z b r → AllEqNat z r := by
  induction b with
  | nil => intro r _ h; cases r with
    | nil => trivial
    | cons _ _ => exact h.elim
  | cons a t ih => intro r e h; cases r with
    | nil => exact h.elim
    | cons c d => simp only [allTrue, Bool.and_eq_true] at e; refine ⟨?_, ih d e.2 h.2⟩; have := h.1; rw [if_pos e.1] at this; exact this
theorem eg (v : Nat) (r : List Nat) (h : AllEqNat v r) : AllGeNat v r := by
  induction r with
  | nil => trivial
  | cons a t ih => exact ⟨Nat.le_of_eq h.1.symm, ih h.2⟩
theorem sg (v z : Nat) (hz : v ≤ z) (r : List Nat) : ∀ k, AllGeNat v r → AllGeNat v (setNat k z r) := by
  induction r with
  | nil => intro k h; simp only [setNat]; exact h
  | cons a t ih => intro k h; cases k with
    | zero => exact ⟨hz, h.2⟩
    | succ k => exact ⟨h.1, ih k h.2⟩
theorem l1 (z : Nat) (r : List Nat) : ∀ k, (setNat k z r).length = r.length := by
  induction r with
  | nil => intro k; simp [setNat]
  | cons a t ih => intro k; cases k <;> simp [setNat, ih]
theorem l2 (z : Bool) (r : List Bool) : ∀ k, (setBool k z r).length = r.length := by
  induction r with
  | nil => intro k; simp [setBool]
  | cons a t ih => intro k; cases k <;> simp [setBool, ih]
theorem v1 (s : UcodeState) (r : Nat) (h : ValidUcode s) (e : (!s.rendezvousActive && s.stagedRev == none && decide (s.minRev < r)) = true) : ValidUcode { s with stagedRev := some r, stagedCount := s.stagedCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; simp at e; have q := b5 e.1.1; rw [e.1.2] at b8; simp at b8
  exact ⟨b1, b2, b3, fun _ => rfl, b5, fun x hx => (by cases hx; exact ⟨e.2, co _ _ _ _ (b3.trans b2.symm) q.1 q.2⟩), b7, by simp; omega⟩
theorem v2 (s : UcodeState) (h : ValidUcode s) (e : (!s.rendezvousActive && s.stagedRev.isSome) = true) : ValidUcode { s with rendezvousActive := true, appliedMask := List.replicate s.numCpus false } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; simp at e; have q := b5 e.1
  exact ⟨b1, b2, by simp, fun _ => e.2, fun g => (by cases g), fun x hx => ⟨(b6 x hx).1, co _ _ _ _ (by simp [b2]) (rf _) q.2⟩, b7, b8⟩
theorem v3 (s : UcodeState) (k r : Nat) (h : ValidUcode s) (e1 : s.rendezvousActive = true) (e2 : s.stagedRev = some r) : ValidUcode { s with cpuRevs := setNat k r s.cpuRevs, appliedMask := setBool k true s.appliedMask, cpuApplies := s.cpuApplies + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := b6 r e2
  exact ⟨b1, (l1 _ _ _).trans b2, (l2 _ _ _).trans b3, b4, fun g => absurd (g.symm.trans e1) (by simp), fun x hx => (by have z : x = r := by { have := hx.symm.trans e2; cases this; rfl }; rw [z]; exact ⟨q.1, st _ _ _ _ _ q.2⟩), sg _ _ (Nat.le_of_lt q.1) _ _ b7, b8⟩
theorem v4 (s : UcodeState) (r : Nat) (h : ValidUcode s) (e2 : s.stagedRev = some r) (e : (allTrue s.appliedMask && decide (s.minRev < r)) = true) : ValidUcode { s with rendezvousActive := false, stagedRev := none, minRev := r, appliedMask := List.replicate s.numCpus false, reloadCommits := s.reloadCommits + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have q := b6 r e2; simp only [Bool.and_eq_true] at e; have z := ct _ _ _ _ e.1 q.2; rw [e2] at b8; simp at b8
  exact ⟨b1, b2, by simp, fun g => (by cases g), fun _ => ⟨rf _, z⟩, fun x hx => (by cases hx), eg _ _ z, by simp; omega⟩
theorem v5 (s : UcodeState) (h : ValidUcode s) (e : (!s.rendezvousActive && s.stagedRev.isSome) = true) : ValidUcode { s with stagedRev := none, aborts := s.aborts + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; simp at e; rw [e.2] at b8; simp at b8
  exact ⟨b1, b2, b3, fun g => absurd (g.symm.trans e.1) (by simp), b5, fun x hx => (by cases hx), b7, by simp; omega⟩
--stepalt have q := v1 s _ hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v2 s hv0 (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v4 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v5 s hv0 (by assumption); first | exact q.1 | exact q.2

--nohint rf
--nohint co
--nohint st
--nohint ct
--nohint eg
--nohint sg
--nohint l1
--nohint l2
--nohint v1
--nohint v2
--nohint v3
--nohint v4
--nohint v5
theorem iz (n r : Nat) : ValidUcode (initUcode n r) := by
  have a : ∀ m, AllEqNat r (List.replicate m r) := by intro m; induction m with
                                                     | zero => trivial
                                                     | succ m ih => exact ⟨rfl, ih⟩
  exact ⟨by simp only [initUcode]; omega, by simp [initUcode], by simp [initUcode], by simp [initUcode], fun _ => ⟨rf _, a _⟩, by simp [initUcode], eg _ _ (a _), by simp [initUcode]⟩
--nohint iz
--genstep
theorem step_ok (s : UcodeState) (op : UcodeOp) (h : ValidUcode s) : ValidUcode (stepUcode s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ hv0 (by assumption)) | (exact v2 s hv0 (by assumption)) | (exact v3 s _ _ hv0 (by assumption) (by assumption)) | (exact v4 s _ hv0 (by assumption) (by assumption)) | (exact v5 s hv0 (by assumption)) | (simp only [ValidUcode] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence] | simp_all [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence] | skip)
--endgenstep


theorem run_ok (ops : List UcodeOp) : ∀ s, ValidUcode s → ValidUcode (runUcode s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List UcodeOp) : ∀ s : UcodeState, ValidUcode s → ValidUcode (runUcode s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b ops
    exact rz ops _ (iz a b)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | rfl | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | rfl | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | rfl | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | rfl | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | rfl | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | rfl | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepUcode]) <;> (repeat' split) <;> first | rfl | grind [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]))
  · grind [ValidUcode, stepUcode, getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]
  · grind [ValidUcode, stepUcode, getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]
  · grind [ValidUcode, stepUcode, getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]
  · grind [ValidUcode, stepUcode, getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]
  · grind [ValidUcode, stepUcode, getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]
  · (simp_all [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, initUcode, stepUcode, runUcode, ValidUcode, ucodeWitnessTrace, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]; done)
  · (simp_all [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, initUcode, stepUcode, runUcode, ValidUcode, ucodeWitnessTrace, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]; done)
  · (simp_all [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, initUcode, stepUcode, runUcode, ValidUcode, ucodeWitnessTrace, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]; done)
  · (simp_all [getBool, setBool, setNat, allTrue, AllFalse, AllEqNat, AllGeNat, CpuRevCoherence, initUcode, stepUcode, runUcode, ValidUcode, ucodeWitnessTrace, AllFalse_mem, AllFalse_append, AllFalse_cat, AllEqNat_cat, AllEqNat_ge, AllGeNat_cat, AllGeNat_ge, AllFalse_gp, AllGeNat_gp, allTrue_app_and]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
