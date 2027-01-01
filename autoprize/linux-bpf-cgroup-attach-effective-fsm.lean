/-
  AutoPrize (autoprize.org), problem linux-bpf-cgroup-attach-effective-fsm
  Accepted 2026-12-31, proof id 59682, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeProg_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeProg k l) : x ∈ l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeProg k l).length + 1 = l.length := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeProg k l = l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeProg k l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem memProg_iff (k : Nat) (l : List Nat) : memProg k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memProg] | grind (splits := 20) [memProg, Option.isSome]
theorem memProg_gx (p : Nat) (l : List Nat) : memProg p l = true ↔ ∃ x ∈ l, ((x == p)) := by
  induction l <;> first | grind [memProg] | grind (splits := 20) [memProg, Option.isSome]
theorem removeProg_gm (p : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeProg p l) : x ∈ l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_gk (p : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == p)) : x ∈ removeProg p l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem memProg_mt (k : Nat) (l : List Nat) : memProg k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memProg] | grind (splits := 20) [memProg, Option.isSome]
theorem removeProg_sub (k x : Nat) (l : List Nat) (h : x ∈ removeProg k l) : x ∈ l := by
  induction l <;> first | grind [removeProg] | grind (splits := 20) [removeProg, Option.isSome]
theorem removeProg_distinctProgs_hr (k : Nat) (l : List Nat) (h : distinctProgs l) : distinctProgs (removeProg k l) := by
  induction l <;> first | grind [removeProg, distinctProgs, memProg_mt, removeProg_sub] | grind (splits := 20) [removeProg, distinctProgs, memProg_mt, removeProg_sub, Option.isSome]
theorem memProg_app_or (p : Nat) (l m : List Nat) : memProg p (l ++ m) = (memProg p l || memProg p m) := by
  induction l <;> first | grind [memProg] | grind (splits := 20) [memProg, Option.isSome]
theorem removeProg_memProg_z (k : Nat) (l : List Nat) (h : memProg k l = false) : removeProg k l = l := by
  induction l <;> first | grind [removeProg, memProg] | grind (splits := 20) [removeProg, memProg, Option.isSome]
theorem removeProg_memProg_r (k x : Nat) (l : List Nat) (h : memProg x l = false) : memProg x (removeProg k l) = false := by
  induction l <;> first | grind [removeProg, memProg] | grind (splits := 20) [removeProg, memProg, Option.isSome]
theorem distinctProgs_removeProg_u (k : Nat) (l : List Nat) (h : distinctProgs l) : distinctProgs (removeProg k l) := by
  induction l <;> first | grind [distinctProgs, removeProg, removeProg_memProg_r] | grind (splits := 20) [distinctProgs, removeProg, removeProg_memProg_r, Option.isSome]
theorem removeProg_memProg_l (k : Nat) (l : List Nat) (h : distinctProgs l) (h2 : memProg k l = true) : (removeProg k l).length + 1 = l.length := by
  induction l <;> first | grind [distinctProgs, removeProg, memProg, removeProg_memProg_z] | grind (splits := 20) [distinctProgs, removeProg, memProg, removeProg_memProg_z, Option.isSome]
theorem mp (p : Nat) (l : List Nat) : memProg p l = false ↔ p ∉ l := by
  induction l with
  | nil => simp [memProg]
  | cons a t ih => simp only [memProg, Bool.or_eq_false_iff, ih, List.mem_cons, not_or, beq_eq_false_iff_ne]; exact ⟨fun h => ⟨fun e => h.1 e.symm, h.2⟩, fun h => ⟨fun e => h.1 e.symm, h.2⟩⟩
theorem dp (l : List Nat) : distinctProgs l ↔ l.Nodup := by
  induction l with
  | nil => simp [distinctProgs]
  | cons a t ih => simp only [distinctProgs, ih, mp, List.nodup_cons]
theorem re (p : Nat) (l : List Nat) : removeProg p l = l.erase p := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeProg, List.erase_cons, ih]
theorem dr (p : Nat) (l : List Nat) (h : distinctProgs l) : distinctProgs (removeProg p l) := by
  rw [dp] at *; rw [re]; exact h.erase p
theorem lr (p : Nat) (l : List Nat) : (removeProg p l).length ≤ l.length := by
  rw [re]; exact List.length_erase_le
theorem da (p : Nat) (l : List Nat) (h : distinctProgs l) (h2 : ¬ memProg p l = true) : distinctProgs (l ++ [p]) := by
  rw [dp] at *; rw [Bool.not_eq_true, mp] at h2
  exact (List.perm_append_singleton p l).nodup_iff.2 (List.nodup_cons.2 ⟨h2, h⟩)
theorem step_ok (s : CgroupBpfState) (op : CgroupBpfOp) (h : ValidCgroupBpf s) : ValidCgroupBpf (stepCgroupBpf s op) := by
  have h0 := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  have M : maxMultiProgs = 64 := rfl
  cases op with
  | attachParent p m =>
    simp only [stepCgroupBpf]; split
    · exact h0
    · rename_i c1; split
      · exact h0
      · rename_i c2; split
        · rename_i c3; simp at c2 c3
          refine ⟨⟨rfl, trivial⟩, a2, fun q => by simp at q, a4, fun _ => Nat.le_refl _, a6, by dsimp only [List.length_singleton]; omega, a8, fun _ q => c2 q, rfl⟩
        · rename_i c3; split
          · exact h0
          · rename_i c4; simp at c4
            refine ⟨da _ _ a1 c1, a2, fun q => by simp at q, a4, fun q => absurd (c4.1.1.trans c4.1.2) q, a6, by simp; omega, a8, fun _ q => ?_, rfl⟩
            have := c4.1.1.trans c4.1.2; dsimp only at q; rw [this] at q; simp at q
  | attachChild p m =>
    simp only [stepCgroupBpf]; split
    · exact h0
    · rename_i c1; split
      · exact h0
      · rename_i c2; simp at c2; split
        · rename_i c3; simp at c3
          refine ⟨a1, ⟨rfl, trivial⟩, a3, fun q => by simp at q, a5, fun _ => Nat.le_refl _, a7, by dsimp only [List.length_singleton]; omega, fun q r => absurd r (c2 q), rfl⟩
        · rename_i c3; split
          · exact h0
          · rename_i c4; simp at c4
            refine ⟨a1, da _ _ a2 c1, a3, fun q => by simp at q, a5, fun q => absurd (c4.1.1.trans c4.1.2) q, a7, by simp; omega, fun q r => absurd r (c2 q), rfl⟩
  | detachParent p =>
    simp only [stepCgroupBpf]; split
    · exact h0
    · have l := lr p s.parentProgs
      refine ⟨dr _ _ a1, a2, fun q => ?_, a4, fun q => ?_, a6, by dsimp only; omega, a8, fun q r => ?_, rfl⟩
      · dsimp only at q ⊢; simp [q]
      · dsimp only at q ⊢; split at q
        · rename_i e; simp at e; simp [e]
        · have := a5 q; omega
      · dsimp only at q r ⊢; split at r
        · rename_i e; simp at e; exact absurd e q
        · refine a9 (fun e => q (by rw [e]; rfl)) r
  | detachChild p =>
    simp only [stepCgroupBpf]; split
    · exact h0
    · have l := lr p s.childProgs
      refine ⟨a1, dr _ _ a2, a3, fun q => ?_, a5, fun q => ?_, a7, by dsimp only; omega, fun q r => ?_, rfl⟩
      · dsimp only at q ⊢; simp [q]
      · dsimp only at q ⊢; split at q
        · rename_i e; simp at e; simp [e]
        · have := a6 q; omega
      · dsimp only; rw [a9 q r]; rfl
--nohint mp
--nohint dp
--nohint re
--nohint dr
--nohint lr
--nohint da


theorem run_ok (ops : List CgroupBpfOp) : ∀ s, ValidCgroupBpf s → ValidCgroupBpf (runCgroupBpf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidCgroupBpf (initCgroupBpf ) := by
  first | (simp [ValidCgroupBpf, initCgroupBpf, maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; done) | grind [ValidCgroupBpf, initCgroupBpf, maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l] | (simp [ValidCgroupBpf, initCgroupBpf, maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; omega)
theorem reach_ok  (ops : List CgroupBpfOp) : ValidCgroupBpf (runCgroupBpf (initCgroupBpf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runCgroupBpf (initCgroupBpf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCgroupBpf, initCgroupBpf, maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; done) | grind [ValidCgroupBpf, initCgroupBpf, maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l] | (simp [ValidCgroupBpf, initCgroupBpf, maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; omega))
  · (simp_all [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, initCgroupBpf, stepCgroupBpf, runCgroupBpf, ValidCgroupBpf, cgroupWitnessOps, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; done)
  · (simp_all [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, initCgroupBpf, stepCgroupBpf, runCgroupBpf, ValidCgroupBpf, cgroupWitnessOps, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; done)
  · (simp_all [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, initCgroupBpf, stepCgroupBpf, runCgroupBpf, ValidCgroupBpf, cgroupWitnessOps, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; done)
  · (simp_all [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, initCgroupBpf, stepCgroupBpf, runCgroupBpf, ValidCgroupBpf, cgroupWitnessOps, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; done)
  · (simp_all [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, initCgroupBpf, stepCgroupBpf, runCgroupBpf, ValidCgroupBpf, cgroupWitnessOps, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | rfl | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | rfl | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | rfl | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | rfl | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | rfl | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepCgroupBpf]) <;> (repeat' split) <;> first | rfl | grind [maxMultiProgs, memProg, removeProg, distinctProgs, computeEffective, removeProg_mem, removeProg_len, removeProg_len0, removeProg_memne, memProg_iff, memProg_gx, removeProg_gm, removeProg_gk, memProg_mt, removeProg_sub, removeProg_distinctProgs_hr, memProg_app_or, removeProg_memProg_z, removeProg_memProg_r, distinctProgs_removeProg_u, removeProg_memProg_l]))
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
  · decide +kernel
