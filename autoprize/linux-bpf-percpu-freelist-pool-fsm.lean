/-
  AutoPrize (autoprize.org), problem linux-bpf-percpu-freelist-pool-fsm
  Accepted 2026-12-31, proof id 60195, first solver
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
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasId_iff] | grind (splits := 20) [noDupNat, hasId_iff, Option.isSome]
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
theorem hasId_m_hh (k : Nat) (l : List Nat) : hasId k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasId]
  | cons a0 t ih => simp only [hasId]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasId_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasId_m_hh]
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
--auto
theorem hm (x : Nat) (l : List Nat) : hasId x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [hasId]
  | cons a t ih => simp only [hasId, List.mem_cons]; split
                   · rename_i c; have c : a = x := by simpa using c
                     simp [c]
                   · rename_i c; have c : ¬ a = x := by simpa using c
                     rw [ih]; exact ⟨Or.inr, fun z => z.resolve_left (fun e => c e.symm)⟩
theorem nn (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, ← hm, Bool.not_eq_true]
def RR (cs : List (List Nat)) (x : Nat) (cs' : List (List Nat)) : Prop := (flattenCpus cs).Perm (x :: flattenCpus cs') ∧ cs'.length = cs.length ∧ sumCpuLens cs = sumCpuLens cs' + 1
theorem po (cs : List (List Nat)) (x : Nat) : ∀ i cs', popCpuAt i cs = some (x, cs') → RR cs x cs' := by
  induction cs with
  | nil => intro i cs' h; cases h
  | cons c t ih =>
    intro i cs' h; simp only [popCpuAt] at h; split at h
    · split at h
      · cases h
      · cases h; exact ⟨List.Perm.refl _, rfl, by simp only [sumCpuLens, List.length_cons]; omega⟩
    · split at h
      · cases h
      · rename_i e; cases h; obtain ⟨a, b, d⟩ := ih _ _ e
        exact ⟨(a.append_left c).trans List.perm_middle, by simp only [List.length_cons, b], by simp only [sumCpuLens]; omega⟩
theorem st (cs : List (List Nat)) (s x : Nat) (cs' : List (List Nat)) (r : Nat) : ∀ o, stealAux cs s o r = some (x, cs') → RR cs x cs' := by
  induction r with
  | zero => intro o h; cases h
  | succ r ih => intro o h; simp only [stealAux] at h; split at h
                 · rename_i e; rw [h] at e; exact po _ _ _ _ e
                 · exact ih _ h
theorem pu (cs : List (List Nat)) (n : Nat) : ∀ i, i < cs.length → (flattenCpus (pushCpuAt i n cs)).Perm (n :: flattenCpus cs) ∧ (pushCpuAt i n cs).length = cs.length ∧ sumCpuLens (pushCpuAt i n cs) = sumCpuLens cs + 1 := by
  induction cs with
  | nil => intro i h; cases h
  | cons c t ih =>
    intro i h; simp only [pushCpuAt]; split
    · exact ⟨List.Perm.refl _, rfl, by simp only [sumCpuLens, List.length_cons]; omega⟩
    · rename_i e; have e : ¬ i = 0 := by simpa using e
      rw [List.length_cons] at h; obtain ⟨a, b, d⟩ := ih (i - 1) (by omega)
      exact ⟨(a.append_left c).trans List.perm_middle, by simp only [List.length_cons, b], by simp only [sumCpuLens]; omega⟩
theorem ri (x : Nat) (l : List Nat) (h : hasId x l = true) : l.Perm (x :: removeId x l) := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [hasId] at h; simp only [removeId]; split at h
                   · rename_i c; rw [if_pos c]; have c : a = x := by simpa using c
                     rw [c]
                   · rename_i c; rw [if_neg c]; exact ((ih h).cons a).trans (List.Perm.swap _ _ _)
theorem pp (s : FreelistState) (h : ValidFreelist s) (x : Nat) (cs : List (List Nat)) (r : RR s.cpus x cs) : noDupNat (x :: (s.inUse ++ s.extralist ++ flattenCpus cs)) := by
  have q := h.2.1; rw [nn] at q ⊢; exact (((r.1.append_left (s.inUse ++ s.extralist)).trans List.perm_middle).nodup_iff).1 q
theorem px (s : FreelistState) (h : ValidFreelist s) (x : Nat) (r : List Nat) (e : s.extralist = x :: r) : noDupNat (x :: (s.inUse ++ r ++ flattenCpus s.cpus)) := by
  have q := h.2.1; unfold allNodes at q; rw [nn] at q ⊢; rw [e] at q; exact ((List.perm_middle.append_right (flattenCpus s.cpus)).nodup_iff).1 q
theorem pq (s : FreelistState) (h : ValidFreelist s) (x i : Nat) (e : hasId x s.inUse = true) (l : i < s.cpus.length) : noDupNat (removeId x s.inUse ++ s.extralist ++ flattenCpus (pushCpuAt i x s.cpus)) := by
  have q := h.2.1; unfold allNodes at q; rw [nn] at q ⊢
  have a := ((pu s.cpus x i l).1.append_left (removeId x s.inUse ++ s.extralist)).trans List.perm_middle
  have b := ((ri x _ e).append_right s.extralist).append_right (flattenCpus s.cpus)
  exact (a.nodup_iff).2 ((b.nodup_iff).1 q)
theorem me (n : Nat) : (mkEmptyCpus n).length = n ∧ flattenCpus (mkEmptyCpus n) = [] ∧ sumCpuLens (mkEmptyCpus n) = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih => exact ⟨congrArg (· + 1) ih.1, ih.2.1, by simp only [mkEmptyCpus, sumCpuLens, ih.2.2]; rfl⟩
theorem pf (s : FreelistState) (c : Nat) (e : s.extralist = []) (z : sumCpuLens s.cpus = 0) : stepFreelist s (.popCpu c) = { s with popFails := s.popFails + 1 } := by
  simp only [stepFreelist]; split
  · rename_i q; have := (po _ _ _ _ q).2.2; omega
  · split
    · rename_i q; have := (st _ _ _ _ _ _ q).2.2; omega
    · rw [e]
theorem ii (n : Nat) : ValidFreelist (initFreelist n) := by
  have m := me (max 1 n); refine ⟨by simp only [initFreelist, m.1]; omega, ?_, ?_, rfl⟩
  · show noDupNat (flattenCpus (mkEmptyCpus (max 1 n))); rw [m.2.1]; trivial
  · simp only [initFreelist, m.2.2]; rfl
--nohint hm
--nohint nn
--nohint RR
--nohint po
--nohint st
--nohint pu
--nohint ri
--nohint pp
--nohint px
--nohint pq
--nohint me
--nohint pf
--nohint ii

set_option maxHeartbeats 0 in
theorem step_ok (s : FreelistState) (op : FreelistOp) (h : ValidFreelist s) : ValidFreelist (stepFreelist s op) := by
  have hv0 := h
  simp only [ValidFreelist] at h
  cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFreelist]); (repeat' apply And.intro)))
  · omega
  · grind [hasId, noDupNat, flattenCpus, allNodes, hasId_iff, hasId_f, hasId_app, noDupNat_cat, hasId_mt, hasId_app_or]
  · grind [hasId, flattenCpus, sumCpuLens, allNodes, hasId_iff, hasId_f, hasId_app, hasId_mt, hasId_app_or]
  · omega
  · rename_i e; have := (po _ _ _ _ e).2.1; have := h.1; omega
  · rename_i e; exact (pp s h _ _ (po _ _ _ _ e)).1
  · rename_i e; exact (pp s h _ _ (po _ _ _ _ e)).2
  · rename_i e; have := (po _ _ _ _ e).2.2; have := h.2.2.1; simp only [List.length_cons]; omega
  · omega
  · rename_i e; have := (st _ _ _ _ _ _ e).2.1; have := h.1; omega
  · rename_i e; exact (pp s h _ _ (st _ _ _ _ _ _ e)).1
  · rename_i e; exact (pp s h _ _ (st _ _ _ _ _ _ e)).2
  · rename_i e; have := (st _ _ _ _ _ _ e).2.2; have := h.2.2.1; simp only [List.length_cons]; omega
  · omega
  · omega
  · rename_i e; exact (px s h _ _ e).1
  · rename_i e; exact (px s h _ _ e).2
  · grind [sumCpuLens, popCpuAt, stealAux]
  · omega
  · rename_i c x _; have := (pu s.cpus x _ (Nat.mod_lt c h.1)).2.1; have := h.1; omega
  · rename_i c x e; exact pq s h x _ (by simpa using e) (Nat.mod_lt c h.1)
  · rename_i c x e; have := (pu s.cpus x _ (Nat.mod_lt c h.1)).2.2; have a := (ri x s.inUse (by simpa using e)).length_eq; simp only [List.length_cons] at a; have := h.2.2.1; omega
  · omega
theorem run_ok (ops : List FreelistOp) : ∀ s, ValidFreelist s → ValidFreelist (runFreelist s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ii _)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · rename_i s c h e z; rw [pf s c e z]
  · rename_i s c h e z; rw [pf s c e z]; exact e
  · rename_i s c h e z; rw [pf s c e z]
  · rename_i s c h e z; rw [pf s c e z]
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (simp_all [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, initFreelist, stepFreelist, runFreelist, ValidFreelist, freelistWitnessOps, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFreelist]) <;> (repeat' split) <;> first | rfl | grind [hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]))
  · (with_reducible apply run_ok; first | (simp [ValidFreelist, initFreelist, hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; done) | grind [ValidFreelist, initFreelist, hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l] | (simp [ValidFreelist, initFreelist, hasId, noDupNat, removeId, mkEmptyCpus, flattenCpus, sumCpuLens, pushCpuAt, popCpuAt, stealAux, allNodes, hasId_iff, hasId_f, hasId_app, removeId_hasId_len, removeId_mem, removeId_len, removeId_len0, removeId_memne, noDupNat_removeId, removeId_not, noDupNat_cat, hasId_mt, removeId_sub, removeId_noDupNat_hr, hasId_app_or, removeId_hasId_z, removeId_hasId_r, noDupNat_removeId_u, removeId_hasId_l]; omega))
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
