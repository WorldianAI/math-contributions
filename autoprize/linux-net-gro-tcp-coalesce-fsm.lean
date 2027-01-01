/-
  AutoPrize (autoprize.org), problem linux-net-gro-tcp-coalesce-fsm
  Accepted 2026-12-31, proof id 60204, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFlow_mem (k : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow k l = some e) : e ∈ l ∧ e.flowId = k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_none (k : Nat) (l : List GroFlow) (h : findFlow k l = none) : ∀ e ∈ l, e.flowId ≠ k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_isNone (k : Nat) (l : List GroFlow) (h : (findFlow k l).isSome = false) : findFlow k l = none := by
  induction l <;> first | grind [findFlow, Option.isSome] | grind (splits := 20) [findFlow, Option.isSome, Option.isSome]
theorem sumSegs_findFlow_le (k : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow k l = some e) : (e.segCount) ≤ sumSegs l := by
  induction l <;> first | grind [findFlow, sumSegs] | grind (splits := 20) [findFlow, sumSegs, Option.isSome]
theorem sumFlowBytes_findFlow_le (k : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow k l = some e) : (e.totalLen) ≤ sumFlowBytes l := by
  induction l <;> first | grind [findFlow, sumFlowBytes] | grind (splits := 20) [findFlow, sumFlowBytes, Option.isSome]
theorem sumSegs_removeFlow (k : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow k l = some e) : sumSegs (removeFlow k l) + (e.segCount) = sumSegs l := by
  induction l <;> first | grind [findFlow, removeFlow, sumSegs] | grind (splits := 20) [findFlow, removeFlow, sumSegs, Option.isSome]
theorem sumFlowBytes_removeFlow (k : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow k l = some e) : sumFlowBytes (removeFlow k l) + (e.totalLen) = sumFlowBytes l := by
  induction l <;> first | grind [findFlow, removeFlow, sumFlowBytes] | grind (splits := 20) [findFlow, removeFlow, sumFlowBytes, Option.isSome]
theorem removeFlow_len (k : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow k l = some e) : (removeFlow k l).length + 1 = l.length := by
  induction l <;> first | grind [findFlow, removeFlow] | grind (splits := 20) [findFlow, removeFlow, Option.isSome]
theorem removeFlow_mem (k : Nat) (l : List GroFlow) (x : GroFlow) (h : x ∈ removeFlow k l) : x ∈ l := by
  induction l <;> first | grind [removeFlow] | grind (splits := 20) [removeFlow, Option.isSome]
theorem sumSegs_append (l m : List GroFlow) : sumSegs (l ++ m) = sumSegs l + sumSegs m := by
  induction l <;> first | grind [sumSegs] | grind (splits := 20) [sumSegs, Option.isSome]
theorem sumFlowBytes_append (l m : List GroFlow) : sumFlowBytes (l ++ m) = sumFlowBytes l + sumFlowBytes m := by
  induction l <;> first | grind [sumFlowBytes] | grind (splits := 20) [sumFlowBytes, Option.isSome]
theorem replaceFlow_len_le (nf : GroFlow) (l : List GroFlow) : (replaceFlow nf l).length ≤ l.length := by
  induction l <;> first | grind [replaceFlow] | grind (splits := 20) [replaceFlow, Option.isSome]
theorem replaceFlow_len_eq (nf : GroFlow) (l : List GroFlow) : (replaceFlow nf l).length = l.length := by
  induction l <;> first | grind [replaceFlow] | grind (splits := 20) [replaceFlow, Option.isSome]
theorem findFlow_gs (fid : Nat) (l : List GroFlow) (x : GroFlow) (h : findFlow fid l = some x) : x ∈ l ∧ (x.flowId == fid) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_gn (fid : Nat) (l : List GroFlow) (h : findFlow fid l = none) : ∀ x ∈ l, ¬(x.flowId == fid) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem removeFlow_gm (fid : Nat) (l : List GroFlow) (x : GroFlow) (h : x ∈ removeFlow fid l) : x ∈ l := by
  induction l <;> first | grind [removeFlow] | grind (splits := 20) [removeFlow, Option.isSome]
theorem removeFlow_gk (fid : Nat) (l : List GroFlow) (x : GroFlow) (h : x ∈ l) (hc : ¬(x.flowId == fid)) : x ∈ removeFlow fid l := by
  induction l <;> first | grind [removeFlow] | grind (splits := 20) [removeFlow, Option.isSome]
theorem removeFlow_findFlow_gl (fid : Nat) (l : List GroFlow) (h : (findFlow fid l).isSome = true) : (removeFlow fid l).length + 1 = l.length := by
  induction l <;> first | grind [removeFlow, findFlow, Option.isSome] | grind (splits := 20) [removeFlow, findFlow, Option.isSome, Option.isSome]
theorem allFlowValid_gp (maxS maxB : Nat) (l : List GroFlow) : allFlowValid maxS maxB l ↔ ∀ x ∈ l, (1 ≤ x.segCount ∧ x.segCount ≤ maxS ∧ x.segCount ≤ x.totalLen ∧ x.totalLen ≤ maxB) := by
  induction l <;> first | grind [allFlowValid] | grind (splits := 20) [allFlowValid, Option.isSome]
theorem sumSegs_app_add  (l m : List GroFlow) : sumSegs  (l ++ m) = sumSegs  l + sumSegs  m := by
  induction l <;> first | grind [sumSegs] | grind (splits := 20) [sumSegs, Option.isSome]
theorem sumFlowBytes_app_add  (l m : List GroFlow) : sumFlowBytes  (l ++ m) = sumFlowBytes  l + sumFlowBytes  m := by
  induction l <;> first | grind [sumFlowBytes] | grind (splits := 20) [sumFlowBytes, Option.isSome]
theorem replaceFlow_flowId_s_hh (nf : GroFlow) (l : List GroFlow) : ((replaceFlow nf l).map (·.flowId)).Sublist (l.map (·.flowId)) := by
  induction l with
  | nil => simp [replaceFlow]
  | cons a0 t ih =>
    simp only [replaceFlow, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem removeFlow_flowId_s_hh (fid : Nat) (l : List GroFlow) : ((removeFlow fid l).map (·.flowId)).Sublist (l.map (·.flowId)) := by
  induction l with
  | nil => simp [removeFlow]
  | cons a0 t ih =>
    simp only [removeFlow, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem sumSegs_findFlow_fle  (k0 : Nat) (l0 : List GroFlow) (e0 : GroFlow) (h : findFlow k0 l0 = some e0) : e0.segCount ≤ sumSegs l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; split at h
    · cases h; simp only [sumSegs]; omega
    · have := ih h; simp only [sumSegs]; omega
theorem sumSegs_removeFlow_frm  (k0 : Nat) (l0 : List GroFlow) (e0 : GroFlow) (h : findFlow k0 l0 = some e0) : sumSegs (removeFlow k0 l0) + e0.segCount = sumSegs l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; simp only [removeFlow]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumSegs]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumSegs]; omega
theorem sumFlowBytes_findFlow_fle  (k0 : Nat) (l0 : List GroFlow) (e0 : GroFlow) (h : findFlow k0 l0 = some e0) : e0.totalLen ≤ sumFlowBytes l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; split at h
    · cases h; simp only [sumFlowBytes]; omega
    · have := ih h; simp only [sumFlowBytes]; omega
theorem sumFlowBytes_removeFlow_frm  (k0 : Nat) (l0 : List GroFlow) (e0 : GroFlow) (h : findFlow k0 l0 = some e0) : sumFlowBytes (removeFlow k0 l0) + e0.totalLen = sumFlowBytes l0 := by
  induction l0 with
  | nil => simp [findFlow] at h
  | cons a0 t0 ih =>
    simp only [findFlow] at h; simp only [removeFlow]; split at h
    · rename_i c; cases h; simp only [c, if_true, sumFlowBytes]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, sumFlowBytes]; omega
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
theorem findFlow_pk_hh (fid0 : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow fid0 l = some e) : e ∈ l ∧ (e.flowId == fid0) := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
grind_pattern findFlow_pk_hh => findFlow fid0 l, some e
theorem findFlow_pk (fid0 : Nat) (l : List GroFlow) (e : GroFlow) (h : findFlow fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
theorem sumSegs_ml_hh  (l : List GroFlow) (e : GroFlow) (h : e ∈ l) : sumSegs  [e] ≤ sumSegs  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumSegs]; omega
                    · have := ih g; simp only [sumSegs] at *; omega
grind_pattern sumSegs_ml_hh => sumSegs  l, e ∈ l
theorem sumFlowBytes_ml_hh  (l : List GroFlow) (e : GroFlow) (h : e ∈ l) : sumFlowBytes  [e] ≤ sumFlowBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumFlowBytes]; omega
                    · have := ih g; simp only [sumFlowBytes] at *; omega
grind_pattern sumFlowBytes_ml_hh => sumFlowBytes  l, e ∈ l
theorem removeFlow_rz_hh (fid0 : Nat) (l : List GroFlow) (h : ∀ y ∈ l, y.flowId ≠ fid0) : removeFlow fid0 l = l := by
  induction l with
  | nil => simp [removeFlow]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeFlow, *]
theorem removeFlow_rk_hh (fid0 : Nat) (l : List GroFlow) (hn : (l.map (·.flowId)).Nodup) (x : GroFlow) : x ∈ removeFlow fid0 l ↔ x ∈ l ∧ x.flowId ≠ fid0 := by
  induction l with
  | nil => simp [removeFlow]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeFlow_rz_hh fid0 t; have hm : ∀ y ∈ t, y.flowId ≠ a0.flowId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.flowId = fid0
    · have w := hz (by rw [← c]; exact hm); simp [removeFlow, c, w]; grind
    · simp [removeFlow, c, i]; grind
theorem sumSegs_removeFlow_rm_hh  (fid0 : Nat) (l : List GroFlow) (e : GroFlow) (hn : (l.map (·.flowId)).Nodup) (hm : e ∈ l) (hk : e.flowId = fid0) : sumSegs  (removeFlow fid0 l) + sumSegs  [e] = sumSegs  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeFlow_rz_hh fid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeFlow, sumSegs, w, hk]; try omega
    · have := i g; have c : ¬ (a0.flowId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeFlow, sumSegs, c] at *; omega
theorem sumFlowBytes_removeFlow_rm_hh  (fid0 : Nat) (l : List GroFlow) (e : GroFlow) (hn : (l.map (·.flowId)).Nodup) (hm : e ∈ l) (hk : e.flowId = fid0) : sumFlowBytes  (removeFlow fid0 l) + sumFlowBytes  [e] = sumFlowBytes  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeFlow_rz_hh fid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeFlow, sumFlowBytes, w, hk]; try omega
    · have := i g; have c : ¬ (a0.flowId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeFlow, sumFlowBytes, c] at *; omega
theorem List_length_removeFlow_rm_hh  (fid0 : Nat) (l : List GroFlow) (e : GroFlow) (hn : (l.map (·.flowId)).Nodup) (hm : e ∈ l) (hk : e.flowId = fid0) : List.length  (removeFlow fid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeFlow_rz_hh fid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeFlow, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.flowId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeFlow, List.length_cons, c] at *; omega
theorem replaceFlow_vm (nf0 : GroFlow) (l : List GroFlow) (x : GroFlow) (h : x ∈ replaceFlow nf0 l) : x ∈ l ∨ x = nf0 := by
  induction l with
  | nil => simp [replaceFlow] at h
  | cons a0 t ih => simp only [replaceFlow] at h; grind
theorem sumSegs_removeFlow_lx_hh  (fid0 : Nat) (l : List GroFlow) : sumSegs  (removeFlow fid0 l) ≤ sumSegs  l := by
  induction l with
  | nil => simp [removeFlow, sumSegs]
  | cons a0 t ih => simp only [removeFlow, sumSegs]; (repeat' split) <;> simp_all [sumSegs] <;> omega
grind_pattern sumSegs_removeFlow_lx_hh => sumSegs  (removeFlow fid0 l)
theorem sumFlowBytes_removeFlow_lx_hh  (fid0 : Nat) (l : List GroFlow) : sumFlowBytes  (removeFlow fid0 l) ≤ sumFlowBytes  l := by
  induction l with
  | nil => simp [removeFlow, sumFlowBytes]
  | cons a0 t ih => simp only [removeFlow, sumFlowBytes]; (repeat' split) <;> simp_all [sumFlowBytes] <;> omega
grind_pattern sumFlowBytes_removeFlow_lx_hh => sumFlowBytes  (removeFlow fid0 l)
--auto
theorem hh (i : Nat) (l : List GroFlow) : (findFlow i l = none ↔ i ∉ l.map (·.flowId)) ∧ ∀ f, findFlow i l = some f → f.flowId = i := by
  induction l with
  | nil => exact ⟨by simp [findFlow], fun f h => by cases h⟩
  | cons a t ih =>
    simp only [findFlow, List.map_cons, List.mem_cons, not_or]; split
    · rename_i c; have c : a.flowId = i := by simpa using c
      exact ⟨⟨fun h => (by cases h), fun h => absurd c.symm h.1⟩, fun f h => (by cases h; exact c)⟩
    · rename_i c; have c : ¬ a.flowId = i := by simpa using c
      exact ⟨ih.1.trans ⟨fun h => ⟨fun e => c e.symm, h⟩, fun h => h.2⟩, ih.2⟩
theorem hz (i : Nat) (l : List GroFlow) : hasFlow i l = false ↔ i ∉ l.map (·.flowId) := by
  rw [← (hh i l).1, hasFlow]; cases findFlow i l <;> simp
theorem nd (l : List GroFlow) : flowsDistinct l ↔ (l.map (·.flowId)).Nodup := by
  induction l with
  | nil => simp [flowsDistinct]
  | cons a t ih => simp only [flowsDistinct, List.map_cons, List.nodup_cons, ih, hz]
theorem rp (n f : GroFlow) (l : List GroFlow) (h : findFlow n.flowId l = some f) : (replaceFlow n l).map (·.flowId) = l.map (·.flowId) ∧ sumSegs (replaceFlow n l) + f.segCount = sumSegs l + n.segCount ∧ sumFlowBytes (replaceFlow n l) + f.totalLen = sumFlowBytes l + n.totalLen ∧ findFlow n.flowId (replaceFlow n l) = some n := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [findFlow] at h; simp only [replaceFlow]; split at h
    · rename_i c; cases h; rw [if_pos c]; have d : f.flowId = n.flowId := by simpa using c
      exact ⟨by simp only [List.map_cons, d], by simp only [sumSegs]; omega, by simp only [sumFlowBytes]; omega, by simp only [findFlow]; rw [if_pos (by simp)]⟩
    · rename_i c; rw [if_neg c]; obtain ⟨p, q, r, s⟩ := ih h
      exact ⟨by simp only [List.map_cons, p], by simp only [sumSegs]; omega, by simp only [sumFlowBytes]; omega, by simp only [findFlow]; rw [if_neg c]; exact s⟩
theorem rm (i : Nat) (l : List GroFlow) : (removeFlow i l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeFlow]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons₂ _
theorem ap (l : List GroFlow) (n : GroFlow) (h : flowsDistinct l) (g : findFlow n.flowId l = none) : flowsDistinct (l ++ [n]) := by
  rw [nd] at h ⊢; rw [List.map_append, List.map_cons, List.map_nil, (List.perm_append_singleton _ _).nodup_iff, List.nodup_cons]; exact ⟨(hh _ _).1.1 g, h⟩
theorem r1 (s : GroState) (h : ValidGro s) (i : Nat) (f : GroFlow) (g : findFlow i s.flows = some f) (n : GroFlow) (e : n.flowId = i) : flowsDistinct (replaceFlow n s.flows) ∧ sumSegs (replaceFlow n s.flows) + f.segCount = sumSegs s.flows + n.segCount ∧ sumFlowBytes (replaceFlow n s.flows) + f.totalLen = sumFlowBytes s.flows + n.totalLen ∧ findFlow i (replaceFlow n s.flows) = some n := by
  subst e; have q := rp n f s.flows g; exact ⟨by rw [nd, q.1, ← nd]; exact h.2.2.2.2.2.1, q.2⟩
--nohint hh
--nohint hz
--nohint nd
--nohint rp
--nohint rm
--nohint ap
--nohint r1

set_option maxHeartbeats 0 in
theorem step_ok (s : GroState) (op : GroOp) (h : ValidGro s) : ValidGro (stepGro s op) := by
  have hv0 := h
  simp only [ValidGro] at h
  cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidGro]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · grind [findFlow, replaceFlow, findFlow_mem, findFlow_none, findFlow_isNone, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, findFlow_pk, replaceFlow_vm]
  · rename_i i q n c _ f g z; have r := r1 s h i f g { f with totalLen := f.totalLen + n, segCount := f.segCount + 1 } ((hh _ _).2 f g); exact r.1
  · grind [findFlow, replaceFlow, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, allFlowValid_gp, findFlow_pk, replaceFlow_vm]
  · rename_i i q n c _ f g z; have r := r1 s h i f g { f with totalLen := f.totalLen + n, segCount := f.segCount + 1 } ((hh _ _).2 f g); have := h.2.2.2.2.2.2.2.1; have := r.2.1; dsimp only at this ⊢; omega
  · rename_i i q n c _ f g z; have r := r1 s h i f g { f with totalLen := f.totalLen + n, segCount := f.segCount + 1 } ((hh _ _).2 f g); have := h.2.2.2.2.2.2.2.2; have := r.2.2.1; dsimp only at this ⊢; omega
  · omega
  · omega
  · omega
  · omega
  · grind [findFlow, replaceFlow, findFlow_mem, findFlow_none, findFlow_isNone, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, findFlow_pk, replaceFlow_vm]
  · rename_i i q n c _ f g z; have r := r1 s h i f g { flowId := i, headSeq := q, totalLen := n, segCount := 1 } rfl; exact r.1
  · grind [findFlow, replaceFlow, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, allFlowValid_gp, findFlow_pk, replaceFlow_vm]
  · rename_i i q n c _ f g z; have r := r1 s h i f g { flowId := i, headSeq := q, totalLen := n, segCount := 1 } rfl; have := h.2.2.2.2.2.2.2.1; have := r.2.1; dsimp only at this ⊢; omega
  · rename_i i q n c _ f g z; have r := r1 s h i f g { flowId := i, headSeq := q, totalLen := n, segCount := 1 } rfl; have := h.2.2.2.2.2.2.2.2; have := r.2.2.1; dsimp only at this ⊢; omega
  · omega
  · omega
  · omega
  · omega
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
  · rename_i g _; exact ap _ _ h.2.2.2.2.2.1 g
  · grind [findFlow, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, allFlowValid_gp, findFlow_pk]
  · grind [sumSegs, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumSegs_append, findFlow_gs, findFlow_gn, sumSegs_app_add, sumSegs_findFlow_fle, findFlow_pk]
  · grind [sumFlowBytes, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, sumFlowBytes_findFlow_le, sumFlowBytes_append, findFlow_gs, findFlow_gn, sumFlowBytes_app_add, sumFlowBytes_findFlow_fle, findFlow_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
  · have d := h.2.2.2.2.2.1; rename_i i q n c _ g z _ a t e; rw [e] at d g; refine ap _ _ d.2 ?_
    have g := (hh _ _).1.1 g; rw [List.map_cons, List.mem_cons, not_or] at g; exact (hh _ _).1.2 g.2
  · grind [findFlow, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, allFlowValid_gp, findFlow_pk]
  · grind [sumSegs, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumSegs_append, findFlow_gs, findFlow_gn, sumSegs_app_add, sumSegs_findFlow_fle, findFlow_pk]
  · grind [sumFlowBytes, findFlow, findFlow_mem, findFlow_none, findFlow_isNone, sumFlowBytes_findFlow_le, sumFlowBytes_append, findFlow_gs, findFlow_gn, sumFlowBytes_app_add, sumFlowBytes_findFlow_fle, findFlow_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [findFlow, removeFlow, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, findFlow_pk]
  · have d := h.2.2.2.2.2.1; rw [nd] at d ⊢; exact d.sublist ((rm _ _).map _)
  · grind [findFlow, removeFlow, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, findFlow_pk]
  · grind [sumSegs, findFlow, removeFlow, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumSegs_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, sumSegs_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, findFlow_pk]
  · grind [sumFlowBytes, findFlow, removeFlow, findFlow_mem, findFlow_none, findFlow_isNone, sumFlowBytes_findFlow_le, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumFlowBytes_append, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, sumFlowBytes_app_add, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk]
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind [flowsDistinct]
  · grind [allFlowValid, allFlowValid_gp]
  · grind [sumSegs, sumSegs_append, sumSegs_app_add]
  · grind [sumFlowBytes, sumFlowBytes_append, sumFlowBytes_app_add]
theorem run_ok (ops : List GroOp) : ∀ s, ValidGro s → ValidGro (runGro s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxF maxS maxB : Nat) : ValidGro (initGro maxF maxS maxB) := by
  first | (simp [ValidGro, initGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]; done) | grind [ValidGro, initGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm] | (simp [ValidGro, initGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]; omega)
theorem reach_ok (maxF maxS maxB : Nat) (ops : List GroOp) : ValidGro (runGro (initGro maxF maxS maxB) ops) := run_ok ops _ (init_ok maxF maxS maxB)
grind_pattern reach_ok => runGro (initGro maxF maxS maxB) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidGro, initGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]; done) | grind [ValidGro, initGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm] | (simp [ValidGro, initGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]; omega))
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · rename_i s i f n h g a b c
    have e : (stepGro s (.rxSeg i (f.headSeq + f.totalLen) n)).flows = replaceFlow { f with totalLen := f.totalLen + n, segCount := f.segCount + 1 } s.flows := by
      simp only [stepGro]; rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega), g]; dsimp only
      rw [if_pos (by simp only [Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq]; exact ⟨⟨trivial, b⟩, c⟩)]
    rw [e]; exact (r1 s h i f g { f with totalLen := f.totalLen + n, segCount := f.segCount + 1 } ((hh _ _).2 f g)).2.2.2
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · grind [ValidGro, stepGro, groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]
  · rfl
  · rfl
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | rfl | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | rfl | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | rfl | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepGro]) <;> (repeat' split) <;> first | rfl | grind [groMaxHead, sumSegs, sumFlowBytes, findFlow, hasFlow, replaceFlow, removeFlow, flowsDistinct, allFlowValid, findFlow_mem, findFlow_none, findFlow_isNone, sumSegs_findFlow_le, sumFlowBytes_findFlow_le, sumSegs_removeFlow, sumFlowBytes_removeFlow, removeFlow_len, removeFlow_mem, sumSegs_append, sumFlowBytes_append, replaceFlow_len_le, replaceFlow_len_eq, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, allFlowValid_gp, sumSegs_app_add, sumFlowBytes_app_add, sumSegs_findFlow_fle, sumSegs_removeFlow_frm, sumFlowBytes_findFlow_fle, sumFlowBytes_removeFlow_frm, findFlow_pk, replaceFlow_vm]))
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
