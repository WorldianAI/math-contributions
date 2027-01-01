/-
  AutoPrize (autoprize.org), problem linux-net-xt-hashlimit-token-lru-law
  Accepted 2026-12-31, proof id 60092, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFlow_mem (k : Nat) (l : List FlowBucket) (e : FlowBucket) (h : findFlow k l = some e) : e ∈ l ∧ e.flowKey = k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_none (k : Nat) (l : List FlowBucket) (h : findFlow k l = none) : ∀ e ∈ l, e.flowKey ≠ k := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_isNone (k : Nat) (l : List FlowBucket) (h : (findFlow k l).isSome = false) : findFlow k l = none := by
  induction l <;> first | grind [findFlow, Option.isSome] | grind (splits := 20) [findFlow, Option.isSome, Option.isSome]
theorem removeFlow_len (k : Nat) (l : List FlowBucket) (e : FlowBucket) (h : findFlow k l = some e) : (removeFlow k l).length + 1 = l.length := by
  induction l <;> first | grind [findFlow, removeFlow] | grind (splits := 20) [findFlow, removeFlow, Option.isSome]
theorem removeFlow_mem (k : Nat) (l : List FlowBucket) (x : FlowBucket) (h : x ∈ removeFlow k l) : x ∈ l := by
  induction l <;> first | grind [removeFlow] | grind (splits := 20) [removeFlow, Option.isSome]
theorem findFlow_gs (k : Nat) (l : List FlowBucket) (x : FlowBucket) (h : findFlow k l = some x) : x ∈ l ∧ (x.flowKey == k) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem findFlow_gn (k : Nat) (l : List FlowBucket) (h : findFlow k l = none) : ∀ x ∈ l, ¬(x.flowKey == k) := by
  induction l <;> first | grind [findFlow] | grind (splits := 20) [findFlow, Option.isSome]
theorem removeFlow_gm (k : Nat) (l : List FlowBucket) (x : FlowBucket) (h : x ∈ removeFlow k l) : x ∈ l := by
  induction l <;> first | grind [removeFlow] | grind (splits := 20) [removeFlow, Option.isSome]
theorem removeFlow_gk (k : Nat) (l : List FlowBucket) (x : FlowBucket) (h : x ∈ l) (hc : ¬(x.flowKey == k)) : x ∈ removeFlow k l := by
  induction l <;> first | grind [removeFlow] | grind (splits := 20) [removeFlow, Option.isSome]
theorem removeFlow_findFlow_gl (k : Nat) (l : List FlowBucket) (h : (findFlow k l).isSome = true) : (removeFlow k l).length + 1 = l.length := by
  induction l <;> first | grind [removeFlow, findFlow, Option.isSome] | grind (splits := 20) [removeFlow, findFlow, Option.isSome, Option.isSome]
theorem NonIncreasingLastUsed_so (a : FlowBucket) (l : List FlowBucket) : NonIncreasingLastUsed (a :: l) ↔ (∀ x ∈ l, x.lastUsed ≤ a.lastUsed) ∧ NonIncreasingLastUsed l := by
  induction l generalizing a <;> first | grind [NonIncreasingLastUsed] | grind (splits := 20) [NonIncreasingLastUsed, Option.isSome]
theorem NonIncreasingLastUsed_st (a : FlowBucket) (l : List FlowBucket) (h : NonIncreasingLastUsed (a :: l)) : NonIncreasingLastUsed l := by
  induction l <;> first | grind [NonIncreasingLastUsed] | grind (splits := 20) [NonIncreasingLastUsed, Option.isSome]
theorem NonIncreasingLastUsed_sa (b : FlowBucket) (l : List FlowBucket) (h : NonIncreasingLastUsed l) (h2 : ∀ x ∈ l, b.lastUsed ≤ x.lastUsed) : NonIncreasingLastUsed (l ++ [b]) := by
  induction l <;> first | grind [NonIncreasingLastUsed, NonIncreasingLastUsed_so] | grind (splits := 20) [NonIncreasingLastUsed, NonIncreasingLastUsed_so, Option.isSome]
theorem findFlow_m_hh (k : Nat) (l : List FlowBucket) : findFlow k l = none ↔ ∀ e ∈ l, e.flowKey ≠ k := by
  induction l with
  | nil => simp [findFlow]
  | cons a0 t ih => simp only [findFlow]; first | grind | (split <;> grind)
theorem noDupFlows_n_hh (l : List FlowBucket) : (noDupFlows l) ↔ (l.map (·.flowKey)).Nodup := by
  induction l with
  | nil => simp [noDupFlows]
  | cons a0 t ih => simp only [noDupFlows, List.map_cons, List.nodup_cons, List.mem_map, ih, findFlow_m_hh]; first | done | grind
theorem noDupFlows_ap_id (a : FlowBucket) (l : List FlowBucket) (h : noDupFlows l) (h2 : ∀ x ∈ l, x.flowKey ≠ a.flowKey) : noDupFlows (l ++ [a]) := by
  rw [noDupFlows_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeFlow_flowKey_s_hh (k : Nat) (l : List FlowBucket) : ((removeFlow k l).map (·.flowKey)).Sublist (l.map (·.flowKey)) := by
  induction l with
  | nil => simp [removeFlow]
  | cons a0 t ih =>
    simp only [removeFlow, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupFlows_removeFlow_id (k : Nat) (l : List FlowBucket) (h : noDupFlows l) : noDupFlows (removeFlow k l) := by
  rw [noDupFlows_n_hh] at h ⊢; exact h.sublist (removeFlow_flowKey_s_hh k l)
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
theorem noDupFlows_FlowBucket_flowKey_uq_hh (l : List FlowBucket) (hn : noDupFlows l) (x y : FlowBucket) (hx : x ∈ l) (hy : y ∈ l) (e : x.flowKey = y.flowKey) : x = y := by
  rw [noDupFlows_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findFlow_pk_hh (k0 : Nat) (l : List FlowBucket) (e : FlowBucket) (h : findFlow k0 l = some e) : e ∈ l ∧ (e.flowKey == k0) := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
grind_pattern findFlow_pk_hh => findFlow k0 l, some e
theorem findFlow_pk (k0 : Nat) (l : List FlowBucket) (e : FlowBucket) (h : findFlow k0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findFlow] at h
  | cons a0 t ih => first | grind [findFlow] | (simp only [findFlow] at h; (repeat' split at h) <;> grind)
theorem removeFlow_rz_hh (k0 : Nat) (l : List FlowBucket) (h : ∀ y ∈ l, y.flowKey ≠ k0) : removeFlow k0 l = l := by
  induction l with
  | nil => simp [removeFlow]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeFlow, *]
theorem removeFlow_rk_hh (k0 : Nat) (l : List FlowBucket) (hn : (l.map (·.flowKey)).Nodup) (x : FlowBucket) : x ∈ removeFlow k0 l ↔ x ∈ l ∧ x.flowKey ≠ k0 := by
  induction l with
  | nil => simp [removeFlow]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeFlow_rz_hh k0 t; have hm : ∀ y ∈ t, y.flowKey ≠ a0.flowKey := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.flowKey = k0
    · have w := hz (by rw [← c]; exact hm); simp [removeFlow, c, w]; grind
    · simp [removeFlow, c, i]; grind
theorem List_length_removeFlow_rm_hh  (k0 : Nat) (l : List FlowBucket) (e : FlowBucket) (hn : (l.map (·.flowKey)).Nodup) (hm : e ∈ l) (hk : e.flowKey = k0) : List.length  (removeFlow k0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeFlow_rz_hh k0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeFlow, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.flowKey = k0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeFlow, List.length_cons, c] at *; omega
theorem removeFlow_noDupFlows_ri (k0 : Nat) (l : List FlowBucket) (hn : noDupFlows l) (x : FlowBucket) (h : x ∈ removeFlow k0 l) : x ∈ l ∧ x.flowKey ≠ k0 := by
  rw [noDupFlows_n_hh] at hn; exact (removeFlow_rk_hh _ l hn x).1 h
theorem List_length_removeFlow_noDupFlows_rp_hh  (k0 : Nat) (l : List FlowBucket) (e : FlowBucket) (hn : noDupFlows l) (hm : e ∈ l) (hk : e.flowKey = k0) : List.length  (removeFlow k0 l) + List.length  [e] = List.length  l := by
  rw [noDupFlows_n_hh] at hn; exact List_length_removeFlow_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeFlow_noDupFlows_rp_hh => List.length  (removeFlow k0 l), e ∈ l
theorem NonIncreasingLastUsed_pw_hh (l : List FlowBucket) : NonIncreasingLastUsed l ↔ l.Pairwise (fun uu vv => vv.lastUsed ≤ uu.lastUsed) := by
  induction l with
  | nil => simp [NonIncreasingLastUsed]
  | cons a t ih => first | (simp only [NonIncreasingLastUsed, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NonIncreasingLastUsed]
    | cons c u =>
      simp only [NonIncreasingLastUsed] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NonIncreasingLastUsed_sl_hh (l m : List FlowBucket) (h : m.Sublist l) (h2 : NonIncreasingLastUsed l) : NonIncreasingLastUsed m := by
  rw [NonIncreasingLastUsed_pw_hh] at *; exact h2.sublist h
theorem NonIncreasingLastUsed_tail_sq (l : List FlowBucket) (h : NonIncreasingLastUsed l) : NonIncreasingLastUsed l.tail := NonIncreasingLastUsed_sl_hh _ _ (List.tail_sublist _) h
theorem NonIncreasingLastUsed_dropLast_sq (l : List FlowBucket) (h : NonIncreasingLastUsed l) : NonIncreasingLastUsed l.dropLast := NonIncreasingLastUsed_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeFlow_sb_hh (k0 : Nat) (l : List FlowBucket) : (removeFlow k0 l).Sublist l := by
  induction l with
  | nil => simp [removeFlow]
  | cons a0 t ih => simp only [removeFlow]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem NonIncreasingLastUsed_removeFlow_sq (k0 : Nat) (l : List FlowBucket) (h : NonIncreasingLastUsed l) : NonIncreasingLastUsed (removeFlow k0 l) := NonIncreasingLastUsed_sl_hh _ _ (removeFlow_sb_hh k0 l) h
--auto
theorem fn (k : Nat) (l : List FlowBucket) : findFlow k l = none ↔ k ∉ l.map (fun b => b.flowKey) := by
  induction l with
  | nil => simp [findFlow]
  | cons a t ih => simp only [findFlow, List.map_cons, List.mem_cons, not_or]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih]; exact ⟨fun h => ⟨fun e => c e.symm, h⟩, fun h => h.2⟩
theorem nd (l : List FlowBucket) : noDupFlows l ↔ (l.map (fun b => b.flowKey)).Nodup := by
  induction l with
  | nil => simp [noDupFlows]
  | cons a t ih => simp only [noDupFlows, List.map_cons, List.nodup_cons, ih, fn]
theorem ni (l : List FlowBucket) : NonIncreasingLastUsed l ↔ l.Pairwise (fun a b => b.lastUsed ≤ a.lastUsed) := by
  induction l with
  | nil => simp [NonIncreasingLastUsed]
  | cons a t ih => cases t with
    | nil => simp [NonIncreasingLastUsed]
    | cons b u => simp only [NonIncreasingLastUsed, ih]; rw [List.pairwise_cons (a := a)]; constructor
                  · rintro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, h2⟩; rcases List.mem_cons.1 hx with g | g
                    · rw [g]; exact h1
                    · have := (List.pairwise_cons.1 h2).1 x g; omega
                  · rintro ⟨h1, h2⟩; exact ⟨h1 b (by simp), h2⟩
theorem rs (k : Nat) (l : List FlowBucket) : (removeFlow k l).Sublist l ∧ (noDupFlows l → findFlow k (removeFlow k l) = none) := by
  induction l with
  | nil => simp [removeFlow, findFlow]
  | cons a t ih => simp only [removeFlow]; split
                   · rename_i c; simp at c; exact ⟨List.sublist_cons_self _ _, fun h => by rw [← c]; exact h.1⟩
                   · rename_i c; refine ⟨ih.1.cons_cons _, fun h => ?_⟩; simp only [findFlow]; rw [if_neg c]; exact ih.2 h.2
theorem nc (x : FlowBucket) (l r : List FlowBucket) (h : NonIncreasingLastUsed l) (s : r.Sublist l) (n : ∀ b ∈ l, b.lastUsed ≤ x.lastUsed) : NonIncreasingLastUsed (x :: r) := by
  rw [ni] at *; exact List.pairwise_cons.2 ⟨fun b hb => n b (s.subset hb), h.sublist s⟩
theorem gl (l : List FlowBucket) (x : FlowBucket) (h : l.getLast? = some x) (hn : noDupFlows l) (hi : NonIncreasingLastUsed l) : findFlow x.flowKey l.dropLast = none ∧ x ∈ l ∧ ∀ b ∈ l, x.lastUsed ≤ b.lastUsed := by
  obtain ⟨y, e⟩ := List.getLast?_eq_some_iff.1 h; subst e; rw [nd] at hn; rw [ni] at hi; rw [List.map_append, List.nodup_append] at hn; rw [List.pairwise_append] at hi
  refine ⟨?_, by simp, fun b hb => ?_⟩
  · rw [List.dropLast_concat, fn]; intro c; exact hn.2.2 _ c _ (by simp) rfl
  · rcases List.mem_append.1 hb with g | g
    · exact hi.2.2 b g x (by simp)
    · simp at g; rw [g]; exact Nat.le_refl _
--nohint fn
--nohint nd
--nohint ni
--nohint rs
--nohint nc
--nohint gl

set_option maxHeartbeats 0 in
theorem step_ok (s : HashlimitState) (op : HlOp) (h : ValidHl s) : ValidHl (stepHl s op) := by
  simp only [ValidHl] at h
  cases op <;> (try simp only [stepHl]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidHl]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · grind [noDupFlows, noDupFlows_ap_id]
  · grind [NonIncreasingLastUsed, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq]
  · grind []
  · omega
  · omega
  · omega
  · grind [refillCredit, findFlow, removeFlow, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, findFlow_pk]
  · exact (rs _ _).2 h.2.2.2.2.1
  · grind [refillCredit, findFlow, removeFlow, noDupFlows, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri]
  · exact nc _ _ _ h.2.2.2.2.2.1 (rs _ _).1 (fun b hb => (h.2.2.2.2.2.2 b hb).2)
  · grind [refillCredit, findFlow, removeFlow, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [refillCredit, findFlow, removeFlow, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, findFlow_pk]
  · exact (rs _ _).2 h.2.2.2.2.1
  · grind [refillCredit, findFlow, removeFlow, noDupFlows, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri]
  · exact nc _ _ _ h.2.2.2.2.2.1 (rs _ _).1 (fun b hb => (h.2.2.2.2.2.2 b hb).2)
  · grind [refillCredit, findFlow, removeFlow, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, findFlow_pk]
  · omega
  · omega
  · omega
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
  · have q := ‹findFlow _ s.entries = none›; rw [fn] at *; exact fun c => q (((List.dropLast_sublist _).map _).subset c)
  · have q := h.2.2.2.2.1; rw [nd] at *; exact q.sublist ((List.dropLast_sublist _).map _)
  · exact nc _ _ _ h.2.2.2.2.2.1 (List.dropLast_sublist _) (fun b hb => (h.2.2.2.2.2.2 b hb).2)
  · intro b hb; rcases List.mem_cons.1 hb with g | g
    · subst g; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
    · exact h.2.2.2.2.2.2 b ((List.dropLast_sublist _).subset g)
  · omega
  · omega
  · omega
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
  · assumption
  · grind [findFlow, noDupFlows, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, noDupFlows_ap_id, findFlow_pk]
  · grind [findFlow, NonIncreasingLastUsed, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, findFlow_pk, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq]
  · grind [findFlow, findFlow_mem, findFlow_none, findFlow_isNone, findFlow_gs, findFlow_gn, findFlow_pk]
theorem run_ok (ops : List HlOp) : ∀ s, ValidHl s → ValidHl (runHl s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; done) | grind [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq] | (simp [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; omega))
  · have q := Nat.mul_le_mul_right (HashlimitCfg.refillRate ‹_›) ‹_ ≤ _›; simp only [refillCredit]; omega
  · grind [ValidHl, stepHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]
  · (simp_all [refillCredit, findFlow, removeFlow, initHl, stepHl, runHl, noDupFlows, NonIncreasingLastUsed, ValidHl, wHlCfg, wHlOps, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; done)
  · (simp_all [refillCredit, findFlow, removeFlow, initHl, stepHl, runHl, noDupFlows, NonIncreasingLastUsed, ValidHl, wHlCfg, wHlOps, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; done)
  · grind [ValidHl, stepHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]
  · grind [ValidHl, stepHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]
  · grind [ValidHl, stepHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]
  · (simp_all [refillCredit, findFlow, removeFlow, initHl, stepHl, runHl, noDupFlows, NonIncreasingLastUsed, ValidHl, wHlCfg, wHlOps, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; done)
  · rename_i v n e g; have q := gl _ _ g v.2.2.2.2.1 v.2.2.2.2.2.1; simp only [stepHl, n]; rw [if_pos (by omega)]; simp only [findFlow]; rw [if_neg]
    · exact q.1
    · intro c; simp at c; rw [fn] at n; exact n (by rw [c]; exact List.mem_map_of_mem (f := fun b => b.flowKey) q.2.1)
  · rename_i v n e g _ m; exact (gl _ _ g v.2.2.2.2.1 v.2.2.2.2.2.1).2.2 _ m
  · (with_reducible apply run_ok; first | (simp [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; done) | grind [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq] | (simp [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; done) | grind [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq] | (simp [ValidHl, initHl, refillCredit, findFlow, removeFlow, noDupFlows, NonIncreasingLastUsed, wHlCfg, findFlow_mem, findFlow_none, findFlow_isNone, removeFlow_len, removeFlow_mem, findFlow_gs, findFlow_gn, removeFlow_gm, removeFlow_gk, removeFlow_findFlow_gl, NonIncreasingLastUsed_so, NonIncreasingLastUsed_st, NonIncreasingLastUsed_sa, noDupFlows_ap_id, noDupFlows_removeFlow_id, findFlow_pk, removeFlow_noDupFlows_ri, NonIncreasingLastUsed_tail_sq, NonIncreasingLastUsed_dropLast_sq, NonIncreasingLastUsed_removeFlow_sq]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
