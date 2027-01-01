/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-async-pf-token-queue-fsm
  Accepted 2026-12-31, proof id 60008, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findApf_mem (k : Nat) (l : List ApfEntry) (e : ApfEntry) (h : findApf k l = some e) : e ∈ l ∧ e.token = k := by
  induction l <;> first | grind [findApf] | grind (splits := 20) [findApf, Option.isSome]
theorem findApf_none (k : Nat) (l : List ApfEntry) (h : findApf k l = none) : ∀ e ∈ l, e.token ≠ k := by
  induction l <;> first | grind [findApf] | grind (splits := 20) [findApf, Option.isSome]
theorem findApf_isNone (k : Nat) (l : List ApfEntry) (h : (findApf k l).isSome = false) : findApf k l = none := by
  induction l <;> first | grind [findApf, Option.isSome] | grind (splits := 20) [findApf, Option.isSome, Option.isSome]
theorem AllTokensPos_findApf (k : Nat) (l : List ApfEntry) (e : ApfEntry) (hl : AllTokensPos l) (h : findApf k l = some e) : 0 < e.token := by
  induction l <;> first | grind [findApf, AllTokensPos] | grind (splits := 20) [findApf, AllTokensPos, Option.isSome]
theorem removeApf_mem (k : Nat) (l : List ApfEntry) (x : ApfEntry) (h : x ∈ removeApf k l) : x ∈ l := by
  induction l <;> first | grind [removeApf] | grind (splits := 20) [removeApf, Option.isSome]
theorem AllTokensPos_removeApf (k : Nat) (l : List ApfEntry) (h : AllTokensPos l) : AllTokensPos (removeApf k l) := by
  induction l <;> first | grind [removeApf, AllTokensPos] | grind (splits := 20) [removeApf, AllTokensPos, Option.isSome]
theorem AllTokensPos_mem (l : List ApfEntry) (e : ApfEntry) (h : AllTokensPos l) (hm : e ∈ l) : 0 < e.token := by
  induction l <;> first | grind [AllTokensPos] | grind (splits := 20) [AllTokensPos, Option.isSome]
theorem AllTokensPos_append (l m : List ApfEntry) : AllTokensPos (l ++ m) ↔ AllTokensPos l ∧ AllTokensPos m := by
  induction l <;> first | grind [AllTokensPos] | grind (splits := 20) [AllTokensPos, Option.isSome]
theorem AllTokensPos_cat (l m : List ApfEntry) : AllTokensPos (l ++ m) ↔ AllTokensPos l ∧ AllTokensPos m := by
  induction l <;> first | grind [AllTokensPos] | grind (splits := 20) [AllTokensPos, Option.isSome]
theorem findApf_gs (tok : Nat) (l : List ApfEntry) (x : ApfEntry) (h : findApf tok l = some x) : x ∈ l ∧ (x.token == tok) := by
  induction l <;> first | grind [findApf] | grind (splits := 20) [findApf, Option.isSome]
theorem findApf_gn (tok : Nat) (l : List ApfEntry) (h : findApf tok l = none) : ∀ x ∈ l, ¬(x.token == tok) := by
  induction l <;> first | grind [findApf] | grind (splits := 20) [findApf, Option.isSome]
theorem removeApf_gm (tok : Nat) (l : List ApfEntry) (x : ApfEntry) (h : x ∈ removeApf tok l) : x ∈ l := by
  induction l <;> first | grind [removeApf] | grind (splits := 20) [removeApf, Option.isSome]
theorem removeApf_gi (tok : Nat) (l : List ApfEntry) (x : ApfEntry) : x ∈ removeApf tok l ↔ x ∈ l ∧ ¬(x.token == tok) := by
  induction l <;> first | grind [removeApf] | grind (splits := 20) [removeApf, Option.isSome]
theorem AllTokensPos_gp  (l : List ApfEntry) (x : ApfEntry) (h : AllTokensPos l) (hm : x ∈ l) : (0 < x.token) := by
  induction l <;> first | grind [AllTokensPos] | grind (splits := 20) [AllTokensPos, Option.isSome]
theorem UniqueTokens_n_hh (l : List ApfEntry) : (UniqueTokens l) ↔ (l.map (·.token)).Nodup := by
  induction l with
  | nil => simp [UniqueTokens]
  | cons a0 t ih => simp only [UniqueTokens, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem removeApf_token_s_hh (tok : Nat) (l : List ApfEntry) : ((removeApf tok l).map (·.token)).Sublist (l.map (·.token)) := by
  induction l with
  | nil => simp [removeApf]
  | cons a0 t ih =>
    simp only [removeApf, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueTokens_ap_id (a : ApfEntry) (l : List ApfEntry) (h : UniqueTokens l) (h2 : ∀ x ∈ l, x.token ≠ a.token) : UniqueTokens (l ++ [a]) := by
  rw [UniqueTokens_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem UniqueTokens_removeApf_id (tok : Nat) (l : List ApfEntry) (h : UniqueTokens l) : UniqueTokens (removeApf tok l) := by
  rw [UniqueTokens_n_hh] at h ⊢; exact h.sublist (removeApf_token_s_hh tok l)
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
theorem UniqueTokens_ApfEntry_token_uq_hh (l : List ApfEntry) (hn : UniqueTokens l) (x y : ApfEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.token = y.token) : x = y := by
  rw [UniqueTokens_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findApf_pk_hh (tok0 : Nat) (l : List ApfEntry) (e : ApfEntry) (h : findApf tok0 l = some e) : e ∈ l ∧ (e.token == tok0) := by
  induction l generalizing e with
  | nil => simp [findApf] at h
  | cons a0 t ih => first | grind [findApf] | (simp only [findApf] at h; (repeat' split at h) <;> grind)
grind_pattern findApf_pk_hh => findApf tok0 l, some e
theorem findApf_pk (tok0 : Nat) (l : List ApfEntry) (e : ApfEntry) (h : findApf tok0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findApf] at h
  | cons a0 t ih => first | grind [findApf] | (simp only [findApf] at h; (repeat' split at h) <;> grind)
theorem removeApf_rz_hh (tok0 : Nat) (l : List ApfEntry) (h : ∀ y ∈ l, y.token ≠ tok0) : removeApf tok0 l = l := by
  induction l with
  | nil => simp [removeApf]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeApf, *]
theorem removeApf_rk_hh (tok0 : Nat) (l : List ApfEntry) (hn : (l.map (·.token)).Nodup) (x : ApfEntry) : x ∈ removeApf tok0 l ↔ x ∈ l ∧ x.token ≠ tok0 := by
  induction l with
  | nil => simp [removeApf]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeApf_rz_hh tok0 t; have hm : ∀ y ∈ t, y.token ≠ a0.token := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.token = tok0
    · have w := hz (by rw [← c]; exact hm); simp [removeApf, c, w]; grind
    · simp [removeApf, c, i]; grind
theorem List_length_removeApf_rm_hh  (tok0 : Nat) (l : List ApfEntry) (e : ApfEntry) (hn : (l.map (·.token)).Nodup) (hm : e ∈ l) (hk : e.token = tok0) : List.length  (removeApf tok0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeApf_rz_hh tok0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeApf, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.token = tok0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeApf, List.length_cons, c] at *; omega
theorem removeApf_UniqueTokens_ri (tok0 : Nat) (l : List ApfEntry) (hn : UniqueTokens l) (x : ApfEntry) (h : x ∈ removeApf tok0 l) : x ∈ l ∧ x.token ≠ tok0 := by
  rw [UniqueTokens_n_hh] at hn; exact (removeApf_rk_hh _ l hn x).1 h
theorem List_length_removeApf_UniqueTokens_rp_hh  (tok0 : Nat) (l : List ApfEntry) (e : ApfEntry) (hn : UniqueTokens l) (hm : e ∈ l) (hk : e.token = tok0) : List.length  (removeApf tok0 l) + List.length  [e] = List.length  l := by
  rw [UniqueTokens_n_hh] at hn; exact List_length_removeApf_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeApf_UniqueTokens_rp_hh => List.length  (removeApf tok0 l), e ∈ l
--auto
theorem r0 (k : Nat) (l : List ApfEntry) (h : ∀ x ∈ l, x.token ≠ k) : removeApf k l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => have := h a (by simp); simp [removeApf, this]; exact ih (fun x hx => h x (by simp [hx]))
theorem rl (k : Nat) (l : List ApfEntry) (e : ApfEntry) (hn : UniqueTokens l) (h : findApf k l = some e) : (removeApf k l).length + 1 = l.length := by
  induction l with
  | nil => simp [findApf] at h
  | cons a t ih => simp only [UniqueTokens] at hn; simp only [findApf] at h; simp only [removeApf]; split at h
                   · rename_i c; simp at c; simp only [c, beq_self_eq_true, if_true]; rw [r0 _ _ (fun x hx e => hn.1 x hx (by rw [c, e]))]; rfl
                   · rename_i c; rw [if_neg c]; simp only [List.length_cons]; have := ih hn.2 h; omega
--nohint r0
--nohint rl
--stepalt (have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega)


set_option maxHeartbeats 0 in
theorem step_ok (s : AsyncPfState) (op : AsyncPfOp) (h : ValidAsyncPf s) : ValidAsyncPf (stepAsyncPf s op) := by
  simp only [ValidAsyncPf] at h
  cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidAsyncPf]); (repeat' apply And.intro)))
  · omega
  · grind [findApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, findApf_pk]
  · grind [findApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, findApf_pk]
  · grind [findApf, AllTokensPos, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, AllTokensPos_gp, findApf_pk]
  · grind [findApf, AllTokensPos, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, AllTokensPos_gp, findApf_pk]
  · (simp_all [Option.isSome] <;> grind [findApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, findApf_gs, findApf_gn, findApf_pk])
  · grind [findApf, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, UniqueTokens_ap_id, findApf_pk]
  · grind [findApf, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, UniqueTokens_ap_id, findApf_pk]
  · (simp_all [Option.isSome] <;> grind [findApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, findApf_pk])
  · grind [findApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, findApf_pk]
  · grind [findApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, findApf_pk]
  · grind [findApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, findApf_pk]
  · omega
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · grind [findApf, removeApf, AllTokensPos, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, findApf_pk]
  · grind [findApf, AllTokensPos, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, AllTokensPos_gp, findApf_pk]
  · grind [findApf, removeApf, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, removeApf_mem, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]
  · grind [findApf, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, UniqueTokens_ap_id, findApf_pk]
  · grind [findApf, removeApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, removeApf_mem, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, findApf_pk]
  · grind [findApf, removeApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, removeApf_mem, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, findApf_pk]
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · omega
  · grind [DisjointTokens]
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · omega
  · grind [DisjointTokens]
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · grind [findApf, removeApf, AllTokensPos, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, findApf_pk]
  · grind [findApf, AllTokensPos, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, AllTokensPos_gp, findApf_pk]
  · grind [findApf, removeApf, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, removeApf_mem, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]
  · grind [findApf, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, findApf_gs, findApf_gn, UniqueTokens_ap_id, findApf_pk]
  · grind [findApf, removeApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, removeApf_mem, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, findApf_pk]
  · grind [findApf, removeApf, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, removeApf_mem, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, findApf_pk]
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · ((have q := rl _ _ _ h.2.2.2.2.1 (by assumption); have a1 := h.2.1; have a2 := h.2.2.2.2.2.2.2.2.1; have a3 := h.2.2.2.2.2.2.2.2.2.1; have a4 := h.2.2.2.2.2.2.2.2.2.2; (try simp only [List.length_append, List.length_cons, List.length_nil]); omega))
  · omega
  · grind [DisjointTokens]
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · omega
  · omega
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [AllTokensPos, DisjointTokens, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, AllTokensPos_gp]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [UniqueTokens, DisjointTokens, UniqueTokens_ap_id]
  · grind [DisjointTokens]
  · grind [DisjointTokens]
  · omega
  · omega
  · omega
theorem run_ok (ops : List AsyncPfOp) : ∀ s, ValidAsyncPf s → ValidAsyncPf (runAsyncPf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mq : Nat) : ValidAsyncPf (initAsyncPf mq) := by
  first | (simp [ValidAsyncPf, initAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]; done) | grind [ValidAsyncPf, initAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri] | (simp [ValidAsyncPf, initAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]; omega)
theorem reach_ok (mq : Nat) (ops : List AsyncPfOp) : ValidAsyncPf (runAsyncPf (initAsyncPf mq) ops) := run_ok ops _ (init_ok mq)
grind_pattern reach_ok => runAsyncPf (initAsyncPf mq) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidAsyncPf, initAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]; done) | grind [ValidAsyncPf, initAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri] | (simp [ValidAsyncPf, initAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepAsyncPf]) <;> (repeat' split) <;> first | rfl | grind [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]))
  · (simp_all [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]; done)
  · (simp_all [findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, initAsyncPf, stepAsyncPf, runAsyncPf, ValidAsyncPf, asyncPfWitnessTrace, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]; done)
  · grind [ValidAsyncPf, stepAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]
  · grind [ValidAsyncPf, stepAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]
  · grind [ValidAsyncPf, stepAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]
  · grind [ValidAsyncPf, stepAsyncPf, findApf, removeApf, AllTokensPos, UniqueTokens, DisjointTokens, findApf_mem, findApf_none, findApf_isNone, AllTokensPos_findApf, removeApf_mem, AllTokensPos_removeApf, AllTokensPos_mem, AllTokensPos_append, AllTokensPos_cat, findApf_gs, findApf_gn, removeApf_gm, removeApf_gi, AllTokensPos_gp, UniqueTokens_ap_id, UniqueTokens_removeApf_id, findApf_pk, removeApf_UniqueTokens_ri]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
