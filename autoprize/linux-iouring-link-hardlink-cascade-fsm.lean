/-
  AutoPrize (autoprize.org), problem linux-iouring-link-hardlink-cascade-fsm
  Accepted 2026-12-31, proof id 60115, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findChain_mem (k : Nat) (l : List LinkChain) (e : LinkChain) (h : findChain k l = some e) : e ∈ l ∧ e.chainId = k := by
  induction l <;> first | grind [findChain] | grind (splits := 20) [findChain, Option.isSome]
theorem findChain_none (k : Nat) (l : List LinkChain) (h : findChain k l = none) : ∀ e ∈ l, e.chainId ≠ k := by
  induction l <;> first | grind [findChain] | grind (splits := 20) [findChain, Option.isSome]
theorem findChain_isNone (k : Nat) (l : List LinkChain) (h : (findChain k l).isSome = false) : findChain k l = none := by
  induction l <;> first | grind [findChain, Option.isSome] | grind (splits := 20) [findChain, Option.isSome, Option.isSome]
theorem updateChain_mem (k : Nat) (fn : LinkChain → LinkChain) (l : List LinkChain) (x : LinkChain) (h : x ∈ updateChain k fn l) : x ∈ l ∨ ∃ e, findChain k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findChain, updateChain] | grind (splits := 20) [findChain, updateChain, Option.isSome]
theorem updateChain_same (k : Nat) (fn : LinkChain → LinkChain) (l : List LinkChain) (hf : ∀ e, (fn e).chainId = e.chainId) : findChain k (updateChain k fn l) = (findChain k l).map fn := by
  induction l <;> first | grind [findChain, updateChain] | grind (splits := 20) [findChain, updateChain, Option.isSome]
theorem updateChain_other (k j : Nat) (fn : LinkChain → LinkChain) (l : List LinkChain) (hf : ∀ e, (fn e).chainId = e.chainId) (h : j ≠ k) : findChain j (updateChain k fn l) = findChain j l := by
  induction l <;> first | grind [findChain, updateChain] | grind (splits := 20) [findChain, updateChain, Option.isSome]
theorem sumCompleted_updateChain (k : Nat) (fn : LinkChain → LinkChain) (l : List LinkChain) (e : LinkChain) (h : findChain k l = some e) : sumCompleted (updateChain k fn l) + (e.completed.length) = sumCompleted l + ((fn e).completed.length) := by
  induction l <;> first | grind [findChain, updateChain, sumCompleted] | grind (splits := 20) [findChain, updateChain, sumCompleted, Option.isSome]
theorem sumCompleted_findChain_le (k : Nat) (l : List LinkChain) (e : LinkChain) (h : findChain k l = some e) : (e.completed.length) ≤ sumCompleted l := by
  induction l <;> first | grind [findChain, sumCompleted] | grind (splits := 20) [findChain, sumCompleted, Option.isSome]
theorem updateChain_length (k : Nat) (fn : LinkChain → LinkChain) (l : List LinkChain) : (updateChain k fn l).length = l.length := by
  induction l <;> first | grind [updateChain] | grind (splits := 20) [updateChain, Option.isSome]
theorem sumCompleted_append (l m : List LinkChain) : sumCompleted (l ++ m) = sumCompleted l + sumCompleted m := by
  induction l <;> first | grind [sumCompleted] | grind (splits := 20) [sumCompleted, Option.isSome]
theorem findChain_gs (cid : Nat) (l : List LinkChain) (x : LinkChain) (h : findChain cid l = some x) : x ∈ l ∧ (x.chainId == cid) := by
  induction l <;> first | grind [findChain] | grind (splits := 20) [findChain, Option.isSome]
theorem findChain_gn (cid : Nat) (l : List LinkChain) (h : findChain cid l = none) : ∀ x ∈ l, ¬(x.chainId == cid) := by
  induction l <;> first | grind [findChain] | grind (splits := 20) [findChain, Option.isSome]
theorem sumCompleted_app_add  (l m : List LinkChain) : sumCompleted  (l ++ m) = sumCompleted  l + sumCompleted  m := by
  induction l <;> first | grind [sumCompleted] | grind (splits := 20) [sumCompleted, Option.isSome]
theorem noDupChains_n_hh (l : List LinkChain) : (noDupChains l) ↔ (l.map (·.chainId)).Nodup := by
  induction l with
  | nil => simp [noDupChains]
  | cons a0 t ih => simp only [noDupChains, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupChains_ap_id (a : LinkChain) (l : List LinkChain) (h : noDupChains l) (h2 : ∀ x ∈ l, x.chainId ≠ a.chainId) : noDupChains (l ++ [a]) := by
  rw [noDupChains_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateChain_chainId_s_hh (cid : Nat) (f : LinkChain → LinkChain) (l : List LinkChain) (hf_f : ∀ x, (f x).chainId = x.chainId) : ((updateChain cid f l).map (·.chainId)).Sublist (l.map (·.chainId)) := by
  induction l with
  | nil => simp [updateChain]
  | cons a0 t ih =>
    simp only [updateChain, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupChains_updateChain_id (cid : Nat) (f : LinkChain → LinkChain) (l : List LinkChain) (hf_f : ∀ x, (f x).chainId = x.chainId) (h : noDupChains l) : noDupChains (updateChain cid f l) := by
  rw [noDupChains_n_hh] at h ⊢; exact h.sublist (updateChain_chainId_s_hh cid f l hf_f)
theorem sumCompleted_findChain_fle  (k0 : Nat) (l0 : List LinkChain) (e0 : LinkChain) (h : findChain k0 l0 = some e0) : e0.completed.length ≤ sumCompleted l0 := by
  induction l0 with
  | nil => simp [findChain] at h
  | cons a0 t0 ih =>
    simp only [findChain] at h; split at h
    · cases h; simp only [sumCompleted]; omega
    · have := ih h; simp only [sumCompleted]; omega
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
theorem noDupChains_LinkChain_chainId_uq_hh (l : List LinkChain) (hn : noDupChains l) (x y : LinkChain) (hx : x ∈ l) (hy : y ∈ l) (e : x.chainId = y.chainId) : x = y := by
  rw [noDupChains_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updateChain_yw (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (x : LinkChain) (h : x ∈ updateChain cid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.chainId = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateChain] at h
  | cons a0 t ih => simp only [updateChain] at h; grind
theorem updateChain_yz_hh (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (h : ∀ y ∈ l, y.chainId ≠ cid0) : updateChain cid0 f0 l = l := by
  induction l with
  | nil => simp [updateChain]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updateChain, *]
theorem updateChain_chainId_yk_hh (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (hf : ∀ y, (f0 y).chainId = y.chainId) (hn : (l.map (·.chainId)).Nodup) (x : LinkChain) (h : x ∈ updateChain cid0 f0 l) : (x ∈ l ∧ x.chainId ≠ cid0) ∨ ∃ y ∈ l, y.chainId = cid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [updateChain] at h
  | cons a0 t ih => have hz := updateChain_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updateChain] at h; grind
theorem sumCompleted_updateChain_ym_hh  (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (e : LinkChain) (hn : (l.map (·.chainId)).Nodup) (hm : e ∈ l) (hk : e.chainId = cid0) : sumCompleted  (updateChain cid0 f0 l) + sumCompleted  [e] = sumCompleted  l + sumCompleted  [f0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updateChain_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updateChain, sumCompleted, w, hk]; try omega
    · have := i g; have c : ¬ (a0.chainId = cid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updateChain, sumCompleted, c] at *; omega
theorem sumCompleted_updateChain_noDupChains_yp_hh  (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (e : LinkChain) (hn : noDupChains l) (hm : e ∈ l) (hk : e.chainId = cid0) : sumCompleted  (updateChain cid0 f0 l) + sumCompleted  [e] = sumCompleted  l + sumCompleted  [f0 e] := by
  rw [noDupChains_n_hh] at hn; exact sumCompleted_updateChain_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumCompleted_updateChain_noDupChains_yp_hh => sumCompleted  (updateChain cid0 f0 l), e ∈ l
theorem updateChain_findChain_fs (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (hf : ∀ y, (f0 y).chainId = y.chainId) : findChain cid0 (updateChain cid0 f0 l) = (findChain cid0 l).map f0 := by
  induction l with
  | nil => simp [updateChain, findChain]
  | cons a0 t ih => by_cases c : a0.chainId = cid0 <;> simp [updateChain, findChain, c, hf, ih]
theorem updateChain_findChain_fo (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (j : Nat) (hf : ∀ y, (f0 y).chainId = y.chainId) (hj : j ≠ cid0) : findChain j (updateChain cid0 f0 l) = findChain j l := by
  induction l with
  | nil => simp [updateChain, findChain]
  | cons a0 t ih => by_cases c : a0.chainId = cid0 <;> by_cases c2 : a0.chainId = j <;> first | (simp [updateChain, findChain, c, c2, hf, ih]; done) | (simp [updateChain, findChain, c, c2, hf, ih] <;> simp_all; done) | grind [updateChain, findChain]
theorem updateChain_noDupChains_yi_hh (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (y : LinkChain) (hn : noDupChains l) (h : y ∈ l) : (y ∈ updateChain cid0 f0 l ∧ y.chainId ≠ cid0) ∨ (f0 y ∈ updateChain cid0 f0 l ∧ y.chainId = cid0) := by
  rw [noDupChains_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updateChain_yz_hh cid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.chainId = cid0
      · exact Or.inr ⟨by simp [updateChain, c], c⟩
      · exact Or.inl ⟨by simp [updateChain, c], c⟩
    · by_cases c : a0.chainId = cid0
      · have e : y.chainId ≠ cid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updateChain, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updateChain, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updateChain, c, q.1], q.2⟩
grind_pattern updateChain_noDupChains_yi_hh => updateChain cid0 f0 l, y ∈ l
theorem updateChain_noDupChains_ye_hh (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (e x : LinkChain) (hf : ∀ y, (f0 y).chainId = y.chainId) (hn : noDupChains l) (hm : e ∈ l) (hk : e.chainId = cid0) (h : x ∈ updateChain cid0 f0 l) : (x ∈ l ∧ x.chainId ≠ cid0) ∨ x = f0 e := by
  have q := hn; rw [noDupChains_n_hh] at q
  rcases updateChain_chainId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, noDupChains_LinkChain_chainId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updateChain_noDupChains_ye_hh => x ∈ updateChain cid0 f0 l, e ∈ l
theorem updateChain_noDupChains_yk (cid0 : Nat) (f0 : LinkChain → LinkChain) (l : List LinkChain) (hf : ∀ y, (f0 y).chainId = y.chainId) (hn : noDupChains l) (x : LinkChain) (h : x ∈ updateChain cid0 f0 l) : (x ∈ l ∧ x.chainId ≠ cid0) ∨ ∃ y ∈ l, y.chainId = cid0 ∧ x = f0 y := by
  rw [noDupChains_n_hh] at hn; exact updateChain_chainId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findChain_pk_hh (cid0 : Nat) (l : List LinkChain) (e : LinkChain) (h : findChain cid0 l = some e) : e ∈ l ∧ (e.chainId == cid0) := by
  induction l generalizing e with
  | nil => simp [findChain] at h
  | cons a0 t ih => first | grind [findChain] | (simp only [findChain] at h; (repeat' split at h) <;> grind)
grind_pattern findChain_pk_hh => findChain cid0 l, some e
theorem findChain_pk (cid0 : Nat) (l : List LinkChain) (e : LinkChain) (h : findChain cid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findChain] at h
  | cons a0 t ih => first | grind [findChain] | (simp only [findChain] at h; (repeat' split at h) <;> grind)
theorem sumCompleted_ml_hh  (l : List LinkChain) (e : LinkChain) (h : e ∈ l) : sumCompleted  [e] ≤ sumCompleted  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumCompleted]; omega
                    · have := ih g; simp only [sumCompleted] at *; omega
grind_pattern sumCompleted_ml_hh => sumCompleted  l, e ∈ l
theorem co (k : Nat) (l : List LinkCqe) (c : LinkCqe) (h : completedOrdered k l) (hc : c.seqIdx = k + l.length) : completedOrdered k (l ++ [c]) := by
  induction l generalizing k with
  | nil => exact ⟨by simpa using hc, trivial⟩
  | cons a t ih => exact ⟨h.1, ih _ h.2 (by simp at hc; omega)⟩
theorem po (k : Nat) (l : List SqeNode) (c : SqeNode) (h : pendingOrdered k l) (hc : c.seqIdx = k + l.length) : pendingOrdered k (l ++ [c]) := by
  induction l generalizing k with
  | nil => exact ⟨by simpa using hc, trivial⟩
  | cons a t ih => exact ⟨h.1, ih _ h.2 (by simp at hc; omega)⟩
theorem fc (i : Nat) (l : List LinkChain) (c : LinkChain) (h : findChain i l = some c) : c ∈ l ∧ c.chainId = i := by
  induction l with
  | nil => simp [findChain] at h
  | cons a t ih => simp only [findChain] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem uc (i : Nat) (f : LinkChain → LinkChain) (l : List LinkChain) (c : LinkChain) (h : findChain i l = some c) (x : LinkChain) (hx : x ∈ updateChain i f l) : x = f c ∨ x ∈ l := by
  induction l with
  | nil => simp [updateChain] at hx
  | cons a t ih => simp only [findChain] at h; simp only [updateChain] at hx; split at h
                   · rename_i d; rw [if_pos d] at hx; cases h; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inl g
                     · exact Or.inr (by simp [g])
                   · rename_i d; rw [if_neg d] at hx; rcases List.mem_cons.1 hx with g | g
                     · exact Or.inr (by simp [g])
                     · rcases ih h g with q | q
                       · exact Or.inl q
                       · exact Or.inr (by simp [q])
theorem uf (i : Nat) (f : LinkChain → LinkChain) (hf : ∀ x, (f x).chainId = x.chainId) (l : List LinkChain) (c : LinkChain) (h : findChain i l = some c) : findChain i (updateChain i f l) = some (f c) := by
  induction l with
  | nil => simp [findChain] at h
  | cons a t ih => simp only [findChain] at h; simp only [updateChain]; split at h
                   · rename_i d; cases h; rw [if_pos d]; simp only [findChain, hf]; rw [if_pos d]
                   · rename_i d; rw [if_neg d]; simp only [findChain]; rw [if_neg d]; exact ih h
theorem hq (s : LinkState) (i : Nat) (c : LinkChain) (a : SqeNode) (t : List SqeNode) (h : ValidLinkState s) (e : findChain i s.chains = some c) (p : c.pending = a :: t) : a.seqIdx = c.completed.length ∧ pendingOrdered (c.completed.length + 1) t ∧ completedOrdered 0 c.completed ∧ c.completed.length + 1 + t.length = c.nextSeq := by
  have v := h.2.1 c (fc _ _ _ e).1; rw [p] at v; simp only [pendingOrdered, List.length_cons] at v
  exact ⟨v.2.2.1.1, v.2.2.1.2, v.2.1, by omega⟩
--nohint fc
--nohint uc
--nohint uf
--nohint hq

set_option maxHeartbeats 0 in
theorem step_ok (s : LinkState) (op : LinkOp) (h : ValidLinkState s) : ValidLinkState (stepLink s op) := by
  have hv0 := h
  simp only [ValidLinkState] at h
  cases op <;> (try simp only [stepLink]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidLinkState]); (repeat' apply And.intro)))
  · grind [findChain, findChain_mem, findChain_none, findChain_isNone, findChain_gs, findChain_gn, findChain_pk]
  · grind [findChain, noDupChains, findChain_mem, findChain_none, findChain_isNone, findChain_gs, findChain_gn, noDupChains_ap_id, findChain_pk]
  · grind [findChain, completedOrdered, pendingOrdered, isErrResult, findChain_mem, findChain_none, findChain_isNone, findChain_gs, findChain_gn, findChain_pk, co, po]
  · grind [findChain, sumCompleted, findChain_mem, findChain_none, findChain_isNone, sumCompleted_findChain_le, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, sumCompleted_findChain_fle, findChain_pk]
  · grind [findChain, updateChain, noDupChains, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, updateChain_length, findChain_gs, findChain_gn, noDupChains_ap_id, noDupChains_updateChain_id, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk]
  · grind [findChain, updateChain, completedOrdered, pendingOrdered, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, updateChain_length, findChain_gs, findChain_gn, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, findChain_pk, co, po]
  · grind [findChain, updateChain, sumCompleted, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, findChain_pk]
  · grind [findChain, updateChain, noDupChains, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, updateChain_length, findChain_gs, findChain_gn, noDupChains_ap_id, noDupChains_updateChain_id, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk]
  · grind [findChain, updateChain, completedOrdered, pendingOrdered, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, updateChain_length, findChain_gs, findChain_gn, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, findChain_pk, co, po]
  · grind [findChain, updateChain, sumCompleted, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, findChain_pk]
  · grind [findChain, updateChain, noDupChains, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, updateChain_length, findChain_gs, findChain_gn, noDupChains_ap_id, noDupChains_updateChain_id, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk]
  · grind [findChain, updateChain, completedOrdered, pendingOrdered, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, updateChain_length, findChain_gs, findChain_gn, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, findChain_pk, co, po]
  · grind [findChain, updateChain, sumCompleted, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, findChain_pk]
  · grind [findChain, updateChain, noDupChains, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, updateChain_length, findChain_gs, findChain_gn, noDupChains_ap_id, noDupChains_updateChain_id, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk]
  · intro x hx
    rename_i c e _ a t p _ _
    have q := hq s _ _ _ _ h e p
    rcases uc _ _ _ _ e x hx with g | g
    · subst g; simp only [List.length_append, List.length_cons, List.length_nil]
      refine ⟨by omega, co _ _ _ q.2.2.1 (by simp only; omega), q.2.1, fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl⟩⟩
    · exact h.2.1 x g
  · grind [findChain, updateChain, sumCompleted, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, findChain_pk]
theorem run_ok (ops : List LinkOp) : ∀ s, ValidLinkState s → ValidLinkState (runLink s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidLinkState (initLink ) := by
  first | (simp [ValidLinkState, initLink, findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; done) | grind [ValidLinkState, initLink, findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po] | (simp [ValidLinkState, initLink, findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; omega)
theorem reach_ok  (ops : List LinkOp) : ValidLinkState (runLink (initLink ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runLink (initLink ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidLinkState, initLink, findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; done) | grind [ValidLinkState, initLink, findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po] | (simp [ValidLinkState, initLink, findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; omega))
  · rename_i s i c a t b v h e p _
    have q := hq s _ _ _ _ h e p
    show ∃ ch' res, findChain i (stepLink s (LinkOp.execHead i b v)).chains = some ch' ∧ _
    simp only [stepLink, e, p]
    split
    · exact ⟨_, _, uf _ _ (fun _ => by rfl) _ _ e, by simp only [q.1]; rfl, co _ _ _ q.2.2.1 (by simp only; omega)⟩
    · split
      · exact ⟨_, _, uf _ _ (fun _ => by rfl) _ _ e, by simp only [q.1]; rfl, co _ _ _ q.2.2.1 (by simp only; omega)⟩
      · exact ⟨_, _, uf _ _ (fun _ => by rfl) _ _ e, by simp only [q.1]; rfl, co _ _ _ q.2.2.1 (by simp only; omega)⟩
  · (simp_all [findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, initLink, stepLink, runLink, ValidLinkState, linkWitnessTrace, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; done)
  · (simp_all [findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, initLink, stepLink, runLink, ValidLinkState, linkWitnessTrace, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; done)
  · (simp_all [findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, initLink, stepLink, runLink, ValidLinkState, linkWitnessTrace, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; done)
  · (simp_all [findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, initLink, stepLink, runLink, ValidLinkState, linkWitnessTrace, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; done)
  · (simp_all [findChain, updateChain, noDupChains, completedOrdered, pendingOrdered, sumCompleted, isErrResult, initLink, stepLink, runLink, ValidLinkState, linkWitnessTrace, findChain_mem, findChain_none, findChain_isNone, updateChain_mem, updateChain_same, updateChain_other, sumCompleted_updateChain, sumCompleted_findChain_le, updateChain_length, sumCompleted_append, findChain_gs, findChain_gn, sumCompleted_app_add, noDupChains_ap_id, noDupChains_updateChain_id, sumCompleted_findChain_fle, updateChain_yw, updateChain_findChain_fs, updateChain_findChain_fo, updateChain_noDupChains_yk, findChain_pk, co, po]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
