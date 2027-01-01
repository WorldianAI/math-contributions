/-
  AutoPrize (autoprize.org), problem linux-block-mq-deadline-dualq-fifo-batch-fsm
  Accepted 2026-12-31, proof id 60013, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeReqById_mem (k : Nat) (l : List MqdReq) (x : MqdReq) (h : x ∈ removeReqById k l) : x ∈ l := by
  induction l <;> first | grind [removeReqById] | grind (splits := 20) [removeReqById, Option.isSome]
theorem insertSortedBySector_ins_len (r : MqdReq) (l : List MqdReq) : (insertSortedBySector r l).length = l.length + 1 := by
  induction l <;> first | grind [insertSortedBySector] | grind (splits := 20) [insertSortedBySector, Option.isSome]
theorem insertSortedBySector_ins (r : MqdReq) (l : List MqdReq) (x : MqdReq) : x ∈ insertSortedBySector r l ↔ x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedBySector] | grind (splits := 20) [insertSortedBySector, Option.isSome]
theorem hasMqdReq_ex_reqId (k : Nat) (l : List MqdReq) : hasMqdReq k l = true ↔ ∃ e ∈ l, e.reqId = k := by
  induction l <;> first | grind [hasMqdReq] | grind (splits := 20) [hasMqdReq, Option.isSome]
theorem removeReqById_gm (rid : Nat) (l : List MqdReq) (x : MqdReq) (h : x ∈ removeReqById rid l) : x ∈ l := by
  induction l <;> first | grind [removeReqById] | grind (splits := 20) [removeReqById, Option.isSome]
theorem removeReqById_gk (rid : Nat) (l : List MqdReq) (x : MqdReq) (h : x ∈ l) (hc : ¬(x.reqId == rid)) : x ∈ removeReqById rid l := by
  induction l <;> first | grind [removeReqById] | grind (splits := 20) [removeReqById, Option.isSome]
theorem hasMqdReq_gx (rid : Nat) (l : List MqdReq) : hasMqdReq rid l = true ↔ ∃ x ∈ l, ((x.reqId == rid)) := by
  induction l <;> first | grind [hasMqdReq] | grind (splits := 20) [hasMqdReq, Option.isSome]
theorem findGeSector_gs (sec : Nat) (l : List MqdReq) (x : MqdReq) (h : findGeSector sec l = some x) : x ∈ l ∧ (sec ≤ x.sector) := by
  induction l <;> first | grind [findGeSector] | grind (splits := 20) [findGeSector, Option.isSome]
theorem findGeSector_gn (sec : Nat) (l : List MqdReq) (h : findGeSector sec l = none) : ∀ x ∈ l, ¬(sec ≤ x.sector) := by
  induction l <;> first | grind [findGeSector] | grind (splits := 20) [findGeSector, Option.isSome]
theorem isSortedBySector_so (a : MqdReq) (l : List MqdReq) : isSortedBySector (a :: l) ↔ (∀ x ∈ l, a.sector ≤ x.sector) ∧ isSortedBySector l := by
  induction l generalizing a <;> first | grind [isSortedBySector] | grind (splits := 20) [isSortedBySector, Option.isSome]
theorem isSortedBySector_st (a : MqdReq) (l : List MqdReq) (h : isSortedBySector (a :: l)) : isSortedBySector l := by
  induction l <;> first | grind [isSortedBySector] | grind (splits := 20) [isSortedBySector, Option.isSome]
theorem isSortedBySector_sa (b : MqdReq) (l : List MqdReq) (h : isSortedBySector l) (h2 : ∀ x ∈ l, x.sector ≤ b.sector) : isSortedBySector (l ++ [b]) := by
  induction l <;> first | grind [isSortedBySector, isSortedBySector_so] | grind (splits := 20) [isSortedBySector, isSortedBySector_so, Option.isSome]
theorem insertSortedBySector_mem (r x : MqdReq) (l : List MqdReq) (h : x ∈ insertSortedBySector r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSortedBySector] | grind (splits := 20) [insertSortedBySector, Option.isSome]
theorem insertSortedBySector_isSortedBySector_si (r : MqdReq) (l : List MqdReq) (h : isSortedBySector l) : isSortedBySector (insertSortedBySector r l) := by
  induction l <;> first | grind [insertSortedBySector, isSortedBySector, isSortedBySector_so, insertSortedBySector_mem] | grind (splits := 20) [insertSortedBySector, isSortedBySector, isSortedBySector_so, insertSortedBySector_mem, Option.isSome]
theorem isSortedByExpires_so (a : MqdReq) (l : List MqdReq) : isSortedByExpires (a :: l) ↔ (∀ x ∈ l, a.expires ≤ x.expires) ∧ isSortedByExpires l := by
  induction l generalizing a <;> first | grind [isSortedByExpires] | grind (splits := 20) [isSortedByExpires, Option.isSome]
theorem isSortedByExpires_st (a : MqdReq) (l : List MqdReq) (h : isSortedByExpires (a :: l)) : isSortedByExpires l := by
  induction l <;> first | grind [isSortedByExpires] | grind (splits := 20) [isSortedByExpires, Option.isSome]
theorem isSortedByExpires_sa (b : MqdReq) (l : List MqdReq) (h : isSortedByExpires l) (h2 : ∀ x ∈ l, x.expires ≤ b.expires) : isSortedByExpires (l ++ [b]) := by
  induction l <;> first | grind [isSortedByExpires, isSortedByExpires_so] | grind (splits := 20) [isSortedByExpires, isSortedByExpires_so, Option.isSome]
theorem hasMqdReq_app_or (rid : Nat) (l m : List MqdReq) : hasMqdReq rid (l ++ m) = (hasMqdReq rid l || hasMqdReq rid m) := by
  induction l <;> first | grind [hasMqdReq] | grind (splits := 20) [hasMqdReq, Option.isSome]
theorem noDupMqdReqs_n_hh (l : List MqdReq) : (noDupMqdReqs l) ↔ (l.map (·.reqId)).Nodup := by
  induction l with
  | nil => simp [noDupMqdReqs]
  | cons a0 t ih => simp only [noDupMqdReqs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupMqdReqs_ap_id (a : MqdReq) (l : List MqdReq) (h : noDupMqdReqs l) (h2 : ∀ x ∈ l, x.reqId ≠ a.reqId) : noDupMqdReqs (l ++ [a]) := by
  rw [noDupMqdReqs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeReqById_reqId_s_hh (rid : Nat) (l : List MqdReq) : ((removeReqById rid l).map (·.reqId)).Sublist (l.map (·.reqId)) := by
  induction l with
  | nil => simp [removeReqById]
  | cons a0 t ih =>
    simp only [removeReqById, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupMqdReqs_removeReqById_id (rid : Nat) (l : List MqdReq) (h : noDupMqdReqs l) : noDupMqdReqs (removeReqById rid l) := by
  rw [noDupMqdReqs_n_hh] at h ⊢; exact h.sublist (removeReqById_reqId_s_hh rid l)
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
theorem noDupMqdReqs_MqdReq_reqId_uq_hh (l : List MqdReq) (hn : noDupMqdReqs l) (x y : MqdReq) (hx : x ∈ l) (hy : y ∈ l) (e : x.reqId = y.reqId) : x = y := by
  rw [noDupMqdReqs_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findGeSector_pk_hh (sec0 : Nat) (l : List MqdReq) (e : MqdReq) (h : findGeSector sec0 l = some e) : e ∈ l ∧ (sec0 ≤ e.sector) := by
  induction l generalizing e with
  | nil => simp [findGeSector] at h
  | cons a0 t ih => first | grind [findGeSector] | (simp only [findGeSector] at h; (repeat' split at h) <;> grind)
grind_pattern findGeSector_pk_hh => findGeSector sec0 l, some e
theorem findGeSector_pk (sec0 : Nat) (l : List MqdReq) (e : MqdReq) (h : findGeSector sec0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findGeSector] at h
  | cons a0 t ih => first | grind [findGeSector] | (simp only [findGeSector] at h; (repeat' split at h) <;> grind)
theorem removeReqById_rz_hh (rid0 : Nat) (l : List MqdReq) (h : ∀ y ∈ l, y.reqId ≠ rid0) : removeReqById rid0 l = l := by
  induction l with
  | nil => simp [removeReqById]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeReqById, *]
theorem removeReqById_rk_hh (rid0 : Nat) (l : List MqdReq) (hn : (l.map (·.reqId)).Nodup) (x : MqdReq) : x ∈ removeReqById rid0 l ↔ x ∈ l ∧ x.reqId ≠ rid0 := by
  induction l with
  | nil => simp [removeReqById]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeReqById_rz_hh rid0 t; have hm : ∀ y ∈ t, y.reqId ≠ a0.reqId := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.reqId = rid0
    · have w := hz (by rw [← c]; exact hm); simp [removeReqById, c, w]; grind
    · simp [removeReqById, c, i]; grind
theorem List_length_removeReqById_rm_hh  (rid0 : Nat) (l : List MqdReq) (e : MqdReq) (hn : (l.map (·.reqId)).Nodup) (hm : e ∈ l) (hk : e.reqId = rid0) : List.length  (removeReqById rid0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeReqById_rz_hh rid0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeReqById, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.reqId = rid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeReqById, List.length_cons, c] at *; omega
theorem removeReqById_noDupMqdReqs_ri (rid0 : Nat) (l : List MqdReq) (hn : noDupMqdReqs l) (x : MqdReq) (h : x ∈ removeReqById rid0 l) : x ∈ l ∧ x.reqId ≠ rid0 := by
  rw [noDupMqdReqs_n_hh] at hn; exact (removeReqById_rk_hh _ l hn x).1 h
theorem List_length_removeReqById_noDupMqdReqs_rp_hh  (rid0 : Nat) (l : List MqdReq) (e : MqdReq) (hn : noDupMqdReqs l) (hm : e ∈ l) (hk : e.reqId = rid0) : List.length  (removeReqById rid0 l) + List.length  [e] = List.length  l := by
  rw [noDupMqdReqs_n_hh] at hn; exact List_length_removeReqById_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeReqById_noDupMqdReqs_rp_hh => List.length  (removeReqById rid0 l), e ∈ l
theorem insertSortedBySector_ip_hh (r0 : MqdReq) (l : List MqdReq) : (insertSortedBySector r0 l).Perm (r0 :: l) := by
  induction l with
  | nil => simp [insertSortedBySector]
  | cons a0 t ih => simp only [insertSortedBySector]; split <;> first | exact List.Perm.refl _ | exact (ih.cons a0).trans (List.Perm.swap _ _ _)
theorem insertSortedBySector_im_hh (r0 : MqdReq) (l : List MqdReq) (x : MqdReq) : x ∈ insertSortedBySector r0 l ↔ x = r0 ∨ x ∈ l := by
  rw [(insertSortedBySector_ip_hh r0 l).mem_iff, List.mem_cons]
grind_pattern insertSortedBySector_im_hh => x ∈ insertSortedBySector r0 l
theorem insertSortedBySector_il_hh (r0 : MqdReq) (l : List MqdReq) : (insertSortedBySector r0 l).length = l.length + 1 := by
  rw [(insertSortedBySector_ip_hh r0 l).length_eq, List.length_cons]
grind_pattern insertSortedBySector_il_hh => (insertSortedBySector r0 l).length
theorem noDupMqdReqs_insertSortedBySector_reqId_in (r0 : MqdReq) (l : List MqdReq) (hn : noDupMqdReqs l) (h : ∀ y ∈ l, y.reqId ≠ r0.reqId) : noDupMqdReqs (insertSortedBySector r0 l) := by
  rw [noDupMqdReqs_n_hh] at hn ⊢; refine ((insertSortedBySector_ip_hh r0 l).map (·.reqId)).nodup_iff.2 ?_; rw [List.map_cons, List.nodup_cons]; exact ⟨by simpa using h, hn⟩
theorem isSortedBySector_pw_hh (l : List MqdReq) : isSortedBySector l ↔ l.Pairwise (fun uu vv => uu.sector ≤ vv.sector) := by
  induction l with
  | nil => simp [isSortedBySector]
  | cons a t ih => first | (simp only [isSortedBySector, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [isSortedBySector]
    | cons c u =>
      simp only [isSortedBySector] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem isSortedBySector_sl_hh (l m : List MqdReq) (h : m.Sublist l) (h2 : isSortedBySector l) : isSortedBySector m := by
  rw [isSortedBySector_pw_hh] at *; exact h2.sublist h
theorem isSortedBySector_tail_sq (l : List MqdReq) (h : isSortedBySector l) : isSortedBySector l.tail := isSortedBySector_sl_hh _ _ (List.tail_sublist _) h
theorem isSortedBySector_dropLast_sq (l : List MqdReq) (h : isSortedBySector l) : isSortedBySector l.dropLast := isSortedBySector_sl_hh _ _ (List.dropLast_sublist _) h
theorem isSortedByExpires_pw_hh (l : List MqdReq) : isSortedByExpires l ↔ l.Pairwise (fun uu vv => uu.expires ≤ vv.expires) := by
  induction l with
  | nil => simp [isSortedByExpires]
  | cons a t ih => first | (simp only [isSortedByExpires, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [isSortedByExpires]
    | cons c u =>
      simp only [isSortedByExpires] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem isSortedByExpires_sl_hh (l m : List MqdReq) (h : m.Sublist l) (h2 : isSortedByExpires l) : isSortedByExpires m := by
  rw [isSortedByExpires_pw_hh] at *; exact h2.sublist h
theorem isSortedByExpires_tail_sq (l : List MqdReq) (h : isSortedByExpires l) : isSortedByExpires l.tail := isSortedByExpires_sl_hh _ _ (List.tail_sublist _) h
theorem isSortedByExpires_dropLast_sq (l : List MqdReq) (h : isSortedByExpires l) : isSortedByExpires l.dropLast := isSortedByExpires_sl_hh _ _ (List.dropLast_sublist _) h
theorem noDupMqdReqs_pw_hh (l : List MqdReq) : noDupMqdReqs l ↔ l.Pairwise (fun uu vv => vv.reqId ≠ uu.reqId) := by
  induction l with
  | nil => simp [noDupMqdReqs]
  | cons a t ih => first | (simp only [noDupMqdReqs, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [noDupMqdReqs]
    | cons c u =>
      simp only [noDupMqdReqs] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem noDupMqdReqs_sl_hh (l m : List MqdReq) (h : m.Sublist l) (h2 : noDupMqdReqs l) : noDupMqdReqs m := by
  rw [noDupMqdReqs_pw_hh] at *; exact h2.sublist h
theorem noDupMqdReqs_tail_sq (l : List MqdReq) (h : noDupMqdReqs l) : noDupMqdReqs l.tail := noDupMqdReqs_sl_hh _ _ (List.tail_sublist _) h
theorem noDupMqdReqs_dropLast_sq (l : List MqdReq) (h : noDupMqdReqs l) : noDupMqdReqs l.dropLast := noDupMqdReqs_sl_hh _ _ (List.dropLast_sublist _) h
theorem removeReqById_sb_hh (rid0 : Nat) (l : List MqdReq) : (removeReqById rid0 l).Sublist l := by
  induction l with
  | nil => simp [removeReqById]
  | cons a0 t ih => simp only [removeReqById]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | exact List.Sublist.refl _
theorem isSortedBySector_removeReqById_sq (rid0 : Nat) (l : List MqdReq) (h : isSortedBySector l) : isSortedBySector (removeReqById rid0 l) := isSortedBySector_sl_hh _ _ (removeReqById_sb_hh rid0 l) h
theorem isSortedByExpires_removeReqById_sq (rid0 : Nat) (l : List MqdReq) (h : isSortedByExpires l) : isSortedByExpires (removeReqById rid0 l) := isSortedByExpires_sl_hh _ _ (removeReqById_sb_hh rid0 l) h
theorem noDupMqdReqs_removeReqById_sq (rid0 : Nat) (l : List MqdReq) (h : noDupMqdReqs l) : noDupMqdReqs (removeReqById rid0 l) := noDupMqdReqs_sl_hh _ _ (removeReqById_sb_hh rid0 l) h
--auto
theorem gm (k : Nat) (l : List MqdReq) (r : MqdReq) (h : findGeSector k l = some r) : r ∈ l := by
  induction l with
  | nil => simp [findGeSector] at h
  | cons a t ih => simp only [findGeSector] at h; grind
theorem pm (k : Nat) (l : List MqdReq) (r : MqdReq) (h : pickNextSector k l = some r) : r ∈ l := by
  simp only [pickNextSector] at h; split at h
  · rename_i q e; cases h; exact gm _ _ _ e
  · cases l <;> simp_all
theorem rl (l : List MqdReq) (r : MqdReq) (h : r ∈ l) : (removeReqById r.reqId l).length + 1 = l.length := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [removeReqById]; grind
theorem rm (k : Nat) (l : List MqdReq) (hn : noDupMqdReqs l) (q : MqdReq) : q ∈ removeReqById k l ↔ q ∈ l ∧ q.reqId ≠ k := by
  rw [noDupMqdReqs_n_hh] at hn; exact removeReqById_rk_hh _ l hn q
--nohint gm
--nohint pm
--nohint rl
--nohint rm

set_option maxHeartbeats 0 in
theorem step_ok (s : MqdState) (op : MqdOp) (h : ValidMqd s) : ValidMqd (stepMqd s op) := by
  simp only [ValidMqd] at h
  cases op <;> (try simp only [stepMqd]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMqd]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [isSortedBySector, sameReqSet, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq]
  · grind [isSortedByExpires, sameReqSet, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq]
  · grind [noDupMqdReqs, sameReqSet, noDupMqdReqs_ap_id, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq]
  · grind [noDupMqdReqs, sameReqSet, noDupMqdReqs_ap_id, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq]
  · grind [sameReqSet]
  · grind [sameReqSet]
  · grind [sameReqSet]
  · omega
  · omega
  · omega
  · omega
  · grind [insertSortedBySector, hasMqdReq, isSortedBySector, sameReqSet, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, hasMqdReq_gx, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, hasMqdReq_app_or, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq]
  · grind [hasMqdReq, isSortedByExpires, sameReqSet, hasMqdReq_ex_reqId, hasMqdReq_gx, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq]
  · grind [insertSortedBySector, hasMqdReq, noDupMqdReqs, sameReqSet, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, hasMqdReq_gx, insertSortedBySector_mem, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_insertSortedBySector_reqId_in, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq]
  · grind [hasMqdReq, noDupMqdReqs, sameReqSet, hasMqdReq_ex_reqId, hasMqdReq_gx, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq]
  · grind [insertSortedBySector, hasMqdReq, sameReqSet, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, hasMqdReq_gx, insertSortedBySector_mem, hasMqdReq_app_or]
  · grind [insertSortedBySector, hasMqdReq, sameReqSet, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, hasMqdReq_gx, insertSortedBySector_mem, hasMqdReq_app_or]
  · grind [hasMqdReq, sameReqSet, hasMqdReq_ex_reqId, hasMqdReq_gx, hasMqdReq_app_or]
  · grind [hasMqdReq, sameReqSet, hasMqdReq_ex_reqId, hasMqdReq_gx, hasMqdReq_app_or]
  · omega
  · omega
  · grind [findGeSector, pickNextSector, sameReqSet, findGeSector_gs, findGeSector_gn, findGeSector_pk]
  · grind [removeReqById, findGeSector, pickNextSector, isSortedBySector, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, findGeSector_pk, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedBySector_removeReqById_sq]
  · grind [removeReqById, findGeSector, pickNextSector, isSortedByExpires, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, findGeSector_gs, findGeSector_gn, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, findGeSector_pk, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, isSortedByExpires_removeReqById_sq]
  · grind [removeReqById, findGeSector, pickNextSector, noDupMqdReqs, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, findGeSector_gs, findGeSector_gn, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, noDupMqdReqs_removeReqById_sq]
  · grind [removeReqById, findGeSector, pickNextSector, noDupMqdReqs, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, findGeSector_gs, findGeSector_gn, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, noDupMqdReqs_removeReqById_sq]
  · have a := pm _ _ _ (by assumption); have u := h.2.2.2.2.2.2.1; have b := (u.2 _).1 a; have := rl _ _ a; have := rl _ _ b; have := u.1; omega
  · grind [removeReqById, findGeSector, pickNextSector, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, findGeSector_gs, findGeSector_gn, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]
  · grind [removeReqById, findGeSector, pickNextSector, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, findGeSector_gs, findGeSector_gn, findGeSector_pk]
  · have a := pm _ _ _ (by assumption); have u := h.2.2.2.2.2.2.1; have b := (u.2 _).1 a; have := rl _ _ b; have := h.2.2.2.2.2.2.2.2.1; omega
  · omega
  · omega
  · omega
  · grind [removeReqById, isSortedBySector, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedBySector_removeReqById_sq]
  · grind [isSortedByExpires, sameReqSet, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq]
  · grind [removeReqById, noDupMqdReqs, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, noDupMqdReqs_removeReqById_sq]
  · grind [noDupMqdReqs, sameReqSet, noDupMqdReqs_ap_id, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq]
  · grind [removeReqById, sameReqSet, removeReqById_mem, removeReqById_gm, removeReqById_gk]
  · intro q; rw [rm _ _ h.2.2.2.2.1]; have n := h.2.2.2.2.2.1; have e := h.2.2.2.2.2.2.1.2 q; rw [‹s.fifoList = _›] at n e; have n1 := n.1 q; rw [e, List.mem_cons]; constructor
    · rintro ⟨a | a, b⟩
      · exact absurd (by rw [a]) b
      · exact a
    · intro a; exact ⟨Or.inr a, n1 a⟩
  · grind [sameReqSet]
  · grind [sameReqSet]
  · omega
theorem run_ok (ops : List MqdOp) : ∀ s, ValidMqd s → ValidMqd (runMqd s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (expire batch : Nat) : ValidMqd (initMqd expire batch) := by
  first | (simp [ValidMqd, initMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done) | grind [ValidMqd, initMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq] | (simp [ValidMqd, initMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; omega)
theorem reach_ok (expire batch : Nat) (ops : List MqdOp) : ValidMqd (runMqd (initMqd expire batch) ops) := run_ok ops _ (init_ok expire batch)
grind_pattern reach_ok => runMqd (initMqd expire batch) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMqd, initMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done) | grind [ValidMqd, initMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq] | (simp [ValidMqd, initMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; omega))
  · grind [ValidMqd, stepMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]
  · grind [ValidMqd, stepMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]
  · grind [ValidMqd, stepMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]
  · grind [ValidMqd, stepMqd, insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · (simp_all [insertSortedBySector, removeReqById, hasMqdReq, findGeSector, pickNextSector, isSortedBySector, isSortedByExpires, noDupMqdReqs, sameReqSet, initMqd, stepMqd, runMqd, ValidMqd, mqdWitnessTrace, removeReqById_mem, insertSortedBySector_ins_len, insertSortedBySector_ins, hasMqdReq_ex_reqId, removeReqById_gm, removeReqById_gk, hasMqdReq_gx, findGeSector_gs, findGeSector_gn, isSortedBySector_so, isSortedBySector_st, isSortedBySector_sa, insertSortedBySector_mem, insertSortedBySector_isSortedBySector_si, isSortedByExpires_so, isSortedByExpires_st, isSortedByExpires_sa, hasMqdReq_app_or, noDupMqdReqs_ap_id, noDupMqdReqs_removeReqById_id, findGeSector_pk, removeReqById_noDupMqdReqs_ri, noDupMqdReqs_insertSortedBySector_reqId_in, isSortedBySector_tail_sq, isSortedBySector_dropLast_sq, isSortedByExpires_tail_sq, isSortedByExpires_dropLast_sq, noDupMqdReqs_tail_sq, noDupMqdReqs_dropLast_sq, isSortedBySector_removeReqById_sq, isSortedByExpires_removeReqById_sq, noDupMqdReqs_removeReqById_sq]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
