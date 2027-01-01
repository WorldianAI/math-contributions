/-
  AutoPrize (autoprize.org), problem linux-net-xt-recent-hitcount-lru-fsm
  Accepted 2026-12-31, proof id 60176, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEntry_mem (k : Nat) (l : List RecentEntry) (e : RecentEntry) (h : findEntry k l = some e) : e ∈ l ∧ e.ip = k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_none (k : Nat) (l : List RecentEntry) (h : findEntry k l = none) : ∀ e ∈ l, e.ip ≠ k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_isNone (k : Nat) (l : List RecentEntry) (h : (findEntry k l).isSome = false) : findEntry k l = none := by
  induction l <;> first | grind [findEntry, Option.isSome] | grind (splits := 20) [findEntry, Option.isSome, Option.isSome]
theorem removeEntry_len (k : Nat) (l : List RecentEntry) (e : RecentEntry) (h : findEntry k l = some e) : (removeEntry k l).length + 1 = l.length := by
  induction l <;> first | grind [findEntry, removeEntry] | grind (splits := 20) [findEntry, removeEntry, Option.isSome]
theorem removeEntry_mem (k : Nat) (l : List RecentEntry) (x : RecentEntry) (h : x ∈ removeEntry k l) : x ∈ l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem allLeq_cat (k : Nat) (l m : List Nat) : allLeq k (l ++ m) ↔ allLeq k l ∧ allLeq k m := by
  induction l <;> first | grind [allLeq] | grind (splits := 20) [allLeq, Option.isSome]
theorem allLeq_mono (k j : Nat) (l : List Nat) (h : allLeq k l) (hj : k ≤ j) : allLeq j l := by
  induction l <;> first | grind [allLeq] | grind (splits := 20) [allLeq, Option.isSome]
theorem findEntry_gs (ip : Nat) (l : List RecentEntry) (x : RecentEntry) (h : findEntry ip l = some x) : x ∈ l ∧ (x.ip == ip) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_gn (ip : Nat) (l : List RecentEntry) (h : findEntry ip l = none) : ∀ x ∈ l, ¬(x.ip == ip) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem removeEntry_gm (ip : Nat) (l : List RecentEntry) (x : RecentEntry) (h : x ∈ removeEntry ip l) : x ∈ l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem removeEntry_gk (ip : Nat) (l : List RecentEntry) (x : RecentEntry) (h : x ∈ l) (hc : ¬(x.ip == ip)) : x ∈ removeEntry ip l := by
  induction l <;> first | grind [removeEntry] | grind (splits := 20) [removeEntry, Option.isSome]
theorem removeEntry_findEntry_gl (ip : Nat) (l : List RecentEntry) (h : (findEntry ip l).isSome = true) : (removeEntry ip l).length + 1 = l.length := by
  induction l <;> first | grind [removeEntry, findEntry, Option.isSome] | grind (splits := 20) [removeEntry, findEntry, Option.isSome, Option.isSome]
theorem allLeq_gp (bound : Nat) (l : List Nat) : allLeq bound l ↔ ∀ x ∈ l, (x ≤ bound) := by
  induction l <;> first | grind [allLeq] | grind (splits := 20) [allLeq, Option.isSome]
theorem allValidRecent_gp (now pktCap : Nat) (l : List RecentEntry) : allValidRecent now pktCap l ↔ ∀ x ∈ l, (1 ≤ x.stamps.length ∧ x.stamps.length ≤ pktCap ∧ allLeq now x.stamps ∧ allNonInc x.stamps) := by
  induction l <;> first | grind [allValidRecent] | grind (splits := 20) [allValidRecent, Option.isSome]
theorem allNonInc_so (a : Nat) (l : List Nat) : allNonInc (a :: l) ↔ (∀ x ∈ l, x ≤ a) ∧ allNonInc l := by
  induction l generalizing a <;> first | grind [allNonInc] | grind (splits := 20) [allNonInc, Option.isSome]
theorem allNonInc_st (a : Nat) (l : List Nat) (h : allNonInc (a :: l)) : allNonInc l := by
  induction l <;> first | grind [allNonInc] | grind (splits := 20) [allNonInc, Option.isSome]
theorem allNonInc_sa (b : Nat) (l : List Nat) (h : allNonInc l) (h2 : ∀ x ∈ l, b ≤ x) : allNonInc (l ++ [b]) := by
  induction l <;> first | grind [allNonInc, allNonInc_so] | grind (splits := 20) [allNonInc, allNonInc_so, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem countInWindow_app_add (now win : Nat) (l m : List Nat) : countInWindow now win (l ++ m) = countInWindow now win l + countInWindow now win m := by
  induction l <;> first | grind [countInWindow] | grind (splits := 20) [countInWindow, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
theorem entryIps_i_hh (l : List RecentEntry) : entryIps l = l.map (·.ip) := by
  induction l <;> simp_all [entryIps]
theorem noDupNat_entryIps_ap_id (a : RecentEntry) (l : List RecentEntry) (h : noDupNat (entryIps l)) (h2 : ∀ x ∈ l, x.ip ≠ a.ip) : noDupNat (entryIps (l ++ [a])) := by
  rw [entryIps_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeEntry_ip_s_hh (ip : Nat) (l : List RecentEntry) : ((removeEntry ip l).map (·.ip)).Sublist (l.map (·.ip)) := by
  induction l with
  | nil => simp [removeEntry]
  | cons a0 t ih =>
    simp only [removeEntry, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_entryIps_removeEntry_id (ip : Nat) (l : List RecentEntry) (h : noDupNat (entryIps l)) : noDupNat (entryIps (removeEntry ip l)) := by
  rw [entryIps_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (removeEntry_ip_s_hh ip l)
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
theorem noDupNat_RecentEntry_ip_uq_hh (l : List RecentEntry) (hn : noDupNat (l.map (·.ip))) (x y : RecentEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.ip = y.ip) : x = y := by
  rw [noDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem noDupNat_RecentEntry_ip_ax_hh (l : List RecentEntry) (a : RecentEntry) (hn : noDupNat (l.map (·.ip))) (h : ∀ y ∈ l, y.ip ≠ a.ip) : noDupNat ((l ++ [a]).map (·.ip)) := by
  rw [noDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem findEntry_pk_hh (ip0 : Nat) (l : List RecentEntry) (e : RecentEntry) (h : findEntry ip0 l = some e) : e ∈ l ∧ (e.ip == ip0) := by
  induction l generalizing e with
  | nil => simp [findEntry] at h
  | cons a0 t ih => first | grind [findEntry] | (simp only [findEntry] at h; (repeat' split at h) <;> grind)
grind_pattern findEntry_pk_hh => findEntry ip0 l, some e
theorem findEntry_pk (ip0 : Nat) (l : List RecentEntry) (e : RecentEntry) (h : findEntry ip0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findEntry] at h
  | cons a0 t ih => first | grind [findEntry] | (simp only [findEntry] at h; (repeat' split at h) <;> grind)
theorem removeEntry_rz_hh (ip0 : Nat) (l : List RecentEntry) (h : ∀ y ∈ l, y.ip ≠ ip0) : removeEntry ip0 l = l := by
  induction l with
  | nil => simp [removeEntry]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [removeEntry, *]
theorem removeEntry_rk_hh (ip0 : Nat) (l : List RecentEntry) (hn : (l.map (·.ip)).Nodup) (x : RecentEntry) : x ∈ removeEntry ip0 l ↔ x ∈ l ∧ x.ip ≠ ip0 := by
  induction l with
  | nil => simp [removeEntry]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; have hz := removeEntry_rz_hh ip0 t; have hm : ∀ y ∈ t, y.ip ≠ a0.ip := fun y hy e => hn.1 (by rw [← e]; exact List.mem_map_of_mem hy)
    by_cases c : a0.ip = ip0
    · have w := hz (by rw [← c]; exact hm); simp [removeEntry, c, w]; grind
    · simp [removeEntry, c, i]; grind
theorem List_length_removeEntry_rm_hh  (ip0 : Nat) (l : List RecentEntry) (e : RecentEntry) (hn : (l.map (·.ip)).Nodup) (hm : e ∈ l) (hk : e.ip = ip0) : List.length  (removeEntry ip0 l) + List.length  [e] = List.length  l := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := removeEntry_rz_hh ip0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [removeEntry, List.length_cons, w, hk]; try omega
    · have := i g; have c : ¬ (a0.ip = ip0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [removeEntry, List.length_cons, c] at *; omega
theorem removeEntry_noDupNat_ri (ip0 : Nat) (l : List RecentEntry) (hn : noDupNat (l.map (·.ip))) (x : RecentEntry) (h : x ∈ removeEntry ip0 l) : x ∈ l ∧ x.ip ≠ ip0 := by
  rw [noDupNat_n_hh] at hn; exact (removeEntry_rk_hh _ l hn x).1 h
theorem List_length_removeEntry_noDupNat_rp_hh  (ip0 : Nat) (l : List RecentEntry) (e : RecentEntry) (hn : noDupNat (l.map (·.ip))) (hm : e ∈ l) (hk : e.ip = ip0) : List.length  (removeEntry ip0 l) + List.length  [e] = List.length  l := by
  rw [noDupNat_n_hh] at hn; exact List_length_removeEntry_rm_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern List_length_removeEntry_noDupNat_rp_hh => List.length  (removeEntry ip0 l), e ∈ l
theorem allNonInc_pw_hh (l : List Nat) : allNonInc l ↔ l.Pairwise (fun uu vv => vv ≤ uu) := by
  induction l with
  | nil => simp [allNonInc]
  | cons a t ih => first | (simp only [allNonInc, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [allNonInc]
    | cons c u =>
      simp only [allNonInc] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem allNonInc_sl_hh (l m : List Nat) (h : m.Sublist l) (h2 : allNonInc l) : allNonInc m := by
  rw [allNonInc_pw_hh] at *; exact h2.sublist h
theorem allNonInc_tail_sq (l : List Nat) (h : allNonInc l) : allNonInc l.tail := allNonInc_sl_hh _ _ (List.tail_sublist _) h
theorem allNonInc_dropLast_sq (l : List Nat) (h : allNonInc l) : allNonInc l.dropLast := allNonInc_sl_hh _ _ (List.dropLast_sublist _) h
--auto
theorem hf (x : Nat) (l : List Nat) : hasNat x l = false ↔ x ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a t ih => simp only [hasNat, List.mem_cons, not_or, ← ih]; by_cases c : a = x
                   · subst c; simp
                   · have c' : ¬ x = a := fun e => c e.symm
                     simp [c, c']
theorem nn (l : List Nat) : noDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a t ih => simp only [noDupNat, List.nodup_cons, ih, hf]
theorem em (l : List RecentEntry) : entryIps l = l.map (fun e => e.ip) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [entryIps, List.map_cons, ih]
theorem rs (k : Nat) (l : List RecentEntry) : (removeEntry k l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => simp only [removeEntry]; split
                   · exact List.sublist_cons_self _ _
                   · exact ih.cons_cons _
theorem re (k : Nat) (l : List RecentEntry) (h : noDupNat (entryIps l)) : hasNat k (entryIps (removeEntry k l)) = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [entryIps, noDupNat] at h; simp only [removeEntry]; split
                   · rename_i c; simp at c; rw [← c]; exact h.1
                   · rename_i c; simp only [entryIps, hasNat]; rw [if_neg c]; exact ih h.2
theorem fe (k : Nat) (l : List RecentEntry) (e : RecentEntry) (h : findEntry k l = some e) : e ∈ l := by
  induction l with
  | nil => simp [findEntry] at h
  | cons a t ih => simp only [findEntry] at h; split at h
                   · cases h; simp
                   · exact List.mem_cons_of_mem _ (ih h)
theorem fnn (k : Nat) (l : List RecentEntry) (h : findEntry k l = none) : hasNat k (entryIps l) = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [findEntry] at h; split at h
                   · cases h
                   · rename_i c; simp only [entryIps, hasNat]; rw [if_neg c]; exact ih h
theorem ds (l : List RecentEntry) : (dropLast l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons a t ih => cases t with
    | nil => exact List.nil_sublist _
    | cons b u => exact ih.cons_cons _
theorem dl (l : List RecentEntry) : (dropLast l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih => cases t with
    | nil => rfl
    | cons b u => simp only [dropLast, List.length_cons] at ih ⊢; omega
theorem al (b : Nat) (l : List Nat) : allLeq b l ↔ ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp [allLeq]
  | cons a t ih => simp only [allLeq, List.forall_mem_cons, ih]
theorem an (l : List Nat) : allNonInc l ↔ l.Pairwise (fun a b => b ≤ a) := by
  induction l with
  | nil => simp [allNonInc]
  | cons a t ih => cases t with
    | nil => simp [allNonInc]
    | cons b u =>
      simp only [allNonInc]; rw [ih, List.pairwise_cons (a := a)]
      constructor
      · intro g; refine ⟨fun x hx => ?_, g.2⟩; rcases List.mem_cons.1 hx with q | q
        · rw [q]; exact g.1
        · exact Nat.le_trans ((List.pairwise_cons.1 g.2).1 x q) g.1
      · exact fun g => ⟨g.1 b (by simp), g.2⟩
theorem tn (n : Nat) (l : List Nat) : takeN n l = l.take n := by
  induction n generalizing l with
  | zero => simp [takeN]
  | succ m ih => cases l with
    | nil => simp [takeN]
    | cons a t => simp only [takeN, ih, List.take_succ_cons]
theorem av (n p : Nat) (l : List RecentEntry) : allValidRecent n p l ↔ ∀ e ∈ l, 1 ≤ e.stamps.length ∧ e.stamps.length ≤ p ∧ allLeq n e.stamps ∧ allNonInc e.stamps := by
  induction l with
  | nil => simp [allValidRecent]
  | cons a t ih => simp only [allValidRecent, List.forall_mem_cons, ih, and_assoc]
theorem tk {l : List RecentEntry} (n p : Nat) (e : RecentEntry) (hp : 1 ≤ p) (he : e ∈ l) (h : allValidRecent n p l) : 1 ≤ (takeN p (n :: e.stamps)).length ∧ (takeN p (n :: e.stamps)).length ≤ p ∧ allLeq n (takeN p (n :: e.stamps)) ∧ allNonInc (takeN p (n :: e.stamps)) := by
  have q := (av _ _ _).1 h e he; have q3 := (al _ _).1 q.2.2.1; have q4 := (an _).1 q.2.2.2
  rw [tn, al, an]; refine ⟨by simp; omega, by simp; omega, fun x hx => ?_, ?_⟩
  · rcases List.mem_cons.1 (List.mem_of_mem_take hx) with g | g
    · rw [g]; exact Nat.le_refl _
    · exact q3 x g
  · exact (List.pairwise_cons.2 ⟨q3, q4⟩).sublist (List.take_sublist _ _)
theorem fo (j k : Nat) (n : k ≠ j) (l : List RecentEntry) : findEntry k (removeEntry j l) = findEntry k l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeEntry]; split
                   · rename_i c; simp at c; simp only [findEntry]; rw [if_neg (by simp [c]; exact fun e => n e.symm)]
                   · simp only [findEntry, ih]
--nohint hf
--nohint nn
--nohint em
--nohint rs
--nohint re
--nohint fe
--nohint fnn
--nohint ds
--nohint dl
--nohint al
--nohint an
--nohint tn
--nohint av
--nohint tk
--nohint fo

set_option maxHeartbeats 0 in
theorem step_ok (s : RecentState) (op : RecentOp) (h : ValidRecent s) : ValidRecent (stepRecent s op) := by
  simp only [ValidRecent] at h
  cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRecent]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · exact re _ _ (h.2.2.2.1)
  · grind [noDupNat, entryIps, findEntry, removeEntry, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, noDupNat_cat, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri]
  · grind [findEntry, removeEntry, takeN, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, findEntry_pk]
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).1
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).2.1
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).2.2.1
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).2.2.2
  · grind [findEntry, removeEntry, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allValidRecent_gp, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri]
  · grind [findEntry, removeEntry, takeN, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, findEntry_pk]
  · omega
  · omega
  · omega
  · omega
  · exact fnn _ _ (by assumption)
  · grind [noDupNat, entryIps, findEntry, findEntry_mem, findEntry_none, findEntry_isNone, noDupNat_cat, findEntry_gs, findEntry_gn, noDupNat_entryIps_ap_id, findEntry_pk]
  · assumption
  · grind [findEntry, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, findEntry_pk]
  · grind [findEntry, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, findEntry_pk]
  · omega
  · grind [findEntry, allLeq, findEntry_mem, findEntry_none, findEntry_isNone, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, allLeq_gp, findEntry_pk]
  · grind [findEntry, allNonInc, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, allNonInc_so, allNonInc_st, allNonInc_sa, findEntry_pk, allNonInc_tail_sq, allNonInc_dropLast_sq]
  · grind [findEntry, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, findEntry_pk]
  · grind [findEntry, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, findEntry_pk]
  · omega
  · omega
  · omega
  · omega
  · rw [hf, em]; intro g; exact (hf _ _).1 (fnn _ _ (by assumption)) (by rw [em]; exact ((ds _).map _).subset g)
  · have q := h.2.2.2.1; rw [nn, em] at q ⊢; exact q.sublist ((ds _).map _)
  · have q := dl s.entries; have r := h.2.2.2.2.1; have r1 := h.1; simp only [List.length_cons]; omega
  · grind [findEntry, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, findEntry_pk]
  · grind [findEntry, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, findEntry_pk]
  · omega
  · grind [findEntry, allLeq, findEntry_mem, findEntry_none, findEntry_isNone, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, allLeq_gp, findEntry_pk]
  · grind [findEntry, allNonInc, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, allNonInc_so, allNonInc_st, allNonInc_sa, findEntry_pk, allNonInc_tail_sq, allNonInc_dropLast_sq]
  · rw [av]; exact fun e he => (av _ _ _).1 h.2.2.2.2.2.1 e ((ds _).subset he)
  · have q := dl s.entries; have r := h.2.2.2.2.2.2.1; have r1 := h.1; simp only [List.length_cons]; omega
  · omega
  · omega
  · omega
  · omega
  · grind [noDupNat, entryIps, findEntry, findEntry_mem, findEntry_none, findEntry_isNone, noDupNat_cat, findEntry_gs, findEntry_gn, noDupNat_entryIps_ap_id, findEntry_pk]
  · omega
  · grind [findEntry, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, findEntry_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact re _ _ (h.2.2.2.1)
  · grind [noDupNat, entryIps, findEntry, removeEntry, countInWindow, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, noDupNat_cat, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri]
  · grind [findEntry, removeEntry, takeN, countInWindow, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, countInWindow_app_add, findEntry_pk]
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).1
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).2.1
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).2.2.1
  · exact (tk _ _ _ h.2.1 (fe _ _ _ (by assumption)) h.2.2.2.2.2.1).2.2.2
  · grind [findEntry, removeEntry, countInWindow, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allValidRecent_gp, countInWindow_app_add, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri]
  · grind [findEntry, removeEntry, takeN, countInWindow, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, countInWindow_app_add, findEntry_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [noDupNat, entryIps, findEntry, countInWindow, findEntry_mem, findEntry_none, findEntry_isNone, noDupNat_cat, findEntry_gs, findEntry_gn, countInWindow_app_add, noDupNat_entryIps_ap_id, findEntry_pk]
  · omega
  · grind [findEntry, countInWindow, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, countInWindow_app_add, findEntry_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [noDupNat, entryIps, findEntry, countInWindow, findEntry_mem, findEntry_none, findEntry_isNone, noDupNat_cat, findEntry_gs, findEntry_gn, countInWindow_app_add, noDupNat_entryIps_ap_id, findEntry_pk]
  · omega
  · grind [findEntry, countInWindow, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, findEntry_gs, findEntry_gn, countInWindow_app_add, findEntry_pk]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [noDupNat, entryIps, findEntry, removeEntry, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, noDupNat_cat, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri]
  · grind [findEntry, removeEntry, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, findEntry_pk]
  · grind [findEntry, removeEntry, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allValidRecent_gp, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri]
  · grind [findEntry, removeEntry, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, findEntry_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [noDupNat, entryIps, noDupNat_cat, noDupNat_entryIps_ap_id]
  · omega
  · rw [av]; intro e he; have q := (av _ _ _).1 h.2.2.2.2.2.1 e he; refine ⟨q.1, q.2.1, ?_, q.2.2.2⟩; rw [al]; exact fun x hx => Nat.le_trans ((al _ _).1 q.2.2.1 x hx) (Nat.le_add_right _ _)
  · omega
  · omega
theorem run_ok (ops : List RecentOp) : ∀ s, ValidRecent s → ValidRecent (runRecent s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (listTot pktTot win : Nat) : ValidRecent (initRecent listTot pktTot win) := by
  first | (simp [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done) | grind [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq] | (simp [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; omega)
theorem reach_ok (listTot pktTot win : Nat) (ops : List RecentOp) : ValidRecent (runRecent (initRecent listTot pktTot win) ops) := run_ok ops _ (init_ok listTot pktTot win)
grind_pattern reach_ok => runRecent (initRecent listTot pktTot win) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done) | grind [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq] | (simp [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; omega))
  · rename_i s i j v a n; cases e : findEntry i s.entries with
    | none => exact absurd e a
    | some x => simp only [stepRecent, e, findEntry]; rw [if_neg (by simpa using fun e : i = j => n e.symm)]; exact fo _ _ n _
  · rename_i s i v e l; have := v.1; simp only [stepRecent, e]; rw [if_neg (by omega)]; simp only [List.length_cons, dl]; omega
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · (simp_all [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, initRecent, stepRecent, runRecent, ValidRecent, recentWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done)
  · grind [ValidRecent, stepRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]
  · grind [ValidRecent, stepRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepRecent]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]))
  · (with_reducible apply run_ok; first | (simp [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; done) | grind [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq] | (simp [ValidRecent, initRecent, hasNat, noDupNat, entryIps, findEntry, removeEntry, dropLast, takeN, countInWindow, allLeq, allNonInc, allValidRecent, findEntry_mem, findEntry_none, findEntry_isNone, removeEntry_len, removeEntry_mem, hasNat_iff, hasNat_f, hasNat_app, noDupNat_cat, allLeq_cat, allLeq_mono, findEntry_gs, findEntry_gn, removeEntry_gm, removeEntry_gk, removeEntry_findEntry_gl, allLeq_gp, allValidRecent_gp, allNonInc_so, allNonInc_st, allNonInc_sa, hasNat_mt, hasNat_app_or, countInWindow_app_add, noDupNat_entryIps_ap_id, noDupNat_entryIps_removeEntry_id, findEntry_pk, removeEntry_noDupNat_ri, allNonInc_tail_sq, allNonInc_dropLast_sq]; omega))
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
