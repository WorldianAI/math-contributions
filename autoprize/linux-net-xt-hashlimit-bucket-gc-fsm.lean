/-
  AutoPrize (autoprize.org), problem linux-net-xt-hashlimit-bucket-gc-fsm
  Accepted 2026-12-31, proof id 59827, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEntry_mem (k : Nat) (l : List HlEntry) (e : HlEntry) (h : findEntry k l = some e) : e ∈ l ∧ e.key = k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_none (k : Nat) (l : List HlEntry) (h : findEntry k l = none) : ∀ e ∈ l, e.key ≠ k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_isNone (k : Nat) (l : List HlEntry) (h : (findEntry k l).isSome = false) : findEntry k l = none := by
  induction l <;> first | grind [findEntry, Option.isSome] | grind (splits := 20) [findEntry, Option.isSome, Option.isSome]
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem replaceEntry_len_le (k : Nat) (ne : HlEntry) (l : List HlEntry) : (replaceEntry k ne l).length ≤ l.length := by
  induction l <;> first | grind [replaceEntry] | grind (splits := 20) [replaceEntry, Option.isSome]
theorem replaceEntry_len_eq (k : Nat) (ne : HlEntry) (l : List HlEntry) : (replaceEntry k ne l).length = l.length := by
  induction l <;> first | grind [replaceEntry] | grind (splits := 20) [replaceEntry, Option.isSome]
theorem filterLive_len_le (now : Nat) (l : List HlEntry) : (filterLive now l).length ≤ l.length := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem filterLive_sub (now : Nat) (l : List HlEntry) (x : HlEntry) (h : x ∈ filterLive now l) : x ∈ l := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem noDupNat_cat (l m : List Nat) : noDupNat (l ++ m) ↔ noDupNat l ∧ noDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [noDupNat, hasNat_iff] | grind (splits := 20) [noDupNat, hasNat_iff, Option.isSome]
theorem findEntry_gs (k : Nat) (l : List HlEntry) (x : HlEntry) (h : findEntry k l = some x) : x ∈ l ∧ (x.key == k) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_gn (k : Nat) (l : List HlEntry) (h : findEntry k l = none) : ∀ x ∈ l, ¬(x.key == k) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem filterLive_gm (now : Nat) (l : List HlEntry) (x : HlEntry) (h : x ∈ filterLive now l) : x ∈ l := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem filterLive_gi (now : Nat) (l : List HlEntry) (x : HlEntry) : x ∈ filterLive now l ↔ x ∈ l ∧ (now < x.expires) := by
  induction l <;> first | grind [filterLive] | grind (splits := 20) [filterLive, Option.isSome]
theorem allValidEntries_gp (now maxC : Nat) (l : List HlEntry) : allValidEntries now maxC l ↔ ∀ x ∈ l, (x.credit ≤ maxC ∧ x.prev ≤ now ∧ now < x.expires) := by
  induction l <;> first | grind [allValidEntries] | grind (splits := 20) [allValidEntries, Option.isSome]
theorem hasNat_mt (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem countDead_app_add (now : Nat) (l m : List HlEntry) : countDead now (l ++ m) = countDead now l + countDead now m := by
  induction l <;> first | grind [countDead] | grind (splits := 20) [countDead, Option.isSome]
theorem countDead_findEntry_ge (now : Nat) (k : Nat) (l : List HlEntry) (e : HlEntry) (h : findEntry k l = some e) : ((if now < e.expires then 0 else 1)) ≤ countDead now l := by
  induction l <;> first | grind [findEntry, countDead] | grind (splits := 20) [findEntry, countDead, Option.isSome]
theorem hasNat_m_hh (k : Nat) (l : List Nat) : hasNat k l = false ↔ k ∉ l := by
  induction l with
  | nil => simp [hasNat]
  | cons a0 t ih => simp only [hasNat]; first | grind | (split <;> grind)
theorem noDupNat_n_hh (l : List Nat) : (noDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [noDupNat]
  | cons a0 t ih => first | (simp only [noDupNat, List.nodup_cons, ih, hasNat_m_hh]; done) | grind [noDupNat, List.nodup_cons, hasNat_m_hh]
theorem entryKeys_i_hh (l : List HlEntry) : entryKeys l = l.map (·.key) := by
  induction l <;> simp_all [entryKeys]
theorem noDupNat_entryKeys_ap_id (a : HlEntry) (l : List HlEntry) (h : noDupNat (entryKeys l)) (h2 : ∀ x ∈ l, x.key ≠ a.key) : noDupNat (entryKeys (l ++ [a])) := by
  rw [entryKeys_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem filterLive_key_s_hh (now : Nat) (l : List HlEntry) : ((filterLive now l).map (·.key)).Sublist (l.map (·.key)) := by
  induction l with
  | nil => simp [filterLive]
  | cons a0 t ih =>
    simp only [filterLive, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupNat_entryKeys_filterLive_id (now : Nat) (l : List HlEntry) (h : noDupNat (entryKeys l)) : noDupNat (entryKeys (filterLive now l)) := by
  rw [entryKeys_i_hh] at h ⊢; rw [noDupNat_n_hh] at h ⊢; exact h.sublist (filterLive_key_s_hh now l)
theorem countDead_findEntry_fle (now : Nat) (k0 : Nat) (l0 : List HlEntry) (e0 : HlEntry) (h : findEntry k0 l0 = some e0) : (if now < e0.expires then 0 else 1) ≤ countDead now l0 := by
  induction l0 with
  | nil => simp [findEntry] at h
  | cons a0 t0 ih =>
    simp only [findEntry] at h; split at h
    · cases h; simp only [countDead]; omega
    · have := ih h; simp only [countDead]; omega
--w137
theorem ek (k : Nat) (l : List HlEntry) : hasNat k (entryKeys l) = false ↔ ∀ x ∈ l, x.key ≠ k := by
  induction l with
  | nil => simp [entryKeys, hasNat]
  | cons a t ih => simp only [entryKeys, hasNat]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; rw [ih]; simp [c]
theorem fe (k : Nat) (l : List HlEntry) : (findEntry k l = none → ∀ x ∈ l, x.key ≠ k) ∧ ∀ e, findEntry k l = some e → e ∈ l := by
  induction l with
  | nil => simp [findEntry]
  | cons a t ih => simp only [findEntry]; split
                   · simp
                   · rename_i c; simp at c; exact ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun g => by rw [g]; exact c) (ih.1 h x), fun e h => by simp [ih.2 e h]⟩
theorem av (n m : Nat) (l : List HlEntry) : allValidEntries n m l ↔ ∀ e ∈ l, e.credit ≤ m ∧ e.prev ≤ n ∧ n < e.expires := by
  induction l with
  | nil => simp [allValidEntries]
  | cons a t ih => simp [allValidEntries, ih, and_assoc]
theorem re (k : Nat) (x : HlEntry) (hx : x.key = k) (l : List HlEntry) : (replaceEntry k x l).length = l.length ∧ entryKeys (replaceEntry k x l) = entryKeys l ∧ ∀ y ∈ replaceEntry k x l, y ∈ l ∨ y = x := by
  induction l with
  | nil => simp [replaceEntry]
  | cons a t ih => simp only [replaceEntry]; split
                   · rename_i c; simp at c; refine ⟨rfl, by simp [entryKeys, hx, c], fun y hy => ?_⟩; rcases List.mem_cons.1 hy with g | g <;> simp [g]
                   · refine ⟨by simp [ih.1], by simp [entryKeys, ih.2.1], fun y hy => ?_⟩; rcases List.mem_cons.1 hy with g | g
                     · simp [g]
                     · rcases ih.2.2 y g with r | r <;> simp [r]
theorem fl (n : Nat) (l : List HlEntry) : (∀ y ∈ filterLive n l, y ∈ l ∧ n < y.expires) ∧ (filterLive n l).length + countDead n l = l.length ∧ (noDupNat (entryKeys l) → noDupNat (entryKeys (filterLive n l))) := by
  induction l with
  | nil => simp [filterLive, countDead]
  | cons a t ih => obtain ⟨p, q, r⟩ := ih; simp only [filterLive, countDead]; split
                   · rename_i c; refine ⟨fun y hy => ?_, by simp only [List.length_cons]; omega, fun h => ⟨(ek _ _).2 fun x hx => (ek _ _).1 h.1 x (p x hx).1, r h.2⟩⟩
                     rcases List.mem_cons.1 hy with g | g
                     · rw [g]; exact ⟨by simp, c⟩
                     · exact ⟨by simp [(p y g).1], (p y g).2⟩
                   · exact ⟨fun y hy => ⟨by simp [(p y hy).1], (p y hy).2⟩, by simp only [List.length_cons]; omega, fun h => r h.2⟩
theorem v1 (s : HlState) (k c a b d : Nat) (h : ValidHashlimit s) (hc : c ≤ s.maxCredit) (hz : a = b + d + s.tableFullDrops) : ValidHashlimit { s with entries := replaceEntry k { key := k, credit := c, prev := s.now, expires := s.now + s.expireTtl } s.entries, totalPkts := a, matched := b, rateDropped := d } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; have q := re k { key := k, credit := c, prev := s.now, expires := s.now + s.expireTtl } rfl s.entries
  refine ⟨b1, b2, b3, b4, by rw [q.2.1]; exact b5, by rw [q.1]; exact b6, (av _ _ _).2 fun e he => ?_, by rw [q.1]; exact b8, hz⟩
  rcases q.2.2 e he with g | g
  · exact (av _ _ _).1 b7 e g
  · rw [g]; exact ⟨hc, Nat.le_refl _, by dsimp only; omega⟩
theorem v2 (s : HlState) (k : Nat) (h : ValidHashlimit s) (e : findEntry k s.entries = none) (h1 : s.entries.length < s.maxEntries) : ValidHashlimit { s with entries := { key := k, credit := s.maxCredit - s.cost, prev := s.now, expires := s.now + s.expireTtl } :: s.entries, created := s.created + 1, totalPkts := s.totalPkts + 1, matched := s.matched + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  exact ⟨b1, b2, b3, b4, ⟨(ek _ _).2 ((fe _ _).1 e), b5⟩, h1, ⟨Nat.sub_le _ _, Nat.le_refl _, by dsimp only; omega, b7⟩, by simp only [List.length_cons]; omega, by dsimp only; omega⟩
theorem v3 (s : HlState) (d : Nat) (h : ValidHashlimit s) : ValidHashlimit { s with now := s.now + d, entries := filterLive (s.now + d) s.entries, gcExpired := s.gcExpired + countDead (s.now + d) s.entries } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; have q := fl (s.now + d) s.entries
  refine ⟨b1, b2, b3, b4, q.2.2 b5, by dsimp only; omega, (av _ _ _).2 fun e he => ?_, by dsimp only; omega, b9⟩
  have := q.1 e he; have z := (av _ _ _).1 b7 e this.1; exact ⟨z.1, by dsimp only; omega, this.2⟩
--stepalt have q := v1 s _ _ _ _ _ hv0 (by omega) (by have := hv0.2.2.2.2.2.2.2.2; omega); first | exact q.1 | exact q.2
--stepalt have q := v2 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2
--stepalt have q := v3 s _ hv0; first | exact q.1 | exact q.2

--nohint ek
--nohint fe
--nohint av
--nohint re
--nohint fl
--nohint v1
--nohint v2
--nohint v3
theorem fr (j k : Nat) (x : HlEntry) (hx : x.key = k) (l : List HlEntry) : (j ≠ k → findEntry j (replaceEntry k x l) = findEntry j l) ∧ ∀ e, findEntry k l = some e → findEntry k (replaceEntry k x l) = some x := by
  induction l with
  | nil => simp [replaceEntry, findEntry]
  | cons a t ih => simp only [replaceEntry]; by_cases c : a.key = k
                   · refine ⟨fun h => ?_, fun _ _ => by simp [c, findEntry, hx]⟩; simp [c, findEntry, hx, Ne.symm h]
                   · refine ⟨fun h => ?_, fun e he => ?_⟩
                     · simp [c, findEntry, ih.1 h]
                     · simp only [findEntry, beq_iff_eq, c, if_false] at he; simp [c, findEntry, ih.2 e he]
theorem fk (k : Nat) (l : List HlEntry) (e : HlEntry) (h : findEntry k l = some e) : e.key = k := by
  induction l with
  | nil => simp [findEntry] at h
  | cons a t ih => simp only [findEntry] at h; split at h
                   · rename_i c; cases h; simpa using c
                   · exact ih h
theorem ff (k n : Nat) (l : List HlEntry) (hn : noDupNat (entryKeys l)) (e : HlEntry) (h : findEntry k l = some e) : findEntry k (filterLive n l) = if n < e.expires then some e else none := by
  have no : ∀ t : List HlEntry, (∀ x ∈ t, x.key ≠ k) → findEntry k t = none := by
    intro t; induction t with
    | nil => intro _; rfl
    | cons a t ih => intro g; simp [findEntry, g a (by simp), ih (fun x hx => g x (by simp [hx]))]
  induction l with
  | nil => simp [findEntry] at h
  | cons a t ih => simp only [findEntry] at h; simp only [filterLive]; split at h
                   · rename_i c; cases h; split
                     · simp only [findEntry]; rw [if_pos c]
                     · simp at c; refine no _ fun x hx => ?_; rw [← c]; exact (ek _ _).1 hn.1 x ((fl n t).1 x hx).1
                   · rename_i c; split
                     · simp only [findEntry]; rw [if_neg c]; exact ih hn.2 h
                     · exact ih hn.2 h
theorem g1 (s : HlState) (k j : Nat) (h : j ≠ k) : findEntry j (stepHashlimit s (.packet k)).entries = findEntry j s.entries := by
  simp only [stepHashlimit]; split
  · split <;> exact (fr j k _ rfl _).1 h
  · split
    · simp only [findEntry]; rw [if_neg (by simpa using Ne.symm h)]
    · rfl
--nohint fr
--nohint fk
--nohint ff
--nohint g1
--genstep
theorem step_ok (s : HlState) (op : HlOp) (h : ValidHashlimit s) : ValidHashlimit (stepHashlimit s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ _ _ hv0 (by omega) (by have := hv0.2.2.2.2.2.2.2.2; omega)) | (exact v2 s _ hv0 (by assumption) (by assumption)) | (exact v3 s _ hv0) | (simp only [ValidHashlimit] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries] | simp_all [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries] | skip)
--endgenstep


theorem run_ok (ops : List HlOp) : ∀ s, ValidHashlimit s → ValidHashlimit (runHashlimit s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxE costIn maxC rateIn ttlIn : Nat) : ValidHashlimit (initHashlimit maxE costIn maxC rateIn ttlIn) := by
  first | (simp [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; done) | grind [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle] | (simp [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; omega)
theorem reach_ok (maxE costIn maxC rateIn ttlIn : Nat) (ops : List HlOp) : ValidHashlimit (runHashlimit (initHashlimit maxE costIn maxC rateIn ttlIn) ops) := run_ok ops _ (init_ok maxE costIn maxC rateIn ttlIn)
grind_pattern reach_ok => runHashlimit (initHashlimit maxE costIn maxC rateIn ttlIn) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; done) | grind [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle] | (simp [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; omega))
  · rename_i s k j h h1
    exact g1 s k j h1
  · (simp_all [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, initHashlimit, stepHashlimit, runHashlimit, ValidHashlimit, hlWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; done)
  · (simp_all [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, initHashlimit, stepHashlimit, runHashlimit, ValidHashlimit, hlWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; done)
  · (simp_all [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, initHashlimit, stepHashlimit, runHashlimit, ValidHashlimit, hlWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; done)
  · (simp_all [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, initHashlimit, stepHashlimit, runHashlimit, ValidHashlimit, hlWitnessOps, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; done)
  · rename_i s k e h h1 h2
    simp only [stepHashlimit, h1, if_pos h2]; exact (fr k k _ rfl _).2 _ h1
  · grind [ValidHashlimit, stepHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]
  · rename_i s k e h h1 h2
    simp only [stepHashlimit, h1, if_neg (Nat.not_le_of_lt h2)]; exact (fr k k _ rfl _).2 _ h1
  · rename_i s d k e h h1 h2
    exact (ff k _ _ h.2.2.2.2.1 e h1).trans (if_pos h2)
  · rename_i s d k e h h1 h2
    exact (ff k _ _ h.2.2.2.2.1 e h1).trans (if_neg (Nat.not_lt_of_le h2))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepHashlimit]) <;> (repeat' split) <;> first | rfl | grind [hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]))
  · (with_reducible apply run_ok; first | (simp [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; done) | grind [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle] | (simp [ValidHashlimit, initHashlimit, hasNat, noDupNat, entryKeys, findEntry, replaceEntry, filterLive, countDead, allValidEntries, findEntry_mem, findEntry_none, findEntry_isNone, hasNat_iff, hasNat_f, hasNat_app, replaceEntry_len_le, replaceEntry_len_eq, filterLive_len_le, filterLive_sub, noDupNat_cat, findEntry_gs, findEntry_gn, filterLive_gm, filterLive_gi, allValidEntries_gp, hasNat_mt, hasNat_app_or, countDead_app_add, countDead_findEntry_ge, noDupNat_entryKeys_ap_id, noDupNat_entryKeys_filterLive_id, countDead_findEntry_fle]; omega))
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
