/-
  AutoPrize (autoprize.org), problem linux-net-ipv6-route-pmtu-expiry-minmtu-floor
  Accepted 2026-12-31, proof id 61157, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findEntry_mem (k : Nat) (l : List PmtuEntry) (e : PmtuEntry) (h : findEntry k l = some e) : e ∈ l ∧ e.dst = k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_none (k : Nat) (l : List PmtuEntry) (h : findEntry k l = none) : ∀ e ∈ l, e.dst ≠ k := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_isNone (k : Nat) (l : List PmtuEntry) (h : (findEntry k l).isSome = false) : findEntry k l = none := by
  induction l <;> first | grind [findEntry, Option.isSome] | grind (splits := 20) [findEntry, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem findEntry_gs (dst : Nat) (l : List PmtuEntry) (x : PmtuEntry) (h : findEntry dst l = some x) : x ∈ l ∧ (x.dst == dst) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem findEntry_gn (dst : Nat) (l : List PmtuEntry) (h : findEntry dst l = none) : ∀ x ∈ l, ¬(x.dst == dst) := by
  induction l <;> first | grind [findEntry] | grind (splits := 20) [findEntry, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_dst_ap_id (a : PmtuEntry) (l : List PmtuEntry) (h : NoDupNat (l.map (·.dst))) (h2 : ∀ x ∈ l, x.dst ≠ a.dst) : NoDupNat ((l ++ [a]).map (·.dst)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_PmtuEntry_dst_uq_hh (l : List PmtuEntry) (hn : NoDupNat (l.map (·.dst))) (x y : PmtuEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.dst = y.dst) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_PmtuEntry_dst_ax_hh (l : List PmtuEntry) (a : PmtuEntry) (hn : NoDupNat (l.map (·.dst))) (h : ∀ y ∈ l, y.dst ≠ a.dst) : NoDupNat ((l ++ [a]).map (·.dst)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem findEntry_pk_hh (dst0 : Nat) (l : List PmtuEntry) (e : PmtuEntry) (h : findEntry dst0 l = some e) : e ∈ l ∧ (e.dst == dst0) := by
  induction l generalizing e with
  | nil => simp [findEntry] at h
  | cons a0 t ih => first | grind [findEntry] | (simp only [findEntry] at h; (repeat' split at h) <;> grind)
grind_pattern findEntry_pk_hh => findEntry dst0 l, some e
theorem findEntry_pk (dst0 : Nat) (l : List PmtuEntry) (e : PmtuEntry) (h : findEntry dst0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findEntry] at h
  | cons a0 t ih => first | grind [findEntry] | (simp only [findEntry] at h; (repeat' split at h) <;> grind)
--auto
theorem fe (e : PmtuEntry) (l : List PmtuEntry) : findEntry e.dst (upsertEntry e l) = some e := by
  induction l with
  | nil => simp [upsertEntry, findEntry]
  | cons a r ih => simp only [upsertEntry]; split
                   · simp [findEntry]
                   · rename_i z; simp only [findEntry]; rw [if_neg z]; exact ih
theorem um (e : PmtuEntry) (l : List PmtuEntry) (x : PmtuEntry) (m : x ∈ upsertEntry e l) : x = e ∨ x ∈ l := by
  induction l with
  | nil => exact Or.inl (List.mem_singleton.1 m)
  | cons a r ih => simp only [upsertEntry] at m; split at m
                   · exact (List.mem_cons.1 m).imp id (List.mem_cons_of_mem _)
                   · rcases List.mem_cons.1 m with m | m
                     · rw [m]; exact Or.inr (by simp)
                     · exact (ih m).imp id (List.mem_cons_of_mem _)
theorem un (e : PmtuEntry) (l : List PmtuEntry) (h : NoDupNat (l.map (·.dst))) : NoDupNat ((upsertEntry e l).map (·.dst)) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a r ih => simp only [upsertEntry]; split
                   · rename_i z; have z : a.dst = e.dst := by simpa using z
                     refine ⟨?_, h.2⟩; have := h.1; dsimp only at this; rw [z] at this; exact this
                   · rename_i z; refine ⟨fun m => ?_, ih h.2⟩; obtain ⟨x, m, q⟩ := List.mem_map.1 m
                     rcases um _ _ _ m with m | m
                     · rw [m] at q; exact z (by simpa using q.symm)
                     · exact h.1 (List.mem_map.2 ⟨x, m, q⟩)
theorem fn (d : Nat) (l : List PmtuEntry) (h : d ∉ l.map (·.dst)) : findEntry d l = none := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, List.mem_cons, not_or] at h; simp only [findEntry]; rw [if_neg (by simpa using fun e => h.1 (Eq.symm e))]; exact ih h.2
theorem nf (p : PmtuEntry → Bool) (l : List PmtuEntry) (h : NoDupNat (l.map (·.dst))) : NoDupNat ((l.filter p).map (·.dst)) := by
  induction l with
  | nil => trivial
  | cons a r ih => rw [List.filter_cons]; split
                   · refine ⟨fun m => h.1 ?_, ih h.2⟩; obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨x, (List.mem_filter.1 m).1, q⟩
                   · exact ih h.2
theorem ff (d : Nat) (p : PmtuEntry → Bool) (l : List PmtuEntry) (h : NoDupNat (l.map (·.dst))) : findEntry d (l.filter p) = match findEntry d l with | none => none | some e => if p e = true then some e else none := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    rw [List.filter_cons]; by_cases z : (a.dst == d) = true
    · simp only [findEntry]; rw [if_pos z]; dsimp only; split
      · simp only [findEntry]; rw [if_pos z]
      · have z : a.dst = d := by simpa using z
        rw [ih h.2, fn d r (by rw [← z]; exact h.1)]
    · simp only [findEntry]; rw [if_neg z]; split
      · simp only [findEntry]; rw [if_neg z]; exact ih h.2
      · exact ih h.2
theorem step_ok (s : PmtuState) (o : PmtuOp) (h : ValidPmtu s) : ValidPmtu (stepPmtu s o) := by
  have ⟨h1, h2, h3, h4⟩ := h
  cases o with
  | advanceSec d => exact h
  | gcExpired => exact ⟨h1, h2, nf _ _ h3, fun e m => h4 e (List.mem_filter.1 m).1⟩
  | updatePmtu d r =>
    simp only [stepPmtu]; split
    · refine ⟨h1, h2, un _ _ h3, fun e m => ?_⟩; rcases um _ _ _ m with m | m
      · rw [m]; show ipv6MinMtu ≤ max ipv6MinMtu (min r s.devMtu) ∧ max ipv6MinMtu (min r s.devMtu) ≤ s.devMtu; omega
      · exact h4 e m
    · exact h
theorem up (s : PmtuState) (d r : Nat) (h : ValidPmtu s) (g : max ipv6MinMtu (min r s.devMtu) < lookupMtu s d) : lookupMtu (stepPmtu s (.updatePmtu d r)) d = max ipv6MinMtu (min r s.devMtu) := by
  have g' : Nat.max ipv6MinMtu (Nat.min r s.devMtu) < lookupMtu s d := g
  simp only [stepPmtu]; rw [if_pos g']; simp only [lookupMtu]
  rw [show d = (PmtuEntry.mk d (Nat.max ipv6MinMtu (Nat.min r s.devMtu)) (s.nowSec + s.pmtuTimeout)).dst from rfl, fe]
  dsimp only; rw [if_pos (by have := h.2.1; omega)]
--nohint fe
--nohint um
--nohint un
--nohint fn
--nohint nf
--nohint ff
--nohint up



theorem run_ok (ops : List PmtuOp) : ∀ s, ValidPmtu s → ValidPmtu (runPmtu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (devMtu pmtuTimeout : Nat) : ValidPmtu (initPmtu devMtu pmtuTimeout) := by
  first | (simp [ValidPmtu, initPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]; done) | grind [ValidPmtu, initPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk] | (simp [ValidPmtu, initPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]; omega)
theorem reach_ok (devMtu pmtuTimeout : Nat) (ops : List PmtuOp) : ValidPmtu (runPmtu (initPmtu devMtu pmtuTimeout) ops) := run_ok ops _ (init_ok devMtu pmtuTimeout)
grind_pattern reach_ok => runPmtu (initPmtu devMtu pmtuTimeout) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPmtu, initPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]; done) | grind [ValidPmtu, initPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk] | (simp [ValidPmtu, initPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]; omega))
  · grind [ValidPmtu, stepPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]
  · grind [ValidPmtu, stepPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]
  · grind [ValidPmtu, stepPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]
  · rename_i s h d; simp only [stepPmtu, lookupMtu, ff _ _ _ h.2.2.1]; cases findEntry d s.cache with
    | none => rfl
    | some e => dsimp only; by_cases z : s.nowSec < e.expiresAt
                · simp only [z, decide_true, if_true]
                · simp only [z, decide_false, if_false]; rfl
  · (simp_all [ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, pmtuWitness, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]; done)
  · rename_i s d r h a b; have := h.1; rw [up s d r h (by omega)]; omega
  · grind [ValidPmtu, stepPmtu, ipv6MinMtu, NoDupNat, findEntry, upsertEntry, lookupMtu, findEntry_mem, findEntry_none, findEntry_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, findEntry_gs, findEntry_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_dst_ap_id, findEntry_pk]
  · rename_i s d r h; by_cases z : max ipv6MinMtu (min r s.devMtu) < lookupMtu s d
    · rw [up s d r h z]; omega
    · have z' : ¬ Nat.max ipv6MinMtu (Nat.min r s.devMtu) < lookupMtu s d := z
      simp only [stepPmtu]; rw [if_neg z']; exact Nat.le_refl _
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
