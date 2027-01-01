/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-mte-tag-excl-fault-fsm
  Accepted 2026-12-31, proof id 60109, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findGranule_mem (k : Nat) (l : List MteGranule) (e : MteGranule) (h : findGranule k l = some e) : e ∈ l ∧ e.granuleIdx = k := by
  induction l <;> first | grind [findGranule] | grind (splits := 20) [findGranule, Option.isSome]
theorem findGranule_none (k : Nat) (l : List MteGranule) (h : findGranule k l = none) : ∀ e ∈ l, e.granuleIdx ≠ k := by
  induction l <;> first | grind [findGranule] | grind (splits := 20) [findGranule, Option.isSome]
theorem findGranule_isNone (k : Nat) (l : List MteGranule) (h : (findGranule k l).isSome = false) : findGranule k l = none := by
  induction l <;> first | grind [findGranule, Option.isSome] | grind (splits := 20) [findGranule, Option.isSome, Option.isSome]
theorem findGranule_gs (gidx : Nat) (l : List MteGranule) (x : MteGranule) (h : findGranule gidx l = some x) : x ∈ l ∧ (x.granuleIdx == gidx) := by
  induction l <;> first | grind [findGranule] | grind (splits := 20) [findGranule, Option.isSome]
theorem findGranule_gn (gidx : Nat) (l : List MteGranule) (h : findGranule gidx l = none) : ∀ x ∈ l, ¬(x.granuleIdx == gidx) := by
  induction l <;> first | grind [findGranule] | grind (splits := 20) [findGranule, Option.isSome]
theorem noDupGranules_n_hh (l : List MteGranule) : (noDupGranules l) ↔ (l.map (·.granuleIdx)).Nodup := by
  induction l with
  | nil => simp [noDupGranules]
  | cons a0 t ih => simp only [noDupGranules, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupGranules_ap_id (a : MteGranule) (l : List MteGranule) (h : noDupGranules l) (h2 : ∀ x ∈ l, x.granuleIdx ≠ a.granuleIdx) : noDupGranules (l ++ [a]) := by
  rw [noDupGranules_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem setGranule_granuleIdx_up_hh (gidx tag : Nat) (l : List MteGranule) (x : Nat) (h : x ∈ (setGranule gidx tag l).map (·.granuleIdx)) : x = gidx ∨ x ∈ l.map (·.granuleIdx) := by
  induction l with
  | nil => simpa [setGranule] using h
  | cons a0 t ih => simp only [setGranule] at h; (repeat' split at h) <;> simp only [List.map_cons, List.mem_cons] at h ⊢ <;> first | grind | (simp_all; done)
theorem setGranule_granuleIdx_un_hh (gidx tag : Nat) (l : List MteGranule) (h : (l.map (·.granuleIdx)).Nodup) : ((setGranule gidx tag l).map (·.granuleIdx)).Nodup := by
  induction l with
  | nil => simp [setGranule]
  | cons a0 t ih =>
    rw [List.map_cons, List.nodup_cons] at h; have i := ih h.2
    have u := setGranule_granuleIdx_up_hh gidx tag t
    simp only [setGranule]; (repeat' split) <;> simp only [List.map_cons, List.nodup_cons] <;> grind
theorem noDupGranules_setGranule_id (gidx tag : Nat) (l : List MteGranule) (h : noDupGranules l) : noDupGranules (setGranule gidx tag l) := by
  rw [noDupGranules_n_hh] at h ⊢; exact setGranule_granuleIdx_un_hh gidx tag l h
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
theorem noDupGranules_MteGranule_granuleIdx_uq_hh (l : List MteGranule) (hn : noDupGranules l) (x y : MteGranule) (hx : x ∈ l) (hy : y ∈ l) (e : x.granuleIdx = y.granuleIdx) : x = y := by
  rw [noDupGranules_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem findGranule_pk_hh (gidx0 : Nat) (l : List MteGranule) (e : MteGranule) (h : findGranule gidx0 l = some e) : e ∈ l ∧ (e.granuleIdx == gidx0) := by
  induction l generalizing e with
  | nil => simp [findGranule] at h
  | cons a0 t ih => first | grind [findGranule] | (simp only [findGranule] at h; (repeat' split at h) <;> grind)
grind_pattern findGranule_pk_hh => findGranule gidx0 l, some e
theorem findGranule_pk (gidx0 : Nat) (l : List MteGranule) (e : MteGranule) (h : findGranule gidx0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findGranule] at h
  | cons a0 t ih => first | grind [findGranule] | (simp only [findGranule] at h; (repeat' split at h) <;> grind)
--auto
--inv V2
def V2 (s : MteState) : Prop :=
  s.exclMask < 65536 ∧ noDupGranules s.granules ∧
  (∀ g, g ∈ s.granules → g.allocTag < 16) ∧
  s.sigsegvSync = s.syncFaults ∧ s.sigsegvAsync ≤ s.asyncFaults ∧
  (s.tfsrPending = true → s.sigsegvAsync < s.asyncFaults)
theorem v2 (s : MteState) (h : V2 s) : ValidMte s := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun e => by have := h.2.2.2.2.2 e; omega⟩
theorem il (sd e : Nat) (f : Nat) : irgScan sd e f < 16 := by
  induction f with
  | zero => simp [irgScan]
  | succ n ih => simp only [irgScan]; split
                 · exact Nat.mod_lt _ (by omega)
                 · exact ih
theorem is (sd e : Nat) (f : Nat) (hf : f ≤ 16) (j : Nat) (h1 : 16 - f ≤ j) (h2 : j < 16) (h3 : tagExcluded e ((sd + j) % 16) = false) : tagExcluded e (irgScan sd e f) = false := by
  induction f with
  | zero => omega
  | succ n ih => simp only [irgScan]; split
                 · rename_i c; simpa using c
                 · rename_i c; refine ih (by omega) ?_; by_cases g : j = 16 - (n + 1)
                   · subst g; exact absurd (by rw [h3]; rfl) c
                   · omega
theorem ie (e : Nat) (h : e < 65535) : ∃ c, c < 16 ∧ tagExcluded e c = false := by
  apply Classical.byContradiction; intro q
  have a : ∀ c, c < 16 → e / 2 ^ c % 2 = 1 := by
    intro c hc; apply Classical.byContradiction; intro r; apply q; refine ⟨c, hc, ?_⟩
    simp only [tagExcluded, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simpa using r
  have b : ∀ n, n ≤ 16 → e % 2 ^ n + 1 = 2 ^ n := by
    intro n; induction n with
    | zero => intro _; simp [Nat.mod_one]
    | succ n ih => intro hn; have i := ih (by omega); have j := a n (by omega); rw [Nat.mod_pow_succ, j, Nat.pow_succ]; omega
  have c := b 16 (by omega); have d := Nat.mod_le e (2 ^ 16); omega
theorem ir (sd e : Nat) (h : e < 65535) : tagExcluded e (irgTag sd e) = false := by
  obtain ⟨c, h1, h2⟩ := ie e h
  exact is sd e 16 (by omega) ((c + 16 - sd % 16) % 16) (by omega) (Nat.mod_lt _ (by omega)) (by rw [show (sd + (c + 16 - sd % 16) % 16) % 16 = c by omega]; exact h2)
theorem sgm (k v : Nat) (l : List MteGranule) (x : MteGranule) (h : x ∈ setGranule k v l) : x ∈ l ∨ x.allocTag = v := by
  induction l with
  | nil => simp [setGranule] at h; subst h; exact Or.inr rfl
  | cons a t ih =>
    simp only [setGranule] at h; split at h
    · rcases List.mem_cons.1 h with g | g
      · subst g; exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ g)
    · rcases List.mem_cons.1 h with g | g
      · subst g; exact Or.inl List.mem_cons_self
      · rcases ih g with q | q
        · exact Or.inl (List.mem_cons_of_mem _ q)
        · exact Or.inr q
--nohint sgm
--nohint v2
--nohint il
--nohint is
--nohint ie
--nohint ir

set_option maxHeartbeats 0 in
theorem step_ok (s : MteState) (op : MteOp) (h : V2 s) : V2 (stepMte s op) := by
  have hv0 := h
  simp only [V2] at h
  cases op <;> (try simp only [stepMte]) <;> (repeat' split) <;> (first | exact h | ((try simp only [V2]); (repeat' apply And.intro)))
  · assumption
  · grind [noDupGranules, noDupGranules_ap_id]
  · grind []
  · omega
  · omega
  · grind []
  · omega
  · grind [irgScan, irgTag, setGranule, noDupGranules, noDupGranules_ap_id, noDupGranules_setGranule_id]
  · intro g hg; rcases sgm _ _ _ _ hg with q | q
    · exact h.2.2.1 g q
    · rw [q]; exact il _ _ _
  · omega
  · omega
  · grind []
  · omega
  · grind [setGranule, noDupGranules, noDupGranules_ap_id, noDupGranules_setGranule_id]
  · intro g hg; rcases sgm _ _ _ _ hg with q | q
    · exact h.2.2.1 g q
    · rw [q]; assumption
  · omega
  · omega
  · grind []
  · omega
  · grind [tagMatches, findGranule, noDupGranules, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, findGranule_pk]
  · grind [tagMatches, findGranule, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, findGranule_pk]
  · omega
  · omega
  · grind [tagMatches, findGranule, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, findGranule_pk]
  · omega
  · grind [tagMatches, findGranule, noDupGranules, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, findGranule_pk]
  · grind [tagMatches, findGranule, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, findGranule_pk]
  · omega
  · omega
  · grind [tagMatches, findGranule, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, findGranule_pk]
  · omega
  · grind [tagMatches, findGranule, noDupGranules, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, findGranule_pk]
  · grind [tagMatches, findGranule, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, findGranule_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [tagMatches, findGranule, noDupGranules, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, findGranule_pk]
  · grind [tagMatches, findGranule, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, findGranule_pk]
  · omega
  · omega
  · omega
  · omega
  · grind [noDupGranules, noDupGranules_ap_id]
  · grind []
  · omega
  · grind []
  · grind []
theorem run_ok (ops : List MteOp) : ∀ s, V2 s → V2 (runMte s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : V2 (initMte ) := by
  first | (simp [V2, initMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]; done) | grind [V2, initMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk] | (simp [V2, initMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]; omega)
theorem reach_ok  (ops : List MteOp) : V2 (runMte (initMte ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMte (initMte ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · ((try simp only [stepMte]); (repeat' split) <;> first | omega | (simp_all; done) | grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk])
  · ((try simp only [stepMte]); (repeat' split) <;> first | omega | (simp_all; done) | grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk])
  · ((try simp only [stepMte]); (repeat' split) <;> first | omega | (simp_all; done) | grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk])
  · (simp_all [tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, initMte, stepMte, runMte, ValidMte, mteWitnessTrace, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]; done)
  · (simp_all [tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, initMte, stepMte, runMte, ValidMte, mteWitnessTrace, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]; done)
  · (simp_all [tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, initMte, stepMte, runMte, ValidMte, mteWitnessTrace, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]; done)
  · exact il _ _ _
  · rename_i h1 h2 h3; exact absurd h2 (by rw [← h3, ir _ _ h1]; simp)
  · exact ir _ _ (by assumption)
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · grind [V2, stepMte, tagExcluded, irgScan, irgTag, tagMatches, findGranule, setGranule, noDupGranules, ValidMte, findGranule_mem, findGranule_none, findGranule_isNone, findGranule_gs, findGranule_gn, noDupGranules_ap_id, noDupGranules_setGranule_id, findGranule_pk]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
