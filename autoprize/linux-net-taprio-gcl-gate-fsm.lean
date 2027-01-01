/-
  AutoPrize (autoprize.org), problem linux-net-taprio-gcl-gate-fsm
  Accepted 2026-12-31, proof id 60167, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem allGatesValid_mem (l : List GateEntry) (e : GateEntry) (h : allGatesValid l) (hm : e ∈ l) : 1 ≤ e.duration ∧ 1 ≤ e.budget := by
  induction l <;> first | grind [allGatesValid] | grind (splits := 20) [allGatesValid, Option.isSome]
theorem sumTaprioBytes_append (l m : List TaprioPkt) : sumTaprioBytes (l ++ m) = sumTaprioBytes l + sumTaprioBytes m := by
  induction l <;> first | grind [sumTaprioBytes] | grind (splits := 20) [sumTaprioBytes, Option.isSome]
theorem allGatesValid_append (l m : List GateEntry) : allGatesValid (l ++ m) ↔ allGatesValid l ∧ allGatesValid m := by
  induction l <;> first | grind [allGatesValid] | grind (splits := 20) [allGatesValid, Option.isSome]
theorem allGatesValid_cat (l m : List GateEntry) : allGatesValid (l ++ m) ↔ allGatesValid l ∧ allGatesValid m := by
  induction l <;> first | grind [allGatesValid] | grind (splits := 20) [allGatesValid, Option.isSome]
theorem allPktValid_cat (k : Nat) (l m : List TaprioPkt) : allPktValid k (l ++ m) ↔ allPktValid k l ∧ allPktValid k m := by
  induction l <;> first | grind [allPktValid] | grind (splits := 20) [allPktValid, Option.isSome]
theorem allPktValid_mono (k j : Nat) (l : List TaprioPkt) (h : allPktValid k l) (hj : k ≤ j) : allPktValid j l := by
  induction l <;> first | grind [allPktValid] | grind (splits := 20) [allPktValid, Option.isSome]
theorem allPktValid_lt_tc (k : Nat) (l : List TaprioPkt) (e : TaprioPkt) (h : allPktValid k l) (hm : e ∈ l) : e.tc < k := by
  induction l <;> first | grind [allPktValid] | grind (splits := 20) [allPktValid, Option.isSome]
theorem allGatesValid_gp  (l : List GateEntry) (x : GateEntry) (h : allGatesValid l) (hm : x ∈ l) : (1 ≤ x.duration ∧ 1 ≤ x.budget) := by
  induction l <;> first | grind [allGatesValid] | grind (splits := 20) [allGatesValid, Option.isSome]
theorem allPktValid_gp (numTc : Nat) (l : List TaprioPkt) : allPktValid numTc l ↔ ∀ x ∈ l, (x.tc < numTc ∧ 1 ≤ x.bytes) := by
  induction l <;> first | grind [allPktValid] | grind (splits := 20) [allPktValid, Option.isSome]
theorem sumTaprioBytes_app_add  (l m : List TaprioPkt) : sumTaprioBytes  (l ++ m) = sumTaprioBytes  l + sumTaprioBytes  m := by
  induction l <;> first | grind [sumTaprioBytes] | grind (splits := 20) [sumTaprioBytes, Option.isSome]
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
theorem findFirstOpen_xs_hh (mask0 rem0 : Nat) (l : List TaprioPkt) (x : TaprioPkt) (r : List TaprioPkt) (h : (findFirstOpen mask0 rem0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (gateOpen mask0 x.tc && x.bytes ≤ rem0) := by
  induction l generalizing r with
  | nil => simp [findFirstOpen] at h
  | cons a0 t ih =>
    simp only [findFirstOpen] at h ⊢
    first
    | (split at h
       · rename_i c; first | (cases h; exact ⟨[], t, rfl, by simp_all, by simp_all⟩) | exact ⟨a0, [], t, rfl, by simp_all, by simp_all⟩ | (simp_all; done)
       · rename_i c
         first
         | (obtain ⟨a, b, h1, h2, h3⟩ := ih h; exact ⟨a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (obtain ⟨y, a, b, h1, h2, h3⟩ := ih h; exact ⟨y, a0 :: a, b, by rw [h1]; rfl, by simp_all, h3⟩)
         | (split at h
            · cases h
            · rename_i e; cases h; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩)
         | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨⟨u, v⟩, e, e1, e2⟩ := h; subst e1; subst e2; obtain ⟨a, b, h1, h2, h3⟩ := ih _ e; exact ⟨a0 :: a, b, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩))
    | grind
theorem findFirstOpen_xl (mask0 rem0 : Nat) (l : List TaprioPkt) (x : TaprioPkt) (r : List TaprioPkt) (h : (findFirstOpen mask0 rem0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := findFirstOpen_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem findFirstOpen_xm (mask0 rem0 : Nat) (l : List TaprioPkt) (x : TaprioPkt) (r : List TaprioPkt) (h : (findFirstOpen mask0 rem0 l) = some (x, r)) : x ∈ l ∧ (gateOpen mask0 x.tc && x.bytes ≤ rem0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := findFirstOpen_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem findFirstOpen_xu (mask0 rem0 : Nat) (l : List TaprioPkt) (x : TaprioPkt) (r : List TaprioPkt) (h : (findFirstOpen mask0 rem0 l) = some (x, r)) (y : TaprioPkt) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := findFirstOpen_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem findFirstOpen_xv (mask0 rem0 : Nat) (l : List TaprioPkt) (x : TaprioPkt) (r : List TaprioPkt) (h : (findFirstOpen mask0 rem0 l) = some (x, r)) (y : TaprioPkt) (hy : y ∈ l) (hc : ¬ (gateOpen mask0 y.tc && y.bytes ≤ rem0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := findFirstOpen_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem sumTaprioBytes_xa_hh  (l m : List TaprioPkt) : sumTaprioBytes  (l ++ m) = sumTaprioBytes  l + sumTaprioBytes  m := by
  induction l with
  | nil => simp [sumTaprioBytes]
  | cons a0 t ih => simp only [List.cons_append, sumTaprioBytes, ih]; omega
theorem sumTaprioBytes_findFirstOpen_xt_hh  (mask0 rem0 : Nat) (l : List TaprioPkt) (x : TaprioPkt) (r : List TaprioPkt) (h : (findFirstOpen mask0 rem0 l) = some (x, r)) : sumTaprioBytes  r + sumTaprioBytes  [x] = sumTaprioBytes  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := findFirstOpen_xs_hh (h := h)
  rw [h2, h1, sumTaprioBytes_xa_hh, sumTaprioBytes_xa_hh, show x :: b = [x] ++ b from rfl, sumTaprioBytes_xa_hh]; omega
grind_pattern sumTaprioBytes_findFirstOpen_xt_hh => sumTaprioBytes  r, findFirstOpen mask0 rem0 l, some (x, r)
theorem sumTaprioBytes_ml_hh  (l : List TaprioPkt) (e : TaprioPkt) (h : e ∈ l) : sumTaprioBytes  [e] ≤ sumTaprioBytes  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumTaprioBytes]; omega
                    · have := ih g; simp only [sumTaprioBytes] at *; omega
grind_pattern sumTaprioBytes_ml_hh => sumTaprioBytes  l, e ∈ l
--auto
theorem fo (m r : Nat) (l : List TaprioPkt) : ∀ p q, findFirstOpen m r l = some (p, q) → sumTaprioBytes l = p.bytes + sumTaprioBytes q := by
  induction l with
  | nil => intro p q h; simp [findFirstOpen] at h
  | cons a t ih =>
    intro p q h; simp only [findFirstOpen] at h; split at h
    · cases h; rfl
    · split at h
      · cases h
      · rename_i e; cases h; have := ih _ _ e; simp only [sumTaprioBytes]; omega
theorem gn (l : List GateEntry) : allGatesValid (l.map normGate) := by
  induction l with
  | nil => trivial
  | cons a t ih => exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, ih⟩
theorem ng (l : List GateEntry) : normGcl l ≠ [] ∧ allGatesValid (normGcl l) := by
  cases l with
  | nil => exact ⟨by simp [normGcl], Nat.le_refl _, Nat.le_refl _, trivial⟩
  | cons a t => exact ⟨by simp [normGcl], gn (a :: t)⟩
theorem fnx (m r : Nat) (l : List TaprioPkt) (h : ∀ p, p ∈ l → gateOpen m p.tc = false ∨ r < p.bytes) : findFirstOpen m r l = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [findFirstOpen]; rw [if_neg, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    intro c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; rcases h a (by simp) with g | g
    · rw [g] at c; cases c.1
    · omega
theorem fsx (m r : Nat) (l : List TaprioPkt) : ∀ p q, findFirstOpen m r l = some (p, q) → gateOpen m p.tc = true ∧ p.bytes ≤ r := by
  induction l with
  | nil => intro p q h; simp [findFirstOpen] at h
  | cons a t ih =>
    intro p q h; simp only [findFirstOpen] at h; split at h
    · rename_i c; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact c
    · split at h
      · cases h
      · rename_i e; cases h; exact ih _ _ e
theorem mnx (ops : List TaprioOp) : ∀ s : TaprioState, s.cycleCount ≤ (runTaprio s ops).cycleCount ∧ s.enqueued ≤ (runTaprio s ops).enqueued ∧ s.sent ≤ (runTaprio s ops).sent ∧ s.dropped ≤ (runTaprio s ops).dropped ∧ s.gateStalls ≤ (runTaprio s ops).gateStalls := by
  induction ops with
  | nil => intro s; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons a t ih =>
    intro s; have z : s.cycleCount ≤ (stepTaprio s a).cycleCount ∧ s.enqueued ≤ (stepTaprio s a).enqueued ∧ s.sent ≤ (stepTaprio s a).sent ∧ s.dropped ≤ (stepTaprio s a).dropped ∧ s.gateStalls ≤ (stepTaprio s a).gateStalls := by
      cases a <;> simp only [stepTaprio] <;> (repeat' split) <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
    have i := ih (stepTaprio s a); exact ⟨Nat.le_trans z.1 i.1, Nat.le_trans z.2.1 i.2.1, Nat.le_trans z.2.2.1 i.2.2.1, Nat.le_trans z.2.2.2.1 i.2.2.2.1, Nat.le_trans z.2.2.2.2 i.2.2.2.2⟩
--nohint fnx
--nohint fsx
--nohint mnx
--nohint fo
--nohint gn
--nohint ng

set_option maxHeartbeats 0 in
theorem step_ok (s : TaprioState) (op : TaprioOp) (h : ValidTaprio s) : ValidTaprio (stepTaprio s op) := by
  simp only [ValidTaprio] at h
  cases op <;> (try simp only [stepTaprio]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTaprio]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind []
  · grind [allGatesValid, allGatesValid_mem, allGatesValid_append, allGatesValid_cat, allGatesValid_gp]
  · omega
  · grind [defaultGate, curGate]
  · grind []
  · grind [allPktValid, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allPktValid_gp]
  · grind [sumTaprioBytes, sumTaprioBytes_append, sumTaprioBytes_app_add]
  · grind []
  · omega
  · omega
  · omega
  · grind [defaultGate, findFirstOpen, curGate, findFirstOpen_xl, findFirstOpen_xu]
  · grind [allGatesValid, defaultGate, findFirstOpen, curGate, allGatesValid_mem, allGatesValid_append, allGatesValid_cat, allGatesValid_gp, findFirstOpen_xl, findFirstOpen_xu]
  · omega
  · grind [defaultGate, findFirstOpen, curGate, findFirstOpen_xl, findFirstOpen_xu]
  · grind [defaultGate, findFirstOpen, curGate, findFirstOpen_xl, findFirstOpen_xu]
  · grind [allPktValid, defaultGate, findFirstOpen, curGate, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allPktValid_gp, findFirstOpen_xl, findFirstOpen_xu]
  · grind [sumTaprioBytes, defaultGate, findFirstOpen, curGate, sumTaprioBytes_append, sumTaprioBytes_app_add, findFirstOpen_xl, findFirstOpen_xu]
  · grind [defaultGate, findFirstOpen, curGate, findFirstOpen_xl, findFirstOpen_xu]
  · have q := fo _ _ _ _ _ (by assumption); have a := h.2.2.2.2.2.2.2.2.1; have b := h.2.2.2.2.2.2.2.2.2.2; omega
  · omega
  · omega
  · grind []
  · grind [allGatesValid, allGatesValid_mem, allGatesValid_append, allGatesValid_cat, allGatesValid_gp]
  · (refine Nat.mod_lt _ ?_; first | omega | grind)
  · grind [defaultGate, curGate]
  · omega
  · grind [allPktValid, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allPktValid_gp]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind [allGatesValid, allGatesValid_mem, allGatesValid_append, allGatesValid_cat, allGatesValid_gp]
  · (refine Nat.mod_lt _ ?_; first | omega | grind)
  · grind [defaultGate, curGate]
  · omega
  · grind [allPktValid, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allPktValid_gp]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind [allGatesValid, allGatesValid_mem, allGatesValid_append, allGatesValid_cat, allGatesValid_gp]
  · omega
  · grind [defaultGate, curGate]
  · grind []
  · grind [allPktValid, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allPktValid_gp]
  · grind [sumTaprioBytes, sumTaprioBytes_append, sumTaprioBytes_app_add]
  · grind []
  · omega
theorem run_ok (ops : List TaprioOp) : ∀ s, ValidTaprio s → ValidTaprio (runTaprio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i a b g ops
    exact run_ok ops _ ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, (ng g).1, (ng g).2, List.length_pos_iff.2 (ng g).1, Nat.le_refl _, Nat.zero_le _, trivial, rfl, rfl, rfl⟩
  · simp only [stepTaprio, fnx _ _ _ (by assumption)]
  · simp only [stepTaprio, fnx _ _ _ (by assumption)]
  · simp only [stepTaprio, fnx _ _ _ (by assumption)]
  · simp only [stepTaprio, fnx _ _ _ (by assumption)]
  · simp only [stepTaprio, fnx _ _ _ (by assumption)]
  · exact (fsx _ _ _ _ _ (by assumption)).1
  · exact (fsx _ _ _ _ _ (by assumption)).2
  · (simp_all [gateOpen, sumTaprioBytes, allGatesValid, allPktValid, normGate, defaultGate, normGcl, findFirstOpen, curGate, initTaprio, stepTaprio, runTaprio, ValidTaprio, taprioWitnessGcl, taprioWitnessOps, allGatesValid_mem, sumTaprioBytes_append, allGatesValid_append, allGatesValid_cat, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allGatesValid_gp, allPktValid_gp, sumTaprioBytes_app_add, findFirstOpen_xl, findFirstOpen_xm, findFirstOpen_xu, findFirstOpen_xv]; done)
  · (simp_all [gateOpen, sumTaprioBytes, allGatesValid, allPktValid, normGate, defaultGate, normGcl, findFirstOpen, curGate, initTaprio, stepTaprio, runTaprio, ValidTaprio, taprioWitnessGcl, taprioWitnessOps, allGatesValid_mem, sumTaprioBytes_append, allGatesValid_append, allGatesValid_cat, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allGatesValid_gp, allPktValid_gp, sumTaprioBytes_app_add, findFirstOpen_xl, findFirstOpen_xm, findFirstOpen_xu, findFirstOpen_xv]; done)
  · (simp_all [gateOpen, sumTaprioBytes, allGatesValid, allPktValid, normGate, defaultGate, normGcl, findFirstOpen, curGate, initTaprio, stepTaprio, runTaprio, ValidTaprio, taprioWitnessGcl, taprioWitnessOps, allGatesValid_mem, sumTaprioBytes_append, allGatesValid_append, allGatesValid_cat, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allGatesValid_gp, allPktValid_gp, sumTaprioBytes_app_add, findFirstOpen_xl, findFirstOpen_xm, findFirstOpen_xu, findFirstOpen_xv]; done)
  · (simp_all [gateOpen, sumTaprioBytes, allGatesValid, allPktValid, normGate, defaultGate, normGcl, findFirstOpen, curGate, initTaprio, stepTaprio, runTaprio, ValidTaprio, taprioWitnessGcl, taprioWitnessOps, allGatesValid_mem, sumTaprioBytes_append, allGatesValid_append, allGatesValid_cat, allPktValid_cat, allPktValid_mono, allPktValid_lt_tc, allGatesValid_gp, allPktValid_gp, sumTaprioBytes_app_add, findFirstOpen_xl, findFirstOpen_xm, findFirstOpen_xu, findFirstOpen_xv]; done)
  · rfl
  · (simp only [ValidTaprio] at *; (refine Nat.mod_lt _ ?_; first | omega | grind))
  · rfl
  · rfl
  · exact (mnx _ _).1
  · exact (mnx _ _).2.1
  · exact (mnx _ _).2.2.1
  · exact (mnx _ _).2.2.2.1
  · exact (mnx _ _).2.2.2.2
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
  · decide +kernel
  · decide +kernel
  · decide +kernel
