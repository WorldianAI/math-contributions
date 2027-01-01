/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-irqchip-gsi-route-fsm
  Accepted 2026-12-31, proof id 59776, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findRoute_mem (k : Nat) (l : List IrqRouteEntry) (e : IrqRouteEntry) (h : findRoute k l = some e) : e ∈ l ∧ e.gsi = k := by
  induction l <;> first | grind [findRoute] | grind (splits := 20) [findRoute, Option.isSome]
theorem findRoute_none (k : Nat) (l : List IrqRouteEntry) (h : findRoute k l = none) : ∀ e ∈ l, e.gsi ≠ k := by
  induction l <;> first | grind [findRoute] | grind (splits := 20) [findRoute, Option.isSome]
theorem findRoute_isNone (k : Nat) (l : List IrqRouteEntry) (h : (findRoute k l).isSome = false) : findRoute k l = none := by
  induction l <;> first | grind [findRoute, Option.isSome] | grind (splits := 20) [findRoute, Option.isSome, Option.isSome]
theorem removeGsi_mem (k : Nat) (l : List IrqRouteEntry) (x : IrqRouteEntry) (h : x ∈ removeGsi k l) : x ∈ l := by
  induction l <;> first | grind [removeGsi] | grind (splits := 20) [removeGsi, Option.isSome]
theorem updateGsi_len_le (g : Nat) (k : IrqRouteKind) (l : List IrqRouteEntry) : (updateGsi g k l).length ≤ l.length := by
  induction l <;> first | grind [updateGsi] | grind (splits := 20) [updateGsi, Option.isSome]
theorem updateGsi_len_eq (g : Nat) (k : IrqRouteKind) (l : List IrqRouteEntry) : (updateGsi g k l).length = l.length := by
  induction l <;> first | grind [updateGsi] | grind (splits := 20) [updateGsi, Option.isSome]
theorem AllGsisInRange_cat (k : Nat) (l m : List IrqRouteEntry) : AllGsisInRange k (l ++ m) ↔ AllGsisInRange k l ∧ AllGsisInRange k m := by
  induction l <;> first | grind [AllGsisInRange] | grind (splits := 20) [AllGsisInRange, Option.isSome]
theorem AllGsisInRange_removeGsi_p (k : Nat) (q : Nat) (l : List IrqRouteEntry) (h : AllGsisInRange k l) : AllGsisInRange k (removeGsi q l) := by
  induction l <;> first | grind [AllGsisInRange, removeGsi] | grind (splits := 20) [AllGsisInRange, removeGsi, Option.isSome]
theorem AllGsisInRange_mono (k j : Nat) (l : List IrqRouteEntry) (h : AllGsisInRange k l) (hj : k ≤ j) : AllGsisInRange j l := by
  induction l <;> first | grind [AllGsisInRange] | grind (splits := 20) [AllGsisInRange, Option.isSome]
theorem AllGsisInRange_lt_gsi (k : Nat) (l : List IrqRouteEntry) (e : IrqRouteEntry) (h : AllGsisInRange k l) (hm : e ∈ l) : e.gsi < k := by
  induction l <;> first | grind [AllGsisInRange] | grind (splits := 20) [AllGsisInRange, Option.isSome]
theorem findRoute_gs (g : Nat) (l : List IrqRouteEntry) (x : IrqRouteEntry) (h : findRoute g l = some x) : x ∈ l ∧ (x.gsi == g) := by
  induction l <;> first | grind [findRoute] | grind (splits := 20) [findRoute, Option.isSome]
theorem findRoute_gn (g : Nat) (l : List IrqRouteEntry) (h : findRoute g l = none) : ∀ x ∈ l, ¬(x.gsi == g) := by
  induction l <;> first | grind [findRoute] | grind (splits := 20) [findRoute, Option.isSome]
theorem removeGsi_gm (g : Nat) (l : List IrqRouteEntry) (x : IrqRouteEntry) (h : x ∈ removeGsi g l) : x ∈ l := by
  induction l <;> first | grind [removeGsi] | grind (splits := 20) [removeGsi, Option.isSome]
theorem removeGsi_gi (g : Nat) (l : List IrqRouteEntry) (x : IrqRouteEntry) : x ∈ removeGsi g l ↔ x ∈ l ∧ ¬(x.gsi == g) := by
  induction l <;> first | grind [removeGsi] | grind (splits := 20) [removeGsi, Option.isSome]
theorem AllGsisInRange_gp (mg : Nat) (l : List IrqRouteEntry) : AllGsisInRange mg l ↔ ∀ x ∈ l, (x.gsi < mg) := by
  induction l <;> first | grind [AllGsisInRange] | grind (splits := 20) [AllGsisInRange, Option.isSome]
theorem UniqueGsis_n_hh (l : List IrqRouteEntry) : (UniqueGsis l) ↔ (l.map (·.gsi)).Nodup := by
  induction l with
  | nil => simp [UniqueGsis]
  | cons a0 t ih => simp only [UniqueGsis, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem UniqueGsis_ap_id (a : IrqRouteEntry) (l : List IrqRouteEntry) (h : UniqueGsis l) (h2 : ∀ x ∈ l, x.gsi ≠ a.gsi) : UniqueGsis (l ++ [a]) := by
  rw [UniqueGsis_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeGsi_gsi_s_hh (g : Nat) (l : List IrqRouteEntry) : ((removeGsi g l).map (·.gsi)).Sublist (l.map (·.gsi)) := by
  induction l with
  | nil => simp [removeGsi]
  | cons a0 t ih =>
    simp only [removeGsi, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueGsis_removeGsi_id (g : Nat) (l : List IrqRouteEntry) (h : UniqueGsis l) : UniqueGsis (removeGsi g l) := by
  rw [UniqueGsis_n_hh] at h ⊢; exact h.sublist (removeGsi_gsi_s_hh g l)
theorem updateGsi_gsi_s_hh (g : Nat) (k : IrqRouteKind) (l : List IrqRouteEntry) : ((updateGsi g k l).map (·.gsi)).Sublist (l.map (·.gsi)) := by
  induction l with
  | nil => simp [updateGsi]
  | cons a0 t ih =>
    simp only [updateGsi, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem UniqueGsis_updateGsi_id (g : Nat) (k : IrqRouteKind) (l : List IrqRouteEntry) (h : UniqueGsis l) : UniqueGsis (updateGsi g k l) := by
  rw [UniqueGsis_n_hh] at h ⊢; exact h.sublist (updateGsi_gsi_s_hh g k l)
--w114
theorem um (g : Nat) (k : IrqRouteKind) (l : List IrqRouteEntry) : ∀ x ∈ updateGsi g k l, ∃ y ∈ l, x.gsi = y.gsi := by
  induction l with
  | nil => simp [updateGsi]
  | cons a t ih => intro x hx; simp only [updateGsi] at hx; split at hx <;> rcases List.mem_cons.1 hx with q | q
                   · exact ⟨a, by simp, by rw [q]⟩
                   · exact ⟨x, by simp [q], rfl⟩
                   · exact ⟨a, by simp, by rw [q]⟩
                   · obtain ⟨y, h1, h2⟩ := ih x q; exact ⟨y, by simp [h1], h2⟩
theorem ur (m g : Nat) (k : IrqRouteKind) (l : List IrqRouteEntry) (h : AllGsisInRange m l) : AllGsisInRange m (updateGsi g k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [updateGsi]; split
                   · exact ⟨h.1, h.2⟩
                   · exact ⟨h.1, ih h.2⟩
theorem uu (g : Nat) (k : IrqRouteKind) (l : List IrqRouteEntry) (h : UniqueGsis l) : UniqueGsis (updateGsi g k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [updateGsi]; split
                   · exact ⟨h.1, h.2⟩
                   · refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2⟩ := um _ _ _ x hx; rw [h2]; exact h.1 y h1
theorem hg (g : Nat) (l : List IrqRouteEntry) : hasGsi g l = true ↔ ∃ x ∈ l, x.gsi = g := by
  induction l with
  | nil => simp [hasGsi, findRoute]
  | cons a t ih => unfold hasGsi at *; simp only [findRoute]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem re (g : Nat) (l : List IrqRouteEntry) (h : ¬ hasGsi g l = true) : removeGsi g l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [hg] at h; simp only [removeGsi]; rw [if_neg (by simp; exact fun e => h ⟨a, by simp, e⟩), ih (by rw [hg]; exact fun ⟨x, p, q⟩ => h ⟨x, by simp [p], q⟩)]
theorem rl (g : Nat) (l : List IrqRouteEntry) (hu : UniqueGsis l) (h : hasGsi g l = true) : l.length = (removeGsi g l).length + 1 := by
  induction l with
  | nil => simp [hasGsi, findRoute] at h
  | cons a t ih => simp only [removeGsi]; split
                   · rename_i c; simp at c; rw [re]; · rfl
                     rw [hg]; rintro ⟨x, p, q⟩; exact hu.1 x p (c.trans q.symm)
                   · rename_i c; rw [hg] at h; obtain ⟨x, p, q⟩ := h; simp at c
                     have := ih hu.2 ((hg _ _).2 ⟨x, (List.mem_cons.1 p).resolve_left (fun e => c (e ▸ q)), q⟩)
                     simp only [List.length_cons]; omega
theorem rm (g : Nat) (l : List IrqRouteEntry) : ∀ x ∈ removeGsi g l, x ∈ l ∧ x.gsi ≠ g := by
  induction l with
  | nil => simp [removeGsi]
  | cons a t ih => intro x hx; simp only [removeGsi] at hx; split at hx <;> grind
theorem rq (g : Nat) (l : List IrqRouteEntry) (h : UniqueGsis l) : UniqueGsis (removeGsi g l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeGsi]; split
                   · exact ih h.2
                   · exact ⟨fun x hx => h.1 x (rm _ _ x hx).1, ih h.2⟩
theorem rg (m g : Nat) (l : List IrqRouteEntry) (h : AllGsisInRange m l) : AllGsisInRange m (removeGsi g l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeGsi]; split
                   · exact ih h.2
                   · exact ⟨h.1, ih h.2⟩
theorem ai (b : Nat) (l : List IrqRouteEntry) : AllGsisInRange b l ↔ ∀ x ∈ l, x.gsi < b := by
  induction l with
  | nil => simp [AllGsisInRange]
  | cons c t ih => simp only [AllGsisInRange, ih, List.forall_mem_cons]
theorem pg (n : Nat) : ∀ l, UniqueGsis l → AllGsisInRange n l → l.length ≤ n := by
  induction n with
  | zero => intro l _ h; cases l with
    | nil => exact Nat.le_refl _
    | cons c t => exact absurd h.1 (Nat.not_lt_zero _)
  | succ n ih => intro l h h1; rw [ai] at h1; by_cases c : hasGsi n l = true
                 · have := ih _ (rq n l h) ((ai _ _).2 fun x hx => by have q := rm _ _ x hx; have := h1 x q.1; omega)
                   have := rl n l h c; omega
                 · have := ih l h ((ai _ _).2 fun x hx => by
                     have q := h1 x hx; have : x.gsi ≠ n := fun e => c ((hg _ _).2 ⟨x, hx, e⟩)
                     omega)
                   omega
theorem pa (s : IrqChipState) (g : Nat) (h : ValidIrqChip s) (h1 : g < s.maxGsi) (h2 : hasGsi g s.routes = false) : s.routes.length + 1 ≤ s.maxGsi := by
  have := pg s.maxGsi ({ gsi := g, kind := .irqchip 0 0 } :: s.routes) ⟨fun x hx e => absurd ((hg _ _).2 ⟨x, hx, e.symm⟩) (by simp [h2]), h.2.2.2.1⟩ ⟨h1, h.2.2.1⟩
  exact this
theorem pa2 (s : IrqChipState) (g : Nat) (k : IrqRouteKind) (h : ValidIrqChip s) (c : (decide (g < s.maxGsi) && !hasGsi g s.routes) = true) : ({ gsi := g, kind := k } :: s.routes).length ≤ s.maxGsi := by
  simp at c; exact pa s g h c.1 c.2
--nohint pa2
--stepalt exact pa2 s _ _ hv0 (by assumption)
--nohint um
--nohint re
--nohint pg
--nohint ai
--nohint pa

theorem step_ok (s : IrqChipState) (op : IrqChipOp) (h : ValidIrqChip s) : ValidIrqChip (stepIrqChip s op) := by
  have hv0 := h
  simp only [ValidIrqChip] at h
  cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidIrqChip]); (repeat' apply And.intro) <;> first | omega | (exact pa2 s _ _ hv0 (by assumption)) | grind [ValidIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg] | grind (splits := 20) [ValidIrqChip, Option.isSome, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg, cases IrqRouteKind] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg, cases IrqRouteKind]) | ((skip) <;> grind [ValidIrqChip, Option.isSome, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg, cases IrqRouteKind]) | (simp_all [Option.isSome]; grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]) | grind (splits := 25) (ematch := 10) [ValidIrqChip, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg, cases IrqRouteKind]))
theorem run_ok (ops : List IrqChipOp) : ∀ s, ValidIrqChip s → ValidIrqChip (runIrqChip s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (mg : Nat) : ValidIrqChip (initIrqChip mg) := by
  first | (simp [ValidIrqChip, initIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done) | grind [ValidIrqChip, initIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg] | (simp [ValidIrqChip, initIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; omega)
theorem reach_ok (mg : Nat) (ops : List IrqChipOp) : ValidIrqChip (runIrqChip (initIrqChip mg) ops) := run_ok ops _ (init_ok mg)
grind_pattern reach_ok => runIrqChip (initIrqChip mg) ops

theorem pdummy : True := trivial

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidIrqChip, initIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done) | grind [ValidIrqChip, initIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg] | (simp [ValidIrqChip, initIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | rfl | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | rfl | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | rfl | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | rfl | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | rfl | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | rfl | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepIrqChip]) <;> (repeat' split) <;> first | rfl | grind [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]))
  · grind [ValidIrqChip, stepIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]
  · grind [ValidIrqChip, stepIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]
  · grind [ValidIrqChip, stepIrqChip, findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]
  · (simp_all [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, initIrqChip, stepIrqChip, runIrqChip, ValidIrqChip, irqChipWitnessTrace, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done)
  · (simp_all [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, initIrqChip, stepIrqChip, runIrqChip, ValidIrqChip, irqChipWitnessTrace, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done)
  · (simp_all [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, initIrqChip, stepIrqChip, runIrqChip, ValidIrqChip, irqChipWitnessTrace, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done)
  · (simp_all [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, initIrqChip, stepIrqChip, runIrqChip, ValidIrqChip, irqChipWitnessTrace, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done)
  · (simp_all [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, initIrqChip, stepIrqChip, runIrqChip, ValidIrqChip, irqChipWitnessTrace, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done)
  · (simp_all [findRoute, hasGsi, removeGsi, updateGsi, AllGsisInRange, UniqueGsis, initIrqChip, stepIrqChip, runIrqChip, ValidIrqChip, irqChipWitnessTrace, findRoute_mem, findRoute_none, findRoute_isNone, removeGsi_mem, updateGsi_len_le, updateGsi_len_eq, AllGsisInRange_cat, AllGsisInRange_removeGsi_p, AllGsisInRange_mono, AllGsisInRange_lt_gsi, findRoute_gs, findRoute_gn, removeGsi_gm, removeGsi_gi, AllGsisInRange_gp, UniqueGsis_ap_id, UniqueGsis_removeGsi_id, UniqueGsis_updateGsi_id, ur, uu, hg, rl, rm, rq, rg]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
