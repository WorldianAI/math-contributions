/-
  AutoPrize (autoprize.org), problem linux-time-tick-nohz-catchup-expiry-broadcast
  Accepted 2026-12-31, proof id 60836, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTimer_mem (k : Nat) (l : List TimerEntry) (e : TimerEntry) (h : getTimer k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
theorem getTimer_none (k : Nat) (l : List TimerEntry) (h : getTimer k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
theorem getTimer_isNone (k : Nat) (l : List TimerEntry) (h : (getTimer k l).isSome = false) : getTimer k l = none := by
  induction l <;> first | grind [getTimer, Option.isSome] | grind (splits := 20) [getTimer, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getTimer_gs (tid : Nat) (l : List TimerEntry) (x : TimerEntry) (h : getTimer tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
theorem getTimer_gn (tid : Nat) (l : List TimerEntry) (h : getTimer tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countExpired_app_add (now : Nat) (l m : List TimerEntry) : countExpired now (l ++ m) = countExpired now l + countExpired now m := by
  induction l <;> first | grind [countExpired] | grind (splits := 20) [countExpired, Option.isSome]
theorem countExpired_getTimer_ge (now : Nat) (k : Nat) (l : List TimerEntry) (e : TimerEntry) (h : getTimer k l = some e) : ((if e.expires ≤ now then 1 else 0)) ≤ countExpired now l := by
  induction l <;> first | grind [getTimer, countExpired] | grind (splits := 20) [getTimer, countExpired, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : TimerEntry) (l : List TimerEntry) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem countExpired_getTimer_fle (now : Nat) (k0 : Nat) (l0 : List TimerEntry) (e0 : TimerEntry) (h : getTimer k0 l0 = some e0) : (if e0.expires ≤ now then 1 else 0) ≤ countExpired now l0 := by
  induction l0 with
  | nil => simp [getTimer] at h
  | cons a0 t0 ih =>
    simp only [getTimer] at h; split at h
    · cases h; simp only [countExpired]; omega
    · have := ih h; simp only [countExpired]; omega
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
theorem NoDupNat_TimerEntry_tid_uq_hh (l : List TimerEntry) (hn : NoDupNat (l.map (·.tid))) (x y : TimerEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.tid = y.tid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_TimerEntry_tid_ax_hh (l : List TimerEntry) (a : TimerEntry) (hn : NoDupNat (l.map (·.tid))) (h : ∀ y ∈ l, y.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getTimer_pk_hh (tid0 : Nat) (l : List TimerEntry) (e : TimerEntry) (h : getTimer tid0 l = some e) : e ∈ l ∧ (e.tid == tid0) := by
  induction l generalizing e with
  | nil => simp [getTimer] at h
  | cons a0 t ih => first | grind [getTimer] | (simp only [getTimer] at h; (repeat' split at h) <;> grind)
grind_pattern getTimer_pk_hh => getTimer tid0 l, some e
theorem getTimer_pk (tid0 : Nat) (l : List TimerEntry) (e : TimerEntry) (h : getTimer tid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getTimer] at h
  | cons a0 t ih => first | grind [getTimer] | (simp only [getTimer] at h; (repeat' split at h) <;> grind)
theorem countExpired_ml_hh (now0 : Nat) (l : List TimerEntry) (e : TimerEntry) (h : e ∈ l) : countExpired now0 [e] ≤ countExpired now0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countExpired]; omega
                    · have := ih g; simp only [countExpired] at *; omega
grind_pattern countExpired_ml_hh => countExpired now0 l, e ∈ l
--auto
theorem gt (i : Nat) (l : List TimerEntry) (h : getTimer i l = none) : i ∉ l.map (·.tid) := by
  induction l with
  | nil => simp
  | cons a r ih => simp only [getTimer] at h; split at h
                   · cases h
                   · rename_i z; simp only [beq_iff_eq] at z; simp only [List.map_cons, List.mem_cons, not_or]
                     exact ⟨fun e => z e.symm, ih h⟩
theorem na (l : List Nat) (x : Nat) (h : NoDupNat l) (n : x ∉ l) : NoDupNat (l ++ [x]) := by
  induction l with
  | nil => exact ⟨by simp, trivial⟩
  | cons a r ih => refine ⟨fun m => ?_, ih h.2 (fun m => n (List.mem_cons_of_mem _ m))⟩
                   rcases List.mem_append.1 m with m | m
                   · exact h.1 m
                   · exact n (by rw [← List.mem_singleton.1 m]; simp)
theorem nf (p : TimerEntry → Bool) (l : List TimerEntry) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((l.filter p).map (·.tid)) := by
  induction l with
  | nil => trivial
  | cons a r ih => rw [List.filter_cons]; split
                   · refine ⟨fun m => h.1 ?_, ih h.2⟩
                     obtain ⟨y, k, e⟩ := List.mem_map.1 m; exact List.mem_map.2 ⟨y, (List.mem_filter.1 k).1, e⟩
                   · exact ih h.2
theorem ee (l : List TimerEntry) : (earliestExpiry l = none → l = []) ∧ ∀ e, earliestExpiry l = some e → (∀ t ∈ l, e ≤ t.expires) ∧ ∃ t ∈ l, t.expires = e := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun e h => (by cases h)⟩
  | cons a r ih =>
    simp only [earliestExpiry]; split
    · rename_i z; have k := ih.1 z; subst k; refine ⟨fun h => (by cases h), fun e h => ?_⟩; cases h
      exact ⟨fun t m => (by rw [List.mem_singleton.1 m]; exact Nat.le_refl _), a, by simp, rfl⟩
    · rename_i c z; obtain ⟨i1, y, i2, i3⟩ := ih.2 c z; refine ⟨fun h => (by cases h), fun e h => ?_⟩; cases h
      refine ⟨fun t m => ?_, ?_⟩
      · rcases List.mem_cons.1 m with m | m
        · rw [m]; exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (i1 t m)
      · by_cases k : a.expires ≤ c
        · exact ⟨a, by simp, by omega⟩
        · exact ⟨y, List.mem_cons_of_mem _ i2, by omega⟩
theorem np (n p : Nat) (l : List TimerEntry) (h : ∀ t ∈ l, n ≤ t.expires) : n ≤ nextPeriodicTick n p l ∧ nextPeriodicTick n p l ≤ n + p ∧ ∀ t ∈ l, nextPeriodicTick n p l ≤ t.expires := by
  simp only [nextPeriodicTick]; split
  · rename_i e z; obtain ⟨a1, y, a2, a3⟩ := (ee l).2 e z; have := h y a2
    exact ⟨by omega, by omega, fun t m => Nat.le_trans (Nat.min_le_right _ _) (a1 t m)⟩
  · rename_i z; have k := (ee l).1 z; subst k; exact ⟨by omega, Nat.le_refl _, fun t m => (by cases m)⟩
theorem jj (j p n l : Nat) (h : l = j * p) (k : l ≤ n) : l + (n - l) / p * p = (j + (n - l) / p) * p ∧ l + (n - l) / p * p ≤ n := by
  have := Nat.div_mul_le_self (n - l) p
  exact ⟨by rw [Nat.add_mul, h], by omega⟩
theorem step_ok (s : TickSchedState) (o : TickOp) (h : ValidTick s) : ValidTick (stepTick s o) := by
  have h0 := h; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  cases o with
  | armTimer i e =>
    simp only [stepTick]; split
    · exact h0
    · rename_i z; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at z
      have q : getTimer i s.timers = none := by
        cases c : getTimer i s.timers with
        | none => rfl
        | some x => exact absurd (by rw [c]; rfl) z.2
      refine ⟨h1, h2, h3, by simp only []; omega, ?_, fun t m => ?_, fun a => ?_, h8, h9⟩
      · simp only [List.map_append]; exact na _ _ h5 (gt _ _ q)
      · rcases List.mem_append.1 m with m | m
        · exact Nat.le_trans (Nat.min_le_left _ _) (h6 t m)
        · rw [List.mem_singleton.1 m]; exact Nat.min_le_right _ _
      · exact Nat.le_trans (Nat.min_le_left _ _) (h7 a)
  | enterIdleStop m =>
    simp only [stepTick]; split
    · exact h0
    · refine ⟨h1, h2, h3, ?_, h5, fun t k => ?_, fun a => (by cases a), fun _ => rfl, fun a => ⟨rfl, rfl, (h9 a).2.2⟩⟩
      · simp only []; split
        · rename_i e z; obtain ⟨a1, y, a2, a3⟩ := (ee _).2 e z; have := h6 y a2; omega
        · exact Nat.le_add_right _ _
      · simp only []; split
        · rename_i e z; exact ((ee _).2 e z).1 t k
        · rename_i z; rw [(ee _).1 z] at k; cases k
  | enterDeepCstate =>
    simp only [stepTick]; split
    · exact h0
    · rename_i z; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun _ => (by simp at z; exact ⟨z.1.1, z.1.2, rfl⟩)⟩
  | advanceClock d =>
    simp only [stepTick]; split
    · exact h0
    · exact ⟨h1, h2, Nat.le_trans h3 (Nat.le_add_right _ _), by simp only []; omega, h5, h6, fun a => (by have := h7 a; simp only []; omega), h8, h9⟩
  | fireInterruptAndRestart =>
    simp only [stepTick]; split
    · exact h0
    · have j := jj _ _ _ _ h2 h3
      have q := np s.now s.tickPeriod (s.timers.filter (fun t => s.now < t.expires)) (fun t m => Nat.le_trans h4 (h6 t (List.mem_filter.1 m).1))
      exact ⟨h1, j.1, j.2, q.1, nf _ _ h5, q.2.2, fun _ => q.2.1, fun a => (by cases a), fun a => (by cases a)⟩
  | wakeEarlyRestart =>
    simp only [stepTick]; split
    · exact h0
    · have j := jj _ _ _ _ h2 h3
      have q := np s.now s.tickPeriod s.timers (fun t m => Nat.le_trans h4 (h6 t m))
      exact ⟨h1, j.1, j.2, q.1, h5, q.2.2, fun _ => q.2.1, fun a => (by cases a), fun a => (by cases a)⟩
theorem ini (p : Nat) (h : 0 < p) : ValidTick (initTick p) := by simp [ValidTick, initTick, NoDupNat, h]
theorem dj (s : TickSchedState) (h : ValidTick s) : (stepTick (stepTick s (.advanceClock (s.nextTick - s.now))) .fireInterruptAndRestart).jiffies = s.nextTick / s.tickPeriod := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  have e : s.now + (s.nextTick - s.now) = s.nextTick := by omega
  have a : stepTick s (.advanceClock (s.nextTick - s.now)) = { s with now := s.nextTick } := by
    simp only [stepTick, e]; rw [if_neg (Nat.lt_irrefl _)]
  rw [a]; simp only [stepTick]; rw [if_neg (by simp)]
  show s.jiffies + (s.nextTick - s.lastJiffiesTime) / s.tickPeriod = _
  have b : s.nextTick = (s.nextTick - s.lastJiffiesTime) + s.jiffies * s.tickPeriod := by omega
  conv => rhs; rw [b]
  rw [Nat.add_mul_div_right _ _ h1]; omega
--nohint gt
--nohint na
--nohint nf
--nohint ee
--nohint np
--nohint jj
--nohint ini
--nohint dj



theorem run_ok (ops : List TickOp) : ∀ s, ValidTick s → ValidTick (runTick s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTick, initTick, NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]; done) | grind [ValidTick, initTick, NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk] | (simp [ValidTick, initTick, NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]))
  · rename_i p ops h; exact (run_ok ops _ (ini p h)).2.2.2.1
  · rename_i p ops h t m; exact (run_ok ops _ (ini p h)).2.2.2.2.2.1 t m
  · rename_i p ops h e m; obtain ⟨_, y, a, b⟩ := (ee _).2 e m; rw [← b]; exact (run_ok ops _ (ini p h)).2.2.2.2.2.1 y a
  · (simp_all [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, initTick, stepTick, runTick, ValidTick, tickWitnessTrace, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]; done)
  · (simp_all [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, initTick, stepTick, runTick, ValidTick, tickWitnessTrace, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]; done)
  · (simp_all [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, initTick, stepTick, runTick, ValidTick, tickWitnessTrace, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]; done)
  · (simp_all [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, initTick, stepTick, runTick, ValidTick, tickWitnessTrace, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]; done)
  · (simp_all [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, initTick, stepTick, runTick, ValidTick, tickWitnessTrace, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]; done)
  · exact dj _ (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepTick]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getTimer, earliestExpiry, countExpired, nextPeriodicTick, getTimer_mem, getTimer_none, getTimer_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countExpired_app_add, countExpired_getTimer_ge, NoDupNat_tid_ap_id, countExpired_getTimer_fle, getTimer_pk]))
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
