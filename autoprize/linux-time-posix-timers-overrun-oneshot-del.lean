/-
  AutoPrize (autoprize.org), problem linux-time-posix-timers-overrun-oneshot-del
  Accepted 2026-12-31, proof id 60087, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getTimer_mem (k : Nat) (l : List PosixTimer) (e : PosixTimer) (h : getTimer k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
theorem getTimer_none (k : Nat) (l : List PosixTimer) (h : getTimer k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
theorem getTimer_isNone (k : Nat) (l : List PosixTimer) (h : (getTimer k l).isSome = false) : getTimer k l = none := by
  induction l <;> first | grind [getTimer, Option.isSome] | grind (splits := 20) [getTimer, Option.isSome, Option.isSome]
theorem mapTimer_mem (k : Nat) (fn : PosixTimer → PosixTimer) (l : List PosixTimer) (x : PosixTimer) (h : x ∈ mapTimer k fn l) : x ∈ l ∨ ∃ e, getTimer k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getTimer, mapTimer] | grind (splits := 20) [getTimer, mapTimer, Option.isSome]
theorem mapTimer_same (k : Nat) (fn : PosixTimer → PosixTimer) (l : List PosixTimer) (hf : ∀ e, (fn e).id = e.id) : getTimer k (mapTimer k fn l) = (getTimer k l).map fn := by
  induction l <;> first | grind [getTimer, mapTimer] | grind (splits := 20) [getTimer, mapTimer, Option.isSome]
theorem mapTimer_other (k j : Nat) (fn : PosixTimer → PosixTimer) (l : List PosixTimer) (hf : ∀ e, (fn e).id = e.id) (h : j ≠ k) : getTimer j (mapTimer k fn l) = getTimer j l := by
  induction l <;> first | grind [getTimer, mapTimer] | grind (splits := 20) [getTimer, mapTimer, Option.isSome]
theorem mapTimer_length (k : Nat) (fn : PosixTimer → PosixTimer) (l : List PosixTimer) : (mapTimer k fn l).length = l.length := by
  induction l <;> first | grind [mapTimer] | grind (splits := 20) [mapTimer, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getTimer_gs (id : Nat) (l : List PosixTimer) (x : PosixTimer) (h : getTimer id l = some x) : x ∈ l ∧ (x.id == id) := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
theorem getTimer_gn (id : Nat) (l : List PosixTimer) (h : getTimer id l = none) : ∀ x ∈ l, ¬(x.id == id) := by
  induction l <;> first | grind [getTimer] | grind (splits := 20) [getTimer, Option.isSome]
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
theorem NoDupNat_id_ap_id (a : PosixTimer) (l : List PosixTimer) (h : NoDupNat (l.map (·.id))) (h2 : ∀ x ∈ l, x.id ≠ a.id) : NoDupNat ((l ++ [a]).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapTimer_id_s_hh (id : Nat) (f : PosixTimer → PosixTimer) (l : List PosixTimer) (hf_f : ∀ x, (f x).id = x.id) : ((mapTimer id f l).map (·.id)).Sublist (l.map (·.id)) := by
  induction l with
  | nil => simp [mapTimer]
  | cons a0 t ih =>
    simp only [mapTimer, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_id_mapTimer_id (id : Nat) (f : PosixTimer → PosixTimer) (l : List PosixTimer) (hf_f : ∀ x, (f x).id = x.id) (h : NoDupNat (l.map (·.id))) : NoDupNat ((mapTimer id f l).map (·.id)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapTimer_id_s_hh id f l hf_f)
theorem mi (k : Nat) (f : PosixTimer → PosixTimer) (hf : ∀ x, (f x).id = x.id) (l : List PosixTimer) : (mapTimer k f l).map (·.id) = l.map (·.id) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapTimer]; split <;> simp_all
--nohint mi
theorem nu (k : Nat) (f : PosixTimer → PosixTimer) (l : List PosixTimer) (hf : ∀ x, (f x).id = x.id) (h : NoDupNat (l.map (·.id))) : NoDupNat ((mapTimer k f l).map (·.id)) := by
  rw [mi k f hf]; exact h
theorem foz (j k : Nat) (f : PosixTimer → PosixTimer) (hf : ∀ x, (f x).id = x.id) (l : List PosixTimer) (h : j ≠ k) : getTimer j (mapTimer k f l) = getTimer j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [mapTimer]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.id == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [getTimer, hf, if_neg z]
                   · simp only [getTimer, ih]
theorem fqz (k : Nat) (f : PosixTimer → PosixTimer) (hf : ∀ x, (f x).id = x.id) (l : List PosixTimer) (e : PosixTimer) (h : getTimer k l = some e) : getTimer k (mapTimer k f l) = some (f e) := by
  induction l with
  | nil => simp [getTimer] at h
  | cons a t ih => simp only [getTimer] at h; simp only [mapTimer]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [getTimer, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [getTimer, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem pf1 (s : PtState) (k : Nat) (t : PosixTimer) (h : getTimer k s.timers = some t) (h1 : t.lifecycle = .armed) (h2 : t.expiresNs ≤ s.nowNs) (h3 : 0 < t.intervalNs) : ∃ t', getTimer k (stepPt s (.fireTimer k)).timers = some t' ∧ t'.lifecycle = .armed ∧ s.nowNs < t'.expiresNs ∧ t'.overrun ≤ delayTimerMax ∧ t'.signalPending = true ∧ t'.fireCount = t.fireCount + 1 := by
  simp only [stepPt, h]; rw [if_neg (by simp [h1]; omega), if_neg (by simp; omega)]
  refine ⟨_, fqz k _ (by intro _; rfl) _ _ h, h1, ?_, Nat.min_le_right _ _, rfl, rfl⟩
  have a := Nat.div_add_mod (s.nowNs - t.expiresNs) t.intervalNs; have b := Nat.mod_lt (s.nowNs - t.expiresNs) h3
  show s.nowNs < t.expiresNs + ((s.nowNs - t.expiresNs) / t.intervalNs + 1) * t.intervalNs
  rw [Nat.succ_mul, Nat.mul_comm]; omega
theorem pf2 (s : PtState) (k : Nat) (t : PosixTimer) (h : getTimer k s.timers = some t) (h1 : t.lifecycle = .armed) (h2 : t.expiresNs ≤ s.nowNs) (h3 : t.intervalNs = 0) : ∃ t', getTimer k (stepPt s (.fireTimer k)).timers = some t' ∧ t'.lifecycle = .disarmed ∧ t'.expiresNs = 0 ∧ t'.signalPending = true ∧ t'.fireCount = t.fireCount + 1 := by
  simp only [stepPt, h]; rw [if_neg (by simp [h1]; omega), if_pos (by simp [h3])]
  exact ⟨_, fqz k _ (by intro _; rfl) _ _ h, rfl, rfl, rfl, rfl⟩
theorem fzz (s : PtState) (o : PtOp) (k : Nat) (v : PosixTimer) (hp : v.lifecycle = .deleted) (h : getTimer k s.timers = some v) : getTimer k (stepPt s o).timers = some v := by
  have ap : ∀ (a : PosixTimer) (l : List PosixTimer), getTimer k l = some v → getTimer k (l ++ [a]) = some v := by
    intro a l h; induction l with
    | nil => simp [getTimer] at h
    | cons b t ih => simp only [List.cons_append, getTimer] at h ⊢; split at h
                     · rename_i c; rw [if_pos c]; exact h
                     · rename_i c; rw [if_neg c]; exact ih h
  cases o <;> simp only [stepPt] <;> (repeat' split) <;> first | exact h | exact ap _ _ h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done)
theorem fzr (k : Nat) (v : PosixTimer) (hp : v.lifecycle = .deleted) (ops : List PtOp) : ∀ s, getTimer k s.timers = some v → getTimer k (runPt s ops).timers = some v := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (fzz s o k v hp h)
--nohint pf1
--nohint pf2
--nohint fzz
--nohint fzr

theorem step_ok (s : PtState) (op : PtOp) (h : ValidPt s) : ValidPt (stepPt s op) := by
  simp only [ValidPt] at h
  cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidPt]); (repeat' apply And.intro) <;> first | omega | grind [ValidPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu] | grind (splits := 20) [ValidPt, Option.isSome, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu, cases TimerLifecycle] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu, cases TimerLifecycle]) | ((skip) <;> grind [ValidPt, Option.isSome, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu, cases TimerLifecycle]) | (simp_all [Option.isSome]; grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]) | grind (splits := 25) (ematch := 10) [ValidPt, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu, cases TimerLifecycle]))
theorem run_ok (ops : List PtOp) : ∀ s, ValidPt s → ValidPt (runPt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidPt (initPt ) := by
  first | (simp [ValidPt, initPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]; done) | grind [ValidPt, initPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu] | (simp [ValidPt, initPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]; omega)
theorem reach_ok  (ops : List PtOp) : ValidPt (runPt (initPt ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runPt (initPt ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPt, initPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]; done) | grind [ValidPt, initPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu] | (simp [ValidPt, initPt, delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]; omega))
  · rename_i s k t h h1 h2 h3 h4 s'
    exact pf1 s k t h1 h2 h3 h4
  · rename_i s k t h h1 h2 h3 h4 s'
    exact pf2 s k t h1 h2 h3 h4
  · rename_i s k t ops h h1 h2
    exact fzr k t h2 ops s h1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | rfl | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | rfl | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | rfl | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepPt]) <;> (repeat' split) <;> first | rfl | grind [delayTimerMax, NoDupNat, getTimer, mapTimer, satAddOverrun, getTimer_mem, getTimer_none, getTimer_isNone, mapTimer_mem, mapTimer_same, mapTimer_other, mapTimer_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getTimer_gs, getTimer_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_id_ap_id, NoDupNat_id_mapTimer_id, nu]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
