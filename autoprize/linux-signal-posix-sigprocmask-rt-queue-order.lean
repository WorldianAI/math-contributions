/-
  AutoPrize (autoprize.org), problem linux-signal-posix-sigprocmask-rt-queue-order
  Accepted 2026-12-31, proof id 60084, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem countRt_append (l m : List SigEntry) : countRt (l ++ m) = countRt l + countRt m := by
  induction l <;> first | grind [countRt] | grind (splits := 20) [countRt, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem countRt_app_add  (l m : List SigEntry) : countRt  (l ++ m) = countRt  l + countRt  m := by
  induction l <;> first | grind [countRt] | grind (splits := 20) [countRt, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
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
theorem NoDupNat_SigEntry_signum_uq_hh (l : List SigEntry) (hn : NoDupNat (l.map (·.signum))) (x y : SigEntry) (hx : x ∈ l) (hy : y ∈ l) (e : x.signum = y.signum) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_SigEntry_signum_ax_hh (l : List SigEntry) (a : SigEntry) (hn : NoDupNat (l.map (·.signum))) (h : ∀ y ∈ l, y.signum ≠ a.signum) : NoDupNat ((l ++ [a]).map (·.signum)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem removeFirstSig_xs_hh (sig0 : Nat) (l : List SigEntry) (x : SigEntry) (r : List SigEntry) (h : (removeFirstSig sig0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.signum == sig0) := by
  induction l generalizing r with
  | nil => simp [removeFirstSig] at h
  | cons a0 t ih =>
    simp only [removeFirstSig] at h ⊢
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
theorem removeFirstSig_xl (sig0 : Nat) (l : List SigEntry) (x : SigEntry) (r : List SigEntry) (h : (removeFirstSig sig0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstSig_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeFirstSig_xm (sig0 : Nat) (l : List SigEntry) (x : SigEntry) (r : List SigEntry) (h : (removeFirstSig sig0 l) = some (x, r)) : x ∈ l ∧ (x.signum == sig0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstSig_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeFirstSig_xu (sig0 : Nat) (l : List SigEntry) (x : SigEntry) (r : List SigEntry) (h : (removeFirstSig sig0 l) = some (x, r)) (y : SigEntry) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstSig_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem countRt_xa_hh  (l m : List SigEntry) : countRt  (l ++ m) = countRt  l + countRt  m := by
  induction l with
  | nil => simp [countRt]
  | cons a0 t ih => simp only [List.cons_append, countRt, ih]; omega
theorem countRt_removeFirstSig_xt_hh  (sig0 : Nat) (l : List SigEntry) (x : SigEntry) (r : List SigEntry) (h : (removeFirstSig sig0 l) = some (x, r)) : countRt  r + countRt  [x] = countRt  l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstSig_xs_hh (h := h)
  rw [h2, h1, countRt_xa_hh, countRt_xa_hh, show x :: b = [x] ++ b from rfl, countRt_xa_hh]; omega
grind_pattern countRt_removeFirstSig_xt_hh => countRt  r, removeFirstSig sig0 l, some (x, r)
theorem removeFirstSig_signum_xn_hh (sig0 : Nat) (l : List SigEntry) (x : SigEntry) (r : List SigEntry) (h : (removeFirstSig sig0 l) = some (x, r)) (hn : (l.map (·.signum)).Nodup) : (r.map (·.signum)).Nodup := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstSig_xs_hh (h := h)
  rw [h2]; rw [h1] at hn; exact hn.sublist ((List.Sublist.append_left (List.sublist_cons_self _ _) _).map _)
theorem NoDupNat_removeFirstSig_signum_xp (sig0 : Nat) (l : List SigEntry) (x : SigEntry) (r : List SigEntry) (h : (removeFirstSig sig0 l) = some (x, r)) (hn : NoDupNat (l.map (·.signum))) : NoDupNat (r.map (·.signum)) := by
  rw [NoDupNat_n_hh] at hn ⊢; exact removeFirstSig_signum_xn_hh (h := h) (hn := hn)
theorem countRt_ml_hh  (l : List SigEntry) (e : SigEntry) (h : e ∈ l) : countRt  [e] ≤ countRt  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countRt]; omega
                    · have := ih g; simp only [countRt] at *; omega
grind_pattern countRt_ml_hh => countRt  l, e ∈ l
theorem minUnblocked_bz_hh (blocked0 : List Nat) (l : List SigEntry) : (minUnblocked blocked0 l = none → ∀ x1 ∈ l, ¬ (isBlocked x1.signum blocked0 = false)) ∧ ∀ b1, minUnblocked blocked0 l = some b1 → (∃ x1 ∈ l, (isBlocked x1.signum blocked0 = false) ∧ b1 = x1.signum) ∧ ∀ x1 ∈ l, (isBlocked x1.signum blocked0 = false) → b1 ≤ x1.signum := by
  induction l with
  | nil => simp [minUnblocked]
  | cons a t ih => simp only [minUnblocked]; constructor <;> grind
theorem minUnblocked_be (blocked0 : List Nat) (l : List SigEntry) (b1 : Nat) (h : minUnblocked blocked0 l = some b1) : ∃ x1 ∈ l, (isBlocked x1.signum blocked0 = false) ∧ b1 = x1.signum := ((minUnblocked_bz_hh blocked0 l).2 b1 h).1
theorem minUnblocked_bl (blocked0 : List Nat) (l : List SigEntry) (b1 : Nat) (h : minUnblocked blocked0 l = some b1) (x1 : SigEntry) (h1 : x1 ∈ l) (h2 : isBlocked x1.signum blocked0 = false) : b1 ≤ x1.signum := ((minUnblocked_bz_hh blocked0 l).2 b1 h).2 x1 h1 h2
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]; try simp
theorem nr (k : Nat) (l r : List SigEntry) (e : SigEntry) (p : SigEntry → Bool) (h : removeFirstSig k l = some (e, r)) (hn : NoDupNat ((l.filter p).map (fun e => e.signum))) : NoDupNat ((r.filter p).map (fun e => e.signum)) := by
  obtain ⟨a, b, h1, h2, _⟩ := removeFirstSig_xs_hh (h := h); subst h1; subst h2; rw [nn] at *
  exact hn.sublist (((List.sublist_cons_self _ _).append_left a |>.filter p).map _)
--nohint nn
--nohint nr

set_option maxHeartbeats 0 in
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  simp only [ValidSig] at h
  cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSig]); (repeat' apply And.intro)))
  · grind []
  · grind []
  · grind []
  · (simp_all [Option.isSome] <;> grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_removeFirstSig_signum_xp])
  · grind [countRt, countRt_append, countRt_app_add]
  · grind []
  · grind [countRt, countRt_append, countRt_app_add]
  · grind [countRt, countRt_append, countRt_app_add]
  · grind [countRt, countRt_append, countRt_app_add]
  · grind [NoDupNat, countRt, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add]
  · grind [countRt, countRt_append, countRt_app_add]
  · grind [countRt, countRt_append, countRt_app_add]
  · grind [isBlocked]
  · grind [isBlocked]
  · grind [isBlocked]
  · grind [NoDupNat, isBlocked, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · omega
  · omega
  · grind [minUnblocked, removeFirstSig, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu]
  · grind [minUnblocked, removeFirstSig, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu]
  · grind [minUnblocked, removeFirstSig, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu]
  · exact nr _ _ _ _ _ (by assumption) h.2.2.2.1
  · grind [countRt, minUnblocked, removeFirstSig, countRt_append, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu]
  · grind [minUnblocked, removeFirstSig, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu]
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind [countRt, countRt_append, countRt_app_add]
  · grind []
theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidSig (initSig ) := by
  first | (simp [ValidSig, initSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]; done) | grind [ValidSig, initSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl] | (simp [ValidSig, initSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]; omega)
theorem reach_ok  (ops : List SigOp) : ValidSig (runSig (initSig ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runSig (initSig ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]; done) | grind [ValidSig, initSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl] | (simp [ValidSig, initSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]; omega))
  · grind [ValidSig, stepSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]
  · grind [ValidSig, stepSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]
  · grind [ValidSig, stepSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]
  · grind [ValidSig, stepSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]
  · grind [ValidSig, stepSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]
  · grind [ValidSig, stepSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]
  · grind [ValidSig, stepSig, NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]
  · exact minUnblocked_bl _ _ _ (by assumption) _ (by assumption) (by first | assumption | simp [*])
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, isBlocked, countRt, minUnblocked, removeFirstSig, countRt_append, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, countRt_app_add, removeFirstSig_xl, removeFirstSig_xm, removeFirstSig_xu, NoDupNat_removeFirstSig_signum_xp, minUnblocked_be, minUnblocked_bl]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
