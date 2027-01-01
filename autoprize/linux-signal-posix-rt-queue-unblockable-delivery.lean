/-
  AutoPrize (autoprize.org), problem linux-signal-posix-rt-queue-unblockable-delivery
  Accepted 2026-12-31, proof id 60252, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem NoDupNat_removeNat (k : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (removeNat k l) := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
theorem removeNat_not (k : Nat) (l : List Nat) (h : NoDupNat l) : k ∉ removeNat k l := by
  induction l <;> first | grind [removeNat, NoDupNat, removeNat_mem] | grind (splits := 20) [removeNat, NoDupNat, removeNat_mem, Option.isSome]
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
theorem removeFirstRt_xs_hh (sig0 : Nat) (l : List SigItem) (x : SigItem) (h : (removeFirstRt sig0 l).2 = some x) : ∃ a b, l = a ++ x :: b ∧ (removeFirstRt sig0 l).1 = a ++ b ∧ (x.sig == sig0) := by
  induction l with
  | nil => simp [removeFirstRt] at h
  | cons a0 t ih =>
    simp only [removeFirstRt] at h ⊢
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
theorem removeFirstRt_xl (sig0 : Nat) (l : List SigItem) (x : SigItem) (h : (removeFirstRt sig0 l).2 = some x) : (removeFirstRt sig0 l).1.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeFirstRt_xm (sig0 : Nat) (l : List SigItem) (x : SigItem) (h : (removeFirstRt sig0 l).2 = some x) : x ∈ l ∧ (x.sig == sig0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeFirstRt_xu (sig0 : Nat) (l : List SigItem) (x : SigItem) (h : (removeFirstRt sig0 l).2 = some x) (y : SigItem) (hy : y ∈ (removeFirstRt sig0 l).1) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeFirstRt_xv (sig0 : Nat) (l : List SigItem) (x : SigItem) (h : (removeFirstRt sig0 l).2 = some x) (y : SigItem) (hy : y ∈ l) (hc : ¬ (y.sig == sig0)) : y ∈ (removeFirstRt sig0 l).1 := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem minUnblockedStdAux_pk (blocked0 : List Nat)  (l : List Nat) : ∀ (best0 : Option Nat) (e : Nat) (h : minUnblockedStdAux blocked0 best0 l = some e), best0 = some e ∨ e ∈ l := by
  induction l with
  | nil => intro o e h; simp [minUnblockedStdAux] at h; simp [h]
  | cons a0 t ih => intro o e h; first | grind [minUnblockedStdAux] | (cases o <;> simp only [minUnblockedStdAux] at h <;> grind)
--auto
theorem mk (B : List Nat) (l : List Nat) : ∀ o c, minUnblockedStdAux B o l = some c → (∀ b, o = some b → B.contains b = false) → B.contains c = false ∧ (∀ b, o = some b → c ≤ b) ∧ ∀ x ∈ l, B.contains x = false → c ≤ x := by
  induction l with
  | nil => intro o c h hb; simp only [minUnblockedStdAux] at h; subst h; exact ⟨hb _ rfl, fun b e => by cases e; exact Nat.le_refl _, by simp⟩
  | cons a t ih =>
    intro o c h hb; simp only [minUnblockedStdAux] at h; split at h
    · rename_i u; have i := ih _ _ h hb; refine ⟨i.1, i.2.1, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
      · rw [g, u] at hE; cases hE
      · exact i.2.2 x g hE
    · rename_i u; have ha : B.contains a = false := by simpa using u
      cases o with
      | none => have i := ih _ _ h (by intro b e; cases e; exact ha); have j := i.2.1 _ rfl; refine ⟨i.1, by simp, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
                · rw [g]; exact j
                · exact i.2.2 x g hE
      | some b0 =>
        have hb0 := hb _ rfl
        by_cases v : a < b0
        · simp only [v, decide_true, if_true] at h; have i := ih _ _ h (by intro b e; cases e; exact ha); have j := i.2.1 _ rfl
          refine ⟨i.1, fun b e => by cases e; omega, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact j
          · exact i.2.2 x g hE
        · simp only [v, decide_false, Bool.false_eq_true, if_false] at h; have i := ih _ _ h (by intro b e; cases e; exact hb0); have j := i.2.1 _ rfl
          refine ⟨i.1, fun b e => by cases e; exact j, fun x hx hE => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · rw [g]; omega
          · exact i.2.2 x g hE
--nohint mk


set_option maxHeartbeats 0 in
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSig s) : ValidSig (stepSig s op) := by
  simp only [ValidSig] at h
  cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSig]); (repeat' apply And.intro)))
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [sanitizeMask]
  · grind [sanitizeMask]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · omega
  · grind []
  · omega
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedStdAux_pk]
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedStdAux_pk]
  · grind [NoDupNat, removeNat, minUnblockedStdAux, minUnblockedStd, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, minUnblockedStdAux_pk]
  · grind [removeNat, minUnblockedStdAux, minUnblockedStd, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, minUnblockedStdAux_pk]
  · omega
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedStdAux_pk]
  · grind [removeNat, minUnblockedStdAux, minUnblockedStd, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, minUnblockedStdAux_pk]
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
  · grind [NoDupNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
  · grind [minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
theorem run_ok (ops : List SigOp) : ∀ s, ValidSig s → ValidSig (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rlimitRt : Nat) : ValidSig (initSig rlimitRt) := by
  first | (simp [ValidSig, initSig, NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; done) | grind [ValidSig, initSig, NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk] | (simp [ValidSig, initSig, NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; omega)
theorem reach_ok (rlimitRt : Nat) (ops : List SigOp) : ValidSig (runSig (initSig rlimitRt) ops) := run_ok ops _ (init_ok rlimitRt)
grind_pattern reach_ok => runSig (initSig rlimitRt) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSig, initSig, NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; done) | grind [ValidSig, initSig, NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk] | (simp [ValidSig, initSig, NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; omega))
  · (simp_all [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; done)
  · (simp_all [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; done)
  · (simp_all [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; done)
  · (simp_all [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, initSig, stepSig, runSig, ValidSig, sigWitnessTrace, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]; done)
  · grind [ValidSig, stepSig, NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]
  · exact (mk _ _ _ _ (by assumption) (by simp)).1
  · exact (mk _ _ _ _ (by assumption) (by simp)).2.2 _ (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, sanitizeMask, removeNat, minUnblockedStdAux, minUnblockedStd, minUnblockedRtAux, minUnblockedRt, removeFirstRt, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, NoDupNat_removeNat, removeNat_not, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStdAux_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
