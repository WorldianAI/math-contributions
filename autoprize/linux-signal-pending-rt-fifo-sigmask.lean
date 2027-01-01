/-
  AutoPrize (autoprize.org), problem linux-signal-pending-rt-fifo-sigmask
  Accepted 2026-12-31, proof id 60179, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem memNat_iff (k : Nat) (l : List Nat) : memNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_f (k : Nat) (l : List Nat) (h : memNat k l = false) : k ∉ l := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem memNat_app (k : Nat) (l m : List Nat) : memNat k (l ++ m) = (memNat k l || memNat k m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem stripUnblockable_len_le  (l : List Nat) : (stripUnblockable  l).length ≤ l.length := by
  induction l <;> first | grind [stripUnblockable] | grind (splits := 20) [stripUnblockable, Option.isSome]
theorem stripUnblockable_sub  (l : List Nat) (x : Nat) (h : x ∈ stripUnblockable  l) : x ∈ l := by
  induction l <;> first | grind [stripUnblockable] | grind (splits := 20) [stripUnblockable, Option.isSome]
theorem NoDupNat_stripUnblockable_p  (l : List Nat) (h : NoDupNat l) : NoDupNat (stripUnblockable  l) := by
  induction l <;> first | grind [stripUnblockable, NoDupNat, stripUnblockable_sub] | grind (splits := 20) [stripUnblockable, NoDupNat, stripUnblockable_sub, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat, memNat_iff] | grind (splits := 20) [NoDupNat, memNat_iff, Option.isSome]
theorem stripUnblockable_gm  (l : List Nat) (x : Nat) (h : x ∈ stripUnblockable  l) : x ∈ l := by
  induction l <;> first | grind [stripUnblockable] | grind (splits := 20) [stripUnblockable, Option.isSome]
theorem stripUnblockable_gi  (l : List Nat) (x : Nat) : x ∈ stripUnblockable  l ↔ x ∈ l ∧ ¬(x == 9 || x == 19) := by
  induction l <;> first | grind [stripUnblockable] | grind (splits := 20) [stripUnblockable, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem memNat_app_or (x : Nat) (l m : List Nat) : memNat x (l ++ m) = (memNat x l || memNat x m) := by
  induction l <;> first | grind [memNat] | grind (splits := 20) [memNat, Option.isSome]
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
theorem removeFirstRt_xs_hh (sig0 : Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (removeFirstRt sig0 l) = some (x, r)) : ∃ a b, l = a ++ x :: b ∧ r = a ++ b ∧ (x.signo == sig0) := by
  induction l generalizing r with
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
theorem removeFirstRt_xl (sig0 : Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (removeFirstRt sig0 l) = some (x, r)) : r.length + 1 = l.length := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  rw [h2, h1]; simp only [List.length_append, List.length_cons]; omega
theorem removeFirstRt_xm (sig0 : Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (removeFirstRt sig0 l) = some (x, r)) : x ∈ l ∧ (x.signo == sig0) := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  exact ⟨by rw [h1]; simp, h3⟩
theorem removeFirstRt_xu (sig0 : Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (removeFirstRt sig0 l) = some (x, r)) (y : RtSig) (hy : y ∈ r) : y ∈ l := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  rw [h2] at hy; rw [h1]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g <;> simp [g]
theorem removeFirstRt_xv (sig0 : Nat) (l : List RtSig) (x : RtSig) (r : List RtSig) (h : (removeFirstRt sig0 l) = some (x, r)) (y : RtSig) (hy : y ∈ l) (hc : ¬ (y.signo == sig0)) : y ∈ r := by
  obtain ⟨a, b, h1, h2, h3⟩ := removeFirstRt_xs_hh (h := h)
  rw [h1] at hy; rw [h2]; simp only [List.mem_append, List.mem_cons] at *; rcases hy with g | g | g
  · exact Or.inl g
  · subst g; exact absurd h3 hc
  · exact Or.inr g
theorem minUnblockedStd_pk_hh (blocked0 : List Nat) (l : List Nat) (e : Nat) (h : minUnblockedStd blocked0 l = some e) : e ∈ l ∧ (True) := by
  induction l generalizing e with
  | nil => simp [minUnblockedStd] at h
  | cons a0 t ih => first | grind [minUnblockedStd] | (simp only [minUnblockedStd] at h; (repeat' split at h) <;> grind)
grind_pattern minUnblockedStd_pk_hh => minUnblockedStd blocked0 l, some e
theorem minUnblockedStd_pk (blocked0 : List Nat) (l : List Nat) (e : Nat) (h : minUnblockedStd blocked0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [minUnblockedStd] at h
  | cons a0 t ih => first | grind [minUnblockedStd] | (simp only [minUnblockedStd] at h; (repeat' split at h) <;> grind)
theorem minUnblockedStd_bz_hh (blocked0 : List Nat) (l : List Nat) : (minUnblockedStd blocked0 l = none → ∀ x1 ∈ l, ¬ (memNat x1 blocked0 = false)) ∧ ∀ b1, minUnblockedStd blocked0 l = some b1 → (∃ x1 ∈ l, (memNat x1 blocked0 = false) ∧ b1 = x1) ∧ ∀ x1 ∈ l, (memNat x1 blocked0 = false) → b1 ≤ x1 := by
  induction l with
  | nil => simp [minUnblockedStd]
  | cons a t ih => simp only [minUnblockedStd]; constructor <;> grind
theorem minUnblockedStd_be (blocked0 : List Nat) (l : List Nat) (b1 : Nat) (h : minUnblockedStd blocked0 l = some b1) : ∃ x1 ∈ l, (memNat x1 blocked0 = false) ∧ b1 = x1 := ((minUnblockedStd_bz_hh blocked0 l).2 b1 h).1
theorem minUnblockedStd_bl (blocked0 : List Nat) (l : List Nat) (b1 : Nat) (h : minUnblockedStd blocked0 l = some b1) (x1 : Nat) (h1 : x1 ∈ l) (h2 : memNat x1 blocked0 = false) : b1 ≤ x1 := ((minUnblockedStd_bz_hh blocked0 l).2 b1 h).2 x1 h1 h2
theorem minUnblockedRt_bz_hh (blocked0 : List Nat) (l : List RtSig) : (minUnblockedRt blocked0 l = none → ∀ x1 ∈ l, ¬ (memNat x1.signo blocked0 = false)) ∧ ∀ b1, minUnblockedRt blocked0 l = some b1 → (∃ x1 ∈ l, (memNat x1.signo blocked0 = false) ∧ b1 = x1.signo) ∧ ∀ x1 ∈ l, (memNat x1.signo blocked0 = false) → b1 ≤ x1.signo := by
  induction l with
  | nil => simp [minUnblockedRt]
  | cons a t ih => simp only [minUnblockedRt]; constructor <;> grind
theorem minUnblockedRt_be (blocked0 : List Nat) (l : List RtSig) (b1 : Nat) (h : minUnblockedRt blocked0 l = some b1) : ∃ x1 ∈ l, (memNat x1.signo blocked0 = false) ∧ b1 = x1.signo := ((minUnblockedRt_bz_hh blocked0 l).2 b1 h).1
theorem minUnblockedRt_bl (blocked0 : List Nat) (l : List RtSig) (b1 : Nat) (h : minUnblockedRt blocked0 l = some b1) (x1 : RtSig) (h1 : x1 ∈ l) (h2 : memNat x1.signo blocked0 = false) : b1 ≤ x1.signo := ((minUnblockedRt_bz_hh blocked0 l).2 b1 h).2 x1 h1 h2
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
theorem mb (x : Nat) (l : List Nat) : memNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons a t ih => simp only [memNat]; split
                   · rename_i c; simp at c; simp [c]
                   · rename_i c; simp at c; simp [ih, c]
theorem rp (x : Nat) (l : List Nat) : ∀ m, removeNat x l = some m → l.Perm (x :: m) := by
  induction l with
  | nil => intro m h; simp [removeNat] at h
  | cons a t ih =>
    intro m h; simp only [removeNat] at h; split at h
    · rename_i c; simp at c; cases h; rw [c]
    · cases e : removeNat x t with
      | none => rw [e] at h; cases h
      | some r => rw [e] at h; cases h; exact ((ih _ e).cons a).trans (List.Perm.swap _ _ _)
theorem ms (B : List Nat) (l : List Nat) : (∀ c, minUnblockedStd B l = some c → c ∉ B ∧ ∀ x ∈ l, x ∉ B → c ≤ x) ∧ (minUnblockedStd B l = none → ∀ x ∈ l, x ∈ B) := by
  induction l with
  | nil => simp [minUnblockedStd]
  | cons a t ih =>
    by_cases m : a ∈ B
    · have m' := (mb a B).2 m
      cases e : minUnblockedStd B t with
      | none => simp only [minUnblockedStd, e, m']; refine ⟨by simp, fun _ x hx => ?_⟩; rcases List.mem_cons.1 hx with g | g
                · rw [g]; exact m
                · exact ih.2 e x g
      | some b => simp only [minUnblockedStd, e, m']; refine ⟨fun c hc => ?_, by simp⟩; simp at hc; subst hc
                  refine ⟨(ih.1 _ e).1, fun x hx n => ?_⟩; rcases List.mem_cons.1 hx with g | g
                  · rw [g] at n; exact absurd m n
                  · exact (ih.1 _ e).2 x g n
    · have m' : memNat a B = false := by cases q : memNat a B with
        | false => rfl
        | true => exact absurd ((mb a B).1 q) m
      cases e : minUnblockedStd B t with
      | none => simp only [minUnblockedStd, e, m']; refine ⟨fun c hc => ?_, by simp⟩; simp at hc; subst hc; refine ⟨m, fun x hx n => ?_⟩; rcases List.mem_cons.1 hx with g | g
                · rw [g]; exact Nat.le_refl _
                · exact absurd (ih.2 e x g) n
      | some b =>
        by_cases z : a ≤ b
        · simp only [minUnblockedStd, e, m']; refine ⟨fun c hc => ?_, by simp [z]⟩; simp [z] at hc; subst hc; refine ⟨m, fun x hx n => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact Nat.le_refl _
          · exact Nat.le_trans z ((ih.1 _ e).2 x g n)
        · simp only [minUnblockedStd, e, m']; refine ⟨fun c hc => ?_, by simp [z]⟩; simp [z] at hc; subst hc; refine ⟨(ih.1 _ e).1, fun x hx n => ?_⟩; rcases List.mem_cons.1 hx with g | g
          · rw [g]; omega
          · exact (ih.1 _ e).2 x g n
theorem mr (B : List Nat) (l : List RtSig) : ∀ c, minUnblockedRt B l = some c → c ∉ B := by
  induction l with
  | nil => simp [minUnblockedRt]
  | cons a t ih =>
    intro c h; simp only [minUnblockedRt] at h
    have w : ∀ x, (!memNat x B) = true → x ∉ B := fun x q z => by rw [(mb x B).2 z] at q; cases q
    split at h
    · split at h
      · rename_i q; cases h; exact w _ q
      · cases h
    · rename_i e; split at h
      · rename_i q; cases h; exact w _ (by simp at q ⊢; exact q.1)
      · cases h; exact ih _ e
theorem mrm (B : List Nat) (l : List RtSig) : (∀ c, minUnblockedRt B l = some c → ∀ x ∈ l, x.signo ∉ B → c ≤ x.signo) ∧ (minUnblockedRt B l = none → ∀ x ∈ l, x.signo ∈ B) := by
  induction l with
  | nil => simp [minUnblockedRt]
  | cons a t ih =>
    have w : ∀ x, memNat x B = false → x ∉ B := fun x q z => by rw [(mb x B).2 z] at q; cases q
    constructor
    · intro c h; simp only [minUnblockedRt] at h; split at h
      · rename_i e; split at h
        · cases h; intro x hx n; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact Nat.le_refl _
          · exact absurd (ih.2 e x g) n
        · cases h
      · rename_i b e; have i := ih.1 _ e; split at h
        · rename_i q; simp at q; cases h; intro x hx n; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact Nat.le_refl _
          · exact Nat.le_trans q.2 (i x g n)
        · rename_i q; simp at q; cases h; intro x hx n; rcases List.mem_cons.1 hx with g | g
          · rw [g] at n ⊢; have m : memNat a.signo B = false := by cases z : memNat a.signo B with
              | false => rfl
              | true => exact absurd ((mb _ _).1 z) n
            have := q m; omega
          · exact i x g n
    · intro h; simp only [minUnblockedRt] at h; split at h
      · rename_i e; split at h
        · cases h
        · rename_i q; intro x hx; rcases List.mem_cons.1 hx with g | g
          · rw [g]; exact (mb _ _).1 (by simpa using q)
          · exact ih.2 e x g
      · split at h <;> cases h
theorem dr (s : SigState) (v : ValidSigState s) (g : Nat) (e : (stepSig s .dequeueSignal).lastDelivered = some g) : ∀ x ∈ s.rtQueue, x.signo ∉ s.blocked → g ≤ x.signo := by
  simp only [stepSig] at e; intro x hx n; split at e
  · rename_i m hm; split at e
    · rename_i r hr; cases e; have a := v.2.2.2.1 g ((rp _ _ _ hr).mem_iff.2 (by simp)); have b := v.2.2.2.2.1 x hx; omega
    · cases e
  · split at e
    · rename_i k hk; split at e
      · cases e; exact (mrm _ _).1 _ hk x hx n
      · cases e
    · cases e
theorem dq (s : SigState) (g : Nat) (e : (stepSig s .dequeueSignal).lastDelivered = some g) : g ∉ s.blocked ∧ ∀ x ∈ s.stdPending, x ∉ s.blocked → g ≤ x := by
  simp only [stepSig] at e; split at e
  · rename_i m hm; split at e
    · cases e; exact (ms _ _).1 _ hm
    · cases e
  · rename_i hm; have z := (ms _ _).2 hm; split at e
    · rename_i k hk; split at e
      · cases e; exact ⟨mr _ _ _ hk, fun x hx n => absurd (z x hx) n⟩
      · cases e
    · cases e
--nohint nn
--nohint mb
--nohint rp
--nohint ms
--nohint mr
--nohint dq

set_option maxHeartbeats 0 in
theorem step_ok (s : SigState) (op : SigOp) (h : ValidSigState s) : ValidSigState (stepSig s op) := by
  have hv0 := h
  simp only [ValidSigState] at h
  cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSigState]); (repeat' apply And.intro)))
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [NoDupNat, memNat, memNat_iff, memNat_f, memNat_app, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · omega
  · grind [memNat, memNat_iff, memNat_f, memNat_app, memNat_app_or]
  · omega
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind [stripUnblockable, stripUnblockable_len_le, stripUnblockable_sub, stripUnblockable_gm, stripUnblockable_gi]
  · grind [stripUnblockable, stripUnblockable_len_le, stripUnblockable_sub, stripUnblockable_gm, stripUnblockable_gi]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl]
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · grind [removeNat, minUnblockedStd, minUnblockedStd_pk]
  · grind [removeNat, minUnblockedStd, minUnblockedStd_pk]
  · have p := rp _ _ _ ‹removeNat _ _ = some _›; have q := h.2.2.1; rw [nn] at q ⊢; exact (List.nodup_cons.1 (p.nodup_iff.1 q)).2
  · have p := rp _ _ _ ‹removeNat _ _ = some _›; intro x hx; exact h.2.2.2.1 x (p.mem_iff.2 (List.mem_cons_of_mem _ hx))
  · grind [removeNat, minUnblockedStd, minUnblockedStd_pk]
  · omega
  · have p := (rp _ _ _ ‹removeNat _ _ = some _›).length_eq; have q := h.2.2.2.2.2.2.1; rw [List.length_cons] at p; omega
  · omega
  · grind [removeFirstRt, minUnblockedStd, minUnblockedRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, mrm]
  · grind [removeFirstRt, minUnblockedStd, minUnblockedRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, mrm]
  · grind [NoDupNat, removeFirstRt, minUnblockedStd, minUnblockedRt, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, mrm]
  · grind [removeFirstRt, minUnblockedStd, minUnblockedRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, mrm]
  · grind [removeFirstRt, minUnblockedStd, minUnblockedRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, mrm]
  · grind [removeFirstRt, minUnblockedStd, minUnblockedRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, mrm]
  · omega
  · grind [removeFirstRt, minUnblockedStd, minUnblockedRt, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, mrm]
theorem run_ok (ops : List SigOp) : ∀ s, ValidSigState s → ValidSigState (runSig s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (rlim : Nat) : ValidSigState (initSig rlim) := by
  first | (simp [ValidSigState, initSig, NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; done) | grind [ValidSigState, initSig, NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr] | (simp [ValidSigState, initSig, NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; omega)
theorem reach_ok (rlim : Nat) (ops : List SigOp) : ValidSigState (runSig (initSig rlim) ops) := run_ok ops _ (init_ok rlim)
grind_pattern reach_ok => runSig (initSig rlim) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSigState, initSig, NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; done) | grind [ValidSigState, initSig, NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr] | (simp [ValidSigState, initSig, NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; omega))
  · (simp_all [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, initSig, stepSig, runSig, ValidSigState, sigWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; done)
  · (simp_all [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, initSig, stepSig, runSig, ValidSigState, sigWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; done)
  · (simp_all [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, initSig, stepSig, runSig, ValidSigState, sigWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; done)
  · (simp_all [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, initSig, stepSig, runSig, ValidSigState, sigWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; done)
  · (simp_all [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, initSig, stepSig, runSig, ValidSigState, sigWitnessTrace, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]; done)
  · rename_i e hb; exact (dq _ _ e).1 hb
  · rename_i e x hx n; exact (dq _ _ e).2 x hx n
  · exact dr _ (by assumption) _ (by assumption) _ (by assumption) (by assumption)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSig]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, memNat, stripUnblockable, removeNat, removeFirstRt, minUnblockedStd, minUnblockedRt, memNat_iff, memNat_f, memNat_app, NoDupNat_append, stripUnblockable_len_le, stripUnblockable_sub, NoDupNat_stripUnblockable_p, NoDupNat_app, NoDupNat_cat, stripUnblockable_gm, stripUnblockable_gi, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, memNat_app_or, removeFirstRt_xl, removeFirstRt_xm, removeFirstRt_xu, removeFirstRt_xv, minUnblockedStd_pk, minUnblockedStd_be, minUnblockedStd_bl, minUnblockedRt_be, minUnblockedRt_bl, mrm, dr]))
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
