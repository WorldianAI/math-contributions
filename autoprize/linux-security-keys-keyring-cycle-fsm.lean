/-
  AutoPrize (autoprize.org), problem linux-security-keys-keyring-cycle-fsm
  Accepted 2026-12-31, proof id 60229, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
--auto
theorem he (u v : Nat) (l : List (Nat × Nat)) : hasEdge u v l = false → ∀ e ∈ l, (u, v) ≠ e := by
  induction l with
  | nil => simp
  | cons a t ih => intro h; simp only [hasEdge] at h; split at h
                   · cases h
                   · rename_i c; exact List.forall_mem_cons.2 ⟨fun e => c (by rw [← e]; simp), ih h⟩
theorem re (u v : Nat) (l : List (Nat × Nat)) : (removeEdge u v l).Sublist l ∧ (hasEdge u v l = true → (removeEdge u v l).length + 1 = l.length) := by
  induction l with
  | nil => simp [removeEdge, hasEdge]
  | cons a t ih => simp only [removeEdge, hasEdge]; split
                   · exact ⟨List.sublist_cons_self _ _, fun _ => rfl⟩
                   · exact ⟨ih.1.cons_cons _, fun h => by rw [List.length_cons, ih.2 h]; rfl⟩
theorem ae (n : Nat) (l : List (Nat × Nat)) : AllEdgesValid n l ↔ ∀ e ∈ l, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  induction l with
  | nil => simp [AllEdgesValid]
  | cons a t ih => simp only [AllEdgesValid, List.forall_mem_cons, ih, and_assoc]
theorem nd (l : List (Nat × Nat)) : NoDupEdges l ↔ l.Pairwise (fun a b => a ≠ b) := by
  induction l with
  | nil => simp [NoDupEdges]
  | cons a t ih => simp only [NoDupEdges, List.pairwise_cons, ih]
theorem km (E F : List (Nat × Nat)) (h : ∀ e ∈ E, e ∈ F) (u v : Nat) (p : KeyPath E u v) : KeyPath F u v := by
  induction p with
  | step a => exact .step (h _ a)
  | trans a _ ih => exact .trans (h _ a) ih
theorem kt (E : List (Nat × Nat)) (u v w : Nat) (p : KeyPath E u v) (q : KeyPath E v w) : KeyPath E u w := by
  induction p with
  | step a => exact .trans a q
  | trans a _ ih => exact .trans a (ih q)
def Wk (E : List (Nat × Nat)) : List Nat → Nat → Nat → Prop
  | [], u, v => u = v
  | x :: t, u, v => (u, x) ∈ E ∧ Wk E t x v
theorem kw (E : List (Nat × Nat)) (u v : Nat) (p : KeyPath E u v) : ∃ x t, Wk E (x :: t) u v := by
  induction p with
  | step a => exact ⟨_, [], a, rfl⟩
  | trans a _ ih => obtain ⟨x, t, h⟩ := ih; exact ⟨_, x :: t, a, h⟩
theorem wp (E : List (Nat × Nat)) (l : List Nat) : ∀ u v, Wk E l u v → ∀ x ∈ l, KeyPath E u x := by
  induction l with
  | nil => intro u v _ x hx; cases hx
  | cons a t ih => intro u v h x hx; rcases List.mem_cons.1 hx with g | g
                   · rw [g]; exact .step h.1
                   · exact .trans h.1 (ih a v h.2 x g)
theorem wn (E : List (Nat × Nat)) (ac : Acyclic E) (l : List Nat) : ∀ u v, Wk E l u v → (u :: l).Nodup := by
  induction l with
  | nil => intro u v _; simp
  | cons a t ih => intro u v h; exact List.nodup_cons.2 ⟨fun g => ac u (wp E _ u v h u g), ih a v h.2⟩
theorem wl (E : List (Nat × Nat)) (n : Nat) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (l : List Nat) : ∀ u v, Wk E l u v → ∀ x ∈ l, x < n := by
  induction l with
  | nil => intro u v _ x hx; cases hx
  | cons a t ih => intro u v h x hx; rcases List.mem_cons.1 hx with g | g
                   · rw [g]; exact (hE _ h.1).2
                   · exact ih a v h.2 x g
theorem ph (n : Nat) : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  induction n with
  | zero => intro l _ h; cases l with
    | nil => exact Nat.le_refl _
    | cons a t => exact absurd (h a (by simp)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro l d h; by_cases c : n ∈ l
    · have i := ih (l.erase n) (d.erase n) (fun x hx => by
        have q := (d.mem_erase_iff).1 hx; have := h x q.2; have := q.1; omega)
      rw [List.length_erase_of_mem c] at i; omega
    · have i := ih l d (fun x hx => by
        have := h x hx; have : x ≠ n := fun e => c (e ▸ hx)
        omega)
      omega
theorem cr (E : List (Nat × Nat)) (l : List Nat) : ∀ n u v, l.length ≤ n → Wk E l u v → canReach n E u v = true := by
  induction l with
  | nil => intro n u v _ h; cases n <;> simp [canReach, show u = v from h]
  | cons a t ih =>
    intro n u v hn h; cases n with
    | zero => simp at hn
    | succ n => simp only [canReach]; split
                · rfl
                · rw [List.any_eq_true]; exact ⟨(u, a), h.1, by simp [ih n a v (by simpa using hn) h.2]⟩
theorem nr (E : List (Nat × Nat)) (n : Nat) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (ac : Acyclic E) (u v : Nat) (c : canReach n E u v = false) : ¬ KeyPath E u v := by
  intro p; obtain ⟨x, t, h⟩ := kw E u v p
  have d := wn E ac _ _ _ h; have b := wl E n hE _ _ _ h
  have q := ph n _ (List.nodup_cons.1 d).2 b; rw [cr E _ n u v q h] at c; cases c
theorem ka (E : List (Nat × Nat)) (s d u v : Nat) (p : KeyPath ((s, d) :: E) u v) : KeyPath E u v ∨ ((u = s ∨ KeyPath E u s) ∧ (d = v ∨ KeyPath E d v)) := by
  induction p with
  | step a => rcases List.mem_cons.1 a with g | g
              · cases g; exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
              · exact Or.inl (.step g)
  | trans a _ ih => rcases List.mem_cons.1 a with g | g
                    · cases g; rcases ih with i | i
                      · exact Or.inr ⟨Or.inl rfl, Or.inr i⟩
                      · exact Or.inr ⟨Or.inl rfl, i.2⟩
                    · rcases ih with i | ⟨i, j⟩
                      · exact Or.inl (.trans g i)
                      · rcases i with i | i
                        · rw [i] at g; exact Or.inr ⟨Or.inr (.step g), j⟩
                        · exact Or.inr ⟨Or.inr (.trans g i), j⟩
theorem sr (k : Nat) (l : List Bool) : (setRevoked k l).length = l.length ∧ ∀ j, isRevoked j l = true → isRevoked j (setRevoked k l) = true := by
  induction l generalizing k with
  | nil => cases k <;> exact ⟨rfl, fun _ h => h⟩
  | cons a t ih => cases k with
    | zero => exact ⟨rfl, fun j h => by cases j with
        | zero => rfl
        | succ j => exact h⟩
    | succ k => exact ⟨by simp only [setRevoked, List.length_cons, (ih k).1], fun j h => by cases j with
        | zero => exact h
        | succ j => exact (ih k).2 j h⟩
--nohint he
--nohint re
--nohint ae
--nohint nd
--nohint km
--nohint kt
--nohint Wk
--nohint kw
--nohint wp
--nohint wn
--nohint wl
--nohint ph
--nohint cr
--nohint nr
--nohint ka
--nohint sr

set_option maxHeartbeats 0 in
theorem step_ok (s : KeyringState) (op : KeyringOp) (h : ValidKeyring s) : ValidKeyring (stepKeyring s op) := by
  simp only [ValidKeyring] at h
  cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKeyring]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · grind [isRevoked, hasEdge, canReach, Acyclic]
  · grind [isRevoked, hasEdge, canReach, Acyclic]
  · grind [isRevoked, hasEdge, canReach, Acyclic]
  · grind [isRevoked, hasEdge, canReach, Acyclic, AllEdgesValid]
  · rename_i c; simp only [Bool.and_eq_true, Bool.not_eq_true'] at c; exact he _ _ _ c.1.1.2
  · grind [isRevoked, hasEdge, canReach, Acyclic, NoDupEdges]
  · rename_i a b c; simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at c
    have hE := (ae _ _).1 h.2.2.2.1; have ac := h.2.2.2.2.2.1
    have q := nr _ _ (fun e he => ⟨(hE e he).1, (hE e he).2.1⟩) ac _ _ c.2; have ne : a ≠ b := c.1.1.1.1.1.2
    intro u p; rcases ka _ _ _ _ _ p with g | ⟨g1, g2⟩
    · exact ac u g
    · rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
      · exact ne (g1.symm.trans g2.symm)
      · rw [g1] at g2; exact q g2
      · rw [← g2] at g1; exact q g1
      · exact q (kt _ _ _ _ g2 g1)
  · grind [isRevoked, hasEdge, canReach, Acyclic]
  · grind [isRevoked, hasEdge, canReach, Acyclic]
  · omega
  · omega
  · omega
  · have q := h.2.2.2.1; rw [ae] at q ⊢; exact fun e he => q e ((re _ _ _).1.subset he)
  · have q := h.2.2.2.2.1; rw [nd] at q ⊢; exact q.sublist (re _ _ _).1
  · exact fun u p => h.2.2.2.2.2.1 u (km _ _ (fun e he => (re _ _ _).1.subset he) _ _ p)
  · exact Nat.le_trans (re _ _ _).1.length_le h.2.2.2.2.2.2.1
  · have q := (re _ _ _).2 (by assumption : hasEdge _ _ _ = true); have z := h.2.2.2.2.2.2.2; omega
  · omega
  · omega
  · rw [(sr _ _).1]; exact h.2.2.1
  · grind [isRevoked, Acyclic, AllEdgesValid]
  · grind [isRevoked, Acyclic, NoDupEdges]
  · grind [isRevoked, Acyclic]
  · omega
  · omega
theorem run_ok (ops : List KeyringOp) : ∀ s, ValidKeyring s → ValidKeyring (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n m ops; refine run_ok ops _ ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, by simp [initKeyring], trivial, trivial, fun u p => ?_, Nat.zero_le _, rfl⟩
    obtain ⟨x, t, h⟩ := kw _ _ _ p; cases h.1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]))
  · rename_i s ops k h; induction ops generalizing s with
    | nil => exact h
    | cons a t ih => refine ih _ ?_; cases a <;> simp only [stepKeyring] <;> split <;> first | exact h | exact (sr _ _).2 _ h
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]))
  · (simp_all [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace]; done)
  · (simp_all [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace]; done)
  · grind [ValidKeyring, stepKeyring, isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]
  · grind [ValidKeyring, stepKeyring, isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]
  · grind [ValidKeyring, stepKeyring, isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges]
  · (simp_all [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace]; done)
  · (simp_all [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace]; done)
  · (simp_all [isRevoked, setRevoked, hasEdge, removeEdge, canReach, Acyclic, AllEdgesValid, NoDupEdges, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
