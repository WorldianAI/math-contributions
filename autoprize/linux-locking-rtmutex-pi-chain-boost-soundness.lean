/-
  AutoPrize (autoprize.org), problem linux-locking-rtmutex-pi-chain-boost-soundness
  Accepted 2026-12-31, proof id 61274, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem ch (s : PiState) (h : PiInv s) (w o : Nat) (c : PiChain s.edges w o) : s.effPrio o ≤ s.effPrio w := by
  induction c with
  | single m => exact h.2 _ _ m
  | trans a b x y => exact Nat.le_trans y x
theorem hw (t : Nat) (l : WaitGraph) (h : hasWaiter t l = false) : ∀ w, (w, t) ∉ l := by
  induction l with
  | nil => intro w m; cases m
  | cons e r ih =>
    simp only [hasWaiter, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    intro w m; rcases List.mem_cons.1 m with m | m
    · exact h.1 (by rw [← m])
    · exact ih h.2 w m
theorem rm (w o : Nat) (l : WaitGraph) : ∀ e, e ∈ removeWaitEdge w o l → e ∈ l := by
  induction l with
  | nil => intro e m; exact m
  | cons a r ih =>
    intro e m; unfold removeWaitEdge at m; split at m
    · exact List.mem_cons_of_mem _ (ih e m)
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e m)
theorem db (s : PiState) (t : Nat) (h : PiInv s) : PiInv (deboostUncontended s t) := by
  unfold deboostUncontended; split
  · exact h
  · rename_i k; have k := hw t s.edges (by simpa using k)
    refine ⟨fun u => ?_, fun w o m => ?_⟩
    · show (if u == t then s.basePrio t else s.effPrio u) ≤ s.basePrio u
      split
      · rename_i e; rw [beq_iff_eq.1 e]; exact Nat.le_refl _
      · exact h.1 u
    · show (if o == t then s.basePrio t else s.effPrio o) ≤ (if w == t then s.basePrio t else s.effPrio w)
      have a := h.2 w o m; have b := h.1 w
      split
      · rename_i e; rw [beq_iff_eq.1 e] at m; exact absurd m (k w)
      · split
        · rename_i e; rw [beq_iff_eq.1 e] at a b; exact Nat.le_trans a b
        · exact a
theorem rl (s : PiState) (w o : Nat) (h : PiInv s) : PiInv (releaseWaiter s w o) :=
  ⟨h.1, fun a b m => h.2 a b (rm w o _ _ m)⟩
theorem rk (E : WaitGraph) (r : Nat → Nat) (h : ∀ w o, (w, o) ∈ E → r o < r w) (w o : Nat) (c : PiChain E w o) : r o < r w := by
  induction c with
  | single m => exact h _ _ m
  | trans a b x y => exact Nat.lt_trans y x
theorem nm (a b : Nat) : natMin a b ≤ a ∧ natMin a b ≤ b := by unfold natMin; split <;> omega
theorem bo (s : PiState) (w o t : Nat) : (boostEdge s w o).effPrio t ≤ s.effPrio t := by
  show (if t == o then natMin (s.effPrio o) (s.effPrio w) else s.effPrio t) ≤ _
  split
  · rename_i e; rw [beq_iff_eq.1 e]; exact (nm _ _).1
  · exact Nat.le_refl _
theorem bw (s : PiState) (w o : Nat) : (boostEdge s w o).effPrio o ≤ (boostEdge s w o).effPrio w := by
  show (if o == o then natMin (s.effPrio o) (s.effPrio w) else s.effPrio o) ≤ (if w == o then natMin (s.effPrio o) (s.effPrio w) else s.effPrio w)
  rw [if_pos (beq_self_eq_true o)]; split
  · exact Nat.le_refl _
  · exact (nm _ _).2
theorem wi : PiInv witnessBoosted := by
  refine ⟨fun t => ?_, fun w o m => ?_⟩
  · exact Nat.le_trans (bo _ 1 0 t) (Nat.le_trans (bo _ 2 1 t) (bo _ 3 2 t))
  · have m : (w, o) ∈ [(3, 2), (2, 1), (1, 0)] := m
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> subst a <;> subst b <;> decide
theorem main : Statement := by
  refine ⟨fun s w o h c => ⟨ch s h w o c, Nat.le_trans (ch s h w o c) (h.1 w)⟩, fun s w o h => ⟨bo s w o, fun t => Nat.le_trans (bo s w o t) (h t), bw s w o⟩, fun s t h => db s t h, fun s w o h => rl s w o h, fun E r h => ⟨rk E r h, fun t c => absurd (rk E r h t t c) (Nat.lt_irrefl _)⟩, wi, ?_, by decide, by decide, by decide, db _ _ (rl _ _ _ wi), by decide⟩
  exact .trans (b := 1) (.trans (b := 2) (.single (List.mem_cons_self)) (.single (List.mem_cons_of_mem _ List.mem_cons_self))) (.single (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

end Autoprize
theorem solution : Autoprize.Statement := Autoprize.main
