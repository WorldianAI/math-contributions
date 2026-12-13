/-
  OpenGoat P vs NP hub - task cd428df26db8
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-12 19:24 (UTC+2)
-/
import Mathlib

theorem OG.S189e45177b92195134ae10bfec3abd77 : ∀ (n m : ℕ) (p : Fin m → Fin n) (a b t : Fin m → ℕ), ∃ d : Fin n → ℕ, (∀ j, d j ≤ 1) ∧ Finset.sum Finset.univ d ≤ m ∧ ∀ x : Fin n → Bool, Finset.sum Finset.univ (fun i => if (b i + (if x (p i) then a i else 0)) % 3 = t i then 1 else 0) % 2 = (Finset.sum Finset.univ (fun i => if b i % 3 = t i then 1 else 0) + Finset.sum Finset.univ (fun j => if x j then d j else 0)) % 2 := by
  intro n m p a b t
  classical
  refine ⟨fun j => (∑ i ∈ Finset.univ.filter (fun i => p i = j), ((if (b i + a i) % 3 = t i then 1 else 0) + (if b i % 3 = t i then 1 else 0))) % 2,
    fun j => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)), ?_, ?_⟩
  · have hle : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => p i = j), ((if (b i + a i) % 3 = t i then 1 else 0) + (if b i % 3 = t i then 1 else 0))) % 2 ≤ (Finset.univ.filter (fun i => p i = j)).card := by
      intro j
      rcases Nat.eq_zero_or_pos (Finset.univ.filter (fun i => p i = j)).card with h0 | hpos
      · rw [Finset.card_eq_zero.mp h0]; simp
      · have := Nat.mod_lt (∑ i ∈ Finset.univ.filter (fun i => p i = j), ((if (b i + a i) % 3 = t i then 1 else 0) + (if b i % 3 = t i then 1 else 0))) (show 2 > 0 by norm_num)
        omega
    have hc := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n))) (f := p) (fun i _ => Finset.mem_univ _)
    calc _ ≤ ∑ j, (Finset.univ.filter (fun i => p i = j)).card := Finset.sum_le_sum (fun j _ => hle j)
      _ = m := by rw [← hc]; simp
  · intro x
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ZMod.natCast_mod]
    have hR : ∀ j, (if x j then ∑ i ∈ Finset.univ.filter (fun i => p i = j), (((if (b i + a i) % 3 = t i then 1 else 0 : ZMod 2)) + (if b i % 3 = t i then 1 else 0)) else 0)
        = ∑ i ∈ Finset.univ.filter (fun i => p i = j), (if x (p i) then ((if (b i + a i) % 3 = t i then 1 else 0 : ZMod 2) + (if b i % 3 = t i then 1 else 0)) else 0) := by
      intro j
      by_cases hj : x j
      · rw [if_pos hj]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2, if_pos hj]
      · rw [if_neg hj]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        rw [(Finset.mem_filter.mp hi).2, if_neg hj]
    rw [Finset.sum_congr rfl (fun j _ => hR j), Finset.sum_fiberwise, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x (p i)
    · simp only [hx, if_true]
      split_ifs <;> decide
    · have hx' : x (p i) = false := by simpa using hx
      simp [hx']
