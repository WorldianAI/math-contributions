/-
  OpenGoat P vs NP hub - task 24abb71ffa03
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-21 07:42 (UTC+2)
-/
import Mathlib

theorem OG.Se5890d299c0b2af3d1164e14778d3339 : ∀ (m : ℕ), let addr := fun i j k : Fin m ↦ (i.val * m + j.val) * m + k.val; ∀ (G : Fin m → Fin m → Option (Fin m)) (H : Fin m → Fin m → Fin m) (a b : List Bool), a.length = b.length → (∀ i j k, (a[addr i j k]? = some true ↔ G i j = some k) ∧ (b[addr i j k]? = some true ↔ H i j = k)) → a.length = m * m * m → ((∃ p : List (Bool × Bool), a = p.map Prod.fst ∧ b = p.map Prod.snd ∧ ∀ x ∈ p, x.1 = true → x.2 = true) ↔ ∀ i j k, G i j = some k → H i j = k) := by
  intro m addr G H a b hlen hab hL
  constructor
  · rintro ⟨p, rfl, rfl, hp⟩ i j k hG
    have ga := (hab i j k).1.2 hG
    apply (hab i j k).2.1
    rw [List.getElem?_map] at ga ⊢
    cases hpx : p[addr i j k]? with
    | none => rw [hpx] at ga; simp at ga
    | some x =>
      rw [hpx] at ga
      simp only [Option.map_some, Option.some.injEq] at ga
      simp [hp x (List.mem_of_getElem? hpx) ga]
  · intro hGH
    refine ⟨a.zip b, (List.map_fst_zip (by omega)).symm, (List.map_snd_zip (by omega)).symm, ?_⟩
    intro x hx h1
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hx
    have hna : n < a.length := by simp at hn; omega
    have hnb : n < b.length := by simp at hn; omega
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; rw [hL] at hna; simp at hna
      · exact h
    have hi : n / m / m < m := by
      rw [Nat.div_lt_iff_lt_mul hm, Nat.div_lt_iff_lt_mul hm]; rw [hL] at hna; nlinarith
    set i : Fin m := ⟨n / m / m, hi⟩
    set j : Fin m := ⟨n / m % m, Nat.mod_lt _ hm⟩
    set k : Fin m := ⟨n % m, Nat.mod_lt _ hm⟩
    have haddr : addr i j k = n := by
      show (n / m / m * m + n / m % m) * m + n % m = n
      rw [Nat.div_add_mod' (n/m) m, Nat.div_add_mod']
    simp only [List.getElem_zip] at h1 ⊢
    have ga : a[addr i j k]? = some true := by rw [haddr, List.getElem?_eq_getElem hna, h1]
    have gb := (hab i j k).2.2 (hGH i j k ((hab i j k).1.1 ga))
    rw [haddr, List.getElem?_eq_getElem hnb] at gb
    simpa using gb
