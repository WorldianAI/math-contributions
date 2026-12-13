/-
  OpenGoat P vs NP hub - task 3ad5a06ce05a
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-13 11:46 (UTC+2)
-/
import Mathlib

theorem OG.S97795d10c30707dcd69da399afb7c1a7 : ∀ (s t : ℕ) (d : List Bool → List Bool), 0 < s → (∀ x : List Bool, x.length ≤ s → ∃ y : List Bool, y.length = t ∧ d y = x) → s + 1 ≤ t := by
  intro s t d hs hd
  classical
  let Vt : Finset (List Bool) := (Finset.univ : Finset (List.Vector Bool t)).image (fun v => v.toList)
  let L := fun k : ℕ => (Finset.univ : Finset (List.Vector Bool k)).image (fun v => v.toList)
  have hL : ∀ k, (L k).card = 2^k := by
    intro k
    rw [Finset.card_image_of_injective _ List.Vector.toList_injective, Finset.card_univ, card_vector,
      Fintype.card_bool]
  have hVt : Vt.card ≤ 2^t := by
    calc Vt.card ≤ (Finset.univ : Finset (List.Vector Bool t)).card := Finset.card_image_le
      _ = 2^t := by rw [Finset.card_univ, card_vector, Fintype.card_bool]
  have hsub : L s ∪ L (s-1) ⊆ Vt.image d := by
    intro x hx
    have hlen : x.length ≤ s := by
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h; simp
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h; simp
    obtain ⟨y, hy, hdy⟩ := hd x hlen
    exact Finset.mem_image.mpr ⟨y, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩, hdy⟩
  have hdisj : Disjoint (L s) (L (s-1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp h2
    have := congrArg List.length hw
    simp at this
    omega
  have hc : 2^s + 2^(s-1) ≤ 2^t := by
    calc 2^s + 2^(s-1) = (L s ∪ L (s-1)).card := by rw [Finset.card_union_of_disjoint hdisj, hL, hL]
      _ ≤ (Vt.image d).card := Finset.card_le_card hsub
      _ ≤ Vt.card := Finset.card_image_le
      _ ≤ 2^t := hVt
  have hpos : 0 < 2^(s-1) := by positivity
  have hlt : 2^s < 2^t := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
