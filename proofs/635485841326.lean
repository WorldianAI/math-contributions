/-
  OpenGoat P vs NP hub - task 635485841326
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-18 07:09 (UTC+2)
-/
import Mathlib

theorem OG.Sfb4e8c8f6461456644a3cdf7461c2673 : ∃ c : Fin 16 → Fin 16 → Bool, (∀ i j, c i j = c j i) ∧ (∀ a b x y z u v : Fin 16, [a, b, x, y, z, u, v].Nodup → ¬ (c a b = true ∧ c b x = true ∧ c x y = true ∧ c y z = true ∧ c z u = true ∧ c u v = true ∧ c v a = true)) ∧ ∀ a b x y z u v w t : Fin 16, [a, b, x, y, z, u, v, w, t].Nodup → ¬ (c a b = false ∧ c b x = false ∧ c x y = false ∧ c y z = false ∧ c z u = false ∧ c u v = false ∧ c v w = false ∧ c w t = false ∧ c t a = false) := by
  refine ⟨fun i j => (decide (i.val < 8)) != (decide (j.val < 8)), ?_, ?_, ?_⟩
  · intro i j
    simp only
    generalize decide (i.val < 8) = p
    generalize decide (j.val < 8) = q
    cases p <;> cases q <;> rfl
  · intro a b x y z u v hnd h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    have key : ∀ p0 p1 p2 p3 p4 p5 p6 : Bool, ¬ ((p0 != p1) = true ∧ (p1 != p2) = true ∧ (p2 != p3) = true ∧ (p3 != p4) = true ∧ (p4 != p5) = true ∧ (p5 != p6) = true ∧ (p6 != p0) = true) := by decide
    exact key _ _ _ _ _ _ _ |>.elim ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · intro a b x y z u v w t hnd h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have k2 : ∀ p q : Bool, (p != q) = false → p = q := by decide
    have e0 := k2 _ _ h0
    have e1 := k2 _ _ h1
    have e2 := k2 _ _ h2
    have e3 := k2 _ _ h3
    have e4 := k2 _ _ h4
    have e5 := k2 _ _ h5
    have e6 := k2 _ _ h6
    have e7 := k2 _ _ h7
    have e8 := k2 _ _ h8
    have f0 : decide (a.val < 8) = decide (a.val < 8) := rfl
    have f1 : decide (b.val < 8) = decide (a.val < 8) := (e0).symm.trans f0
    have f2 : decide (x.val < 8) = decide (a.val < 8) := (e1).symm.trans f1
    have f3 : decide (y.val < 8) = decide (a.val < 8) := (e2).symm.trans f2
    have f4 : decide (z.val < 8) = decide (a.val < 8) := (e3).symm.trans f3
    have f5 : decide (u.val < 8) = decide (a.val < 8) := (e4).symm.trans f4
    have f6 : decide (v.val < 8) = decide (a.val < 8) := (e5).symm.trans f5
    have f7 : decide (w.val < 8) = decide (a.val < 8) := (e6).symm.trans f6
    have f8 : decide (t.val < 8) = decide (a.val < 8) := (e7).symm.trans f7
    have hsub : [a, b, x, y, z, u, v, w, t].toFinset ⊆ Finset.univ.filter (fun r : Fin 16 => decide (r.val < 8) = decide (a.val < 8)) := by
      intro r hr
      rw [List.mem_toFinset] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hc
    have hcard : ∀ s : Bool, (Finset.univ.filter (fun r : Fin 16 => decide (r.val < 8) = s)).card = 8 := by decide
    rw [hcard] at hc
    simp at hc
