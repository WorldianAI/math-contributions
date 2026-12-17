/-
  OpenGoat P vs NP hub - task c8295e1232fc
  Points: 60
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-16 18:26 (UTC+2)
-/
import Mathlib

theorem OG.S57f08ed05874cbca5fc9caeffd4e05cd : ∀ (n : ℕ) (M N : Finset (Fin n)), ∀ (k : ℕ) (L R : Fin n → Fin k), (∀ e f, L e = L f → R e = R f → e = f) → (∀ v, (M.filter (fun e ↦ L e = v)).card = 1 ∧ (N.filter (fun e ↦ L e = v)).card = 1 ∧ (M.filter (fun e ↦ R e = v)).card = 1 ∧ (N.filter (fun e ↦ R e = v)).card = 1) → (M.filter (fun e ↦ e ∉ N)).card ≠ 1 := by
  intro n M N k L R hinj hc hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hcard
  have hmem : e ∈ M.filter (fun e ↦ e ∉ N) := by rw [he]; exact Finset.mem_singleton_self e
  obtain ⟨heM, heN⟩ := Finset.mem_filter.1 hmem
  obtain ⟨f, hf⟩ := Finset.card_eq_one.1 (hc (L e)).2.1
  have hfmem : f ∈ N.filter (fun x ↦ L x = L e) := by rw [hf]; exact Finset.mem_singleton_self f
  obtain ⟨hfN, hLf⟩ := Finset.mem_filter.1 hfmem
  have hfM : f ∉ M := by
    intro hfM
    have := Finset.card_le_one.1 (le_of_eq (hc (L e)).1) e (Finset.mem_filter.2 ⟨heM, rfl⟩) f (Finset.mem_filter.2 ⟨hfM, hLf⟩)
    exact heN (this ▸ hfN)
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 (hc (R f)).2.2.1
  have hgmem : g ∈ M.filter (fun x ↦ R x = R f) := by rw [hg]; exact Finset.mem_singleton_self g
  obtain ⟨hgM, hRg⟩ := Finset.mem_filter.1 hgmem
  have hgN : g ∉ N := by
    intro hgN
    have := Finset.card_le_one.1 (le_of_eq (hc (R f)).2.2.2) f (Finset.mem_filter.2 ⟨hfN, rfl⟩) g (Finset.mem_filter.2 ⟨hgN, hRg⟩)
    exact hfM (this ▸ hgM)
  have hge : g = e := Finset.card_le_one.1 (le_of_eq hcard) g (Finset.mem_filter.2 ⟨hgM, hgN⟩) e hmem
  have hef : e = f := hinj e f hLf.symm (by rw [← hge]; exact hRg)
  exact hfM (hef ▸ heM)
