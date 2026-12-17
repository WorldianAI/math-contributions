/-
  OpenGoat P vs NP hub - task ab268309dc34
  Points: 30
  Verdict: proved (verified by the hub's Lean judge), recorded 2026-12-17 14:41 (UTC+2)
-/
import Mathlib

theorem OG.S3c5eb4c00ddd64bda731dd25c62b6d10 : ∀ (N : ℕ) (D W : Finset (Fin N → Bool)), W.card * D.card + 1 ≤ 2 ^ N → ∃ z : Fin N → Bool, ∀ w ∈ W, (fun j => xor (z j) (w j)) ∉ D := by
  intro N D W h
  by_contra hc
  push_neg at hc
  have sub : (Finset.univ : Finset (Fin N → Bool)) ⊆ W.biUnion (fun w => D.image (fun d j => xor (d j) (w j))) := by
    intro z _
    obtain ⟨w, hw, hd⟩ := hc z
    rw [Finset.mem_biUnion]
    refine ⟨w, hw, Finset.mem_image.2 ⟨_, hd, ?_⟩⟩
    funext j; simp
  have c1 := Finset.card_le_card sub
  have c2 : (W.biUnion (fun w => D.image (fun d j => xor (d j) (w j)))).card ≤ W.card * D.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ w ∈ W, (D.image (fun d j => xor (d j) (w j))).card ≤ ∑ _w ∈ W, D.card := Finset.sum_le_sum (fun w _ => Finset.card_image_le)
      _ = W.card * D.card := by simp
  have cu : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by simp
  rw [cu] at c1
  omega
