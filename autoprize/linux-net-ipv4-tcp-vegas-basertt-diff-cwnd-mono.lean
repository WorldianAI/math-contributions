/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-tcp-vegas-basertt-diff-cwnd-mono
  Accepted 2026-12-31, proof id 61163, first solver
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
theorem b1 (s : VegasState) (o : VegasOp) (b : Nat) (h : s.baseRtt = some b) : ∃ c, (stepVegas s o).baseRtt = some c ∧ c ≤ b := by
  cases o with
  | pktsAcked r =>
    simp only [stepVegas]; split
    · exact ⟨b, h, Nat.le_refl _⟩
    · rw [h]; exact ⟨Nat.min b r, rfl, Nat.min_le_left _ _⟩
  | onLoss => exact ⟨b, h, Nat.le_refl _⟩
  | congAvoid =>
    refine ⟨b, ?_, Nat.le_refl _⟩; simp only [stepVegas]; split
    · exact h
    · split
      · split
        · exact h
        · split <;> exact h
      · exact h
theorem b2 (ops : List VegasOp) (s : VegasState) (b : Nat) (h : s.baseRtt = some b) : ∃ c, (runVegas s ops).baseRtt = some c ∧ c ≤ b := by
  induction ops generalizing s b with
  | nil => exact ⟨b, h, Nat.le_refl _⟩
  | cons o r ih => obtain ⟨c, h1, h2⟩ := b1 s o b h; obtain ⟨d, h3, h4⟩ := ih _ _ h1; exact ⟨d, h3, Nat.le_trans h4 h2⟩
--nohint b1
--nohint b2


set_option maxHeartbeats 0 in
theorem step_ok (s : VegasState) (op : VegasOp) (h : ValidVegas s) : ValidVegas (stepVegas s op) := by
  simp only [ValidVegas] at h
  cases op <;> (try simp only [stepVegas]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidVegas]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · grind [vegasDiff]
  · grind [vegasDiff]
  · grind [vegasDiff]
  · grind [vegasDiff]
  · omega
  · omega
  · grind [vegasDiff]
  · grind [vegasDiff]
  · grind [vegasDiff]
  · grind [vegasDiff]
  · omega
  · omega
  · omega
  · omega
  · grind [vegasDiff]
  · grind [vegasDiff]
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · grind []
theorem run_ok (ops : List VegasOp) : ∀ s, ValidVegas s → ValidVegas (runVegas s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (alpha beta cwndClamp : Nat) : ValidVegas (initVegas alpha beta cwndClamp) := by
  first | (simp [ValidVegas, initVegas, vegasDiff]; done) | grind [ValidVegas, initVegas, vegasDiff] | (simp [ValidVegas, initVegas, vegasDiff]; omega)
theorem reach_ok (alpha beta cwndClamp : Nat) (ops : List VegasOp) : ValidVegas (runVegas (initVegas alpha beta cwndClamp) ops) := run_ok ops _ (init_ok alpha beta cwndClamp)
grind_pattern reach_ok => runVegas (initVegas alpha beta cwndClamp) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVegas, initVegas, vegasDiff]; done) | grind [ValidVegas, initVegas, vegasDiff] | (simp [ValidVegas, initVegas, vegasDiff]; omega))
  · rename_i h; exact b2 _ _ _ h
  · rename_i c b m n h1 h2 h3; have : c * b / n ≤ c * b / m := Nat.div_le_div_left h3 (by omega); simp only [vegasDiff]; omega
  · grind [ValidVegas, stepVegas, vegasDiff]
  · grind [ValidVegas, stepVegas, vegasDiff]
  · grind [ValidVegas, stepVegas, vegasDiff]
  · grind [ValidVegas, stepVegas, vegasDiff]
  · grind [ValidVegas, stepVegas, vegasDiff]
  · grind [ValidVegas, stepVegas, vegasDiff]
  · grind [ValidVegas, stepVegas, vegasDiff]
  · grind [ValidVegas, stepVegas, vegasDiff]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
