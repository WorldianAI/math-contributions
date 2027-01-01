/-
  AutoPrize (autoprize.org), problem linux-mm-readahead-async-marker-max-pages-mono
  Accepted 2026-12-31, proof id 61147, first solver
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
set_option maxHeartbeats 0 in
theorem step_ok (s : RaState) (op : RaOp) (h : ValidRa s) : ValidRa (stepRa s op) := by
  simp only [ValidRa] at h
  cases op <;> (try simp only [stepRa]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRa]); (repeat' apply And.intro)))
  · omega
  · grind [initRaSize]
  · omega
  · omega
  · omega
  · grind [initRaSize]
  · omega
  · omega
  · omega
  · grind [initRaSize]
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [nextRaSize, markerPos]
  · omega
  · omega
  · omega
  · grind [nextRaSize, markerPos]
  · omega
  · omega
  · omega
  · grind [nextRaSize]
  · omega
  · omega
  · omega
  · grind [nextRaSize]
  · omega
  · omega
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
theorem run_ok (ops : List RaOp) : ∀ s, ValidRa s → ValidRa (runRa s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRa, initRa, initRaSize, nextRaSize, markerPos]; done) | grind [ValidRa, initRa, initRaSize, nextRaSize, markerPos] | (simp [ValidRa, initRa, initRaSize, nextRaSize, markerPos]; omega))
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · grind [ValidRa, stepRa, initRaSize, nextRaSize, markerPos]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
