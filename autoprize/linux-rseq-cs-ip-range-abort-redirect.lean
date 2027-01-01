/-
  AutoPrize (autoprize.org), problem linux-rseq-cs-ip-range-abort-redirect
  Accepted 2026-12-31, proof id 61160, first solver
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
theorem step_ok (s : RseqState) (op : RseqOp) (h : ValidRseq s) : ValidRseq (stepRseq s op) := by
  simp only [ValidRseq] at h
  cases op <;> (try simp only [stepRseq]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidRseq]); (repeat' apply And.intro)))
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · grind [inRseqCs, validCs]
  · grind [inRseqCs, validCs]
  · grind [inRseqCs, validCs]
  · omega
  · grind [inRseqCs, validCs]
  · grind [inRseqCs, validCs]
  · grind [inRseqCs, validCs]
  · omega
  · grind [inRseqCs, validCs]
  · grind [inRseqCs, validCs]
  · grind [inRseqCs, validCs]
  · omega
  · grind []
  · grind []
  · grind []
  · omega
theorem run_ok (ops : List RseqOp) : ∀ s, ValidRseq s → ValidRseq (runRseq s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRseq (initRseq ) := by
  first | (simp [ValidRseq, initRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]; done) | grind [ValidRseq, initRseq, inRseqCs, validCs, rejRseq, goodCs, badCs] | (simp [ValidRseq, initRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]; omega)
theorem reach_ok  (ops : List RseqOp) : ValidRseq (runRseq (initRseq ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRseq (initRseq ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRseq, initRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]; done) | grind [ValidRseq, initRseq, inRseqCs, validCs, rejRseq, goodCs, badCs] | (simp [ValidRseq, initRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]; omega))
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · grind [ValidRseq, stepRseq, inRseqCs, validCs, rejRseq, goodCs, badCs]
  · (simp_all [inRseqCs, validCs, initRseq, rejRseq, stepRseq, runRseq, ValidRseq, goodCs, badCs, rseqWitness]; done)
  · (simp_all [inRseqCs, validCs, initRseq, rejRseq, stepRseq, runRseq, ValidRseq, goodCs, badCs, rseqWitness]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
