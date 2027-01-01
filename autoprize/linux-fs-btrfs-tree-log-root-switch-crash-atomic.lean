/-
  AutoPrize (autoprize.org), problem linux-fs-btrfs-tree-log-root-switch-crash-atomic
  Accepted 2026-12-31, proof id 61159, first solver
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
theorem step_ok (s : TreeLogState) (op : TreeLogOp) (h : ValidTreeLog s) : ValidTreeLog (stepTreeLog s op) := by
  simp only [ValidTreeLog] at h
  cases op <;> (try simp only [stepTreeLog]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTreeLog]); (repeat' apply And.intro)))
  · grind [getSlot, setSlot]
  · grind [getSlot, setSlot]
  · grind [getSlot, setSlot]
  · grind [getSlot, setSlot]
  · grind []
  · grind []
  · grind [getSlot]
  · grind [getSlot, setSlot]
  · grind [setSlot]
  · grind [setSlot]
  · grind [setSlot]
  · grind [getSlot, setSlot]
  · omega
  · omega
  · grind []
  · grind [getSlot]
theorem run_ok (ops : List TreeLogOp) : ∀ s, ValidTreeLog s → ValidTreeLog (runTreeLog s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidTreeLog (initTreeLog ) := by
  first | (simp [ValidTreeLog, initTreeLog, getSlot, setSlot]; done) | grind [ValidTreeLog, initTreeLog, getSlot, setSlot] | (simp [ValidTreeLog, initTreeLog, getSlot, setSlot]; omega)
theorem reach_ok  (ops : List TreeLogOp) : ValidTreeLog (runTreeLog (initTreeLog ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runTreeLog (initTreeLog ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTreeLog, initTreeLog, getSlot, setSlot]; done) | grind [ValidTreeLog, initTreeLog, getSlot, setSlot] | (simp [ValidTreeLog, initTreeLog, getSlot, setSlot]; omega))
  · rfl
  · rfl
  · rfl
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
  · rfl
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
  · grind [ValidTreeLog, stepTreeLog, getSlot, setSlot]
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
