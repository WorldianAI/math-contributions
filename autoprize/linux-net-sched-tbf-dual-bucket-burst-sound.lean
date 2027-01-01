/-
  AutoPrize (autoprize.org), problem linux-net-sched-tbf-dual-bucket-burst-sound
  Accepted 2026-12-31, proof id 61165, first solver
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
theorem ini (r p b m q : Nat) : ValidTbf (initTbf r p b m q) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, fun p m => (by cases m), rfl, by simp [initTbf], by simp [initTbf]⟩
--nohint ini


set_option maxHeartbeats 0 in
theorem step_ok (s : TbfState) (op : TbfOp) (h : ValidTbf s) : ValidTbf (stepTbf s op) := by
  simp only [ValidTbf] at h
  cases op <;> (try simp only [stepTbf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTbf]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind []
  · grind []
  · omega
  · grind []
  · omega
  · grind []
  · grind []
  · omega
  · omega
  · omega
  · omega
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
theorem run_ok (ops : List TbfOp) : ∀ s, ValidTbf s → ValidTbf (runTbf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _ _ _ _)
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · grind [ValidTbf, stepTbf]
  · (simp_all [initTbf, stepTbf, runTbf, ValidTbf, tbfWitness]; done)
  · (simp_all [initTbf, stepTbf, runTbf, ValidTbf, tbfWitness]; done)
  · (simp_all [initTbf, stepTbf, runTbf, ValidTbf, tbfWitness]; done)
  · (simp_all [initTbf, stepTbf, runTbf, ValidTbf, tbfWitness]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
