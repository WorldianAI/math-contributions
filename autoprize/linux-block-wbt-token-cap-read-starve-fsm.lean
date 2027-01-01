/-
  AutoPrize (autoprize.org), problem linux-block-wbt-token-cap-read-starve-fsm
  Accepted 2026-12-31, proof id 60022, first solver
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
theorem wn (W k : Nat) (h : 1 ≤ W) : wbNormal W k ≤ W := by
  simp only [wbNormal]; have := Nat.div_le_self W (2 ^ k); omega
--nohint wn

set_option maxHeartbeats 0 in
theorem step_ok (s : WbtState) (op : WbtOp) (h : ValidWbt s) : ValidWbt (stepWbt s op) := by
  simp only [ValidWbt] at h
  cases op <;> (try simp only [stepWbt]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidWbt]); (repeat' apply And.intro)))
  · omega
  · omega
  · grind [wbNormal, wbBackground, limitFor, totalWrites]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [wbNormal, wbBackground, limitFor, totalWrites]
  · omega
  · omega
  · omega
  · omega
  · omega
  · assumption
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [totalWrites]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [totalWrites]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [totalWrites]
  · omega
  · omega
  · omega
  · omega
  · omega
  · grind [totalWrites]
  · grind [wbNormal, wbBackground]
  · grind [wbNormal, wbBackground]
  · exact wn _ _ h.1
  · omega
  · omega
  · grind [totalWrites]
  · grind [wbNormal, wbBackground]
  · grind [wbNormal, wbBackground]
  · grind [wbNormal]
  · omega
  · omega
  · grind [totalWrites]
  · grind [wbNormal, wbBackground]
  · grind [wbNormal, wbBackground]
  · exact wn _ _ h.1
theorem run_ok (ops : List WbtOp) : ∀ s, ValidWbt s → ValidWbt (runWbt s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWbt, initWbt, wbNormal, wbBackground, limitFor, totalWrites]; done) | grind [ValidWbt, initWbt, wbNormal, wbBackground, limitFor, totalWrites] | (simp [ValidWbt, initWbt, wbNormal, wbBackground, limitFor, totalWrites]; omega))
  · ((try simp only [stepWbt]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidWbt, stepWbt, wbNormal, wbBackground, limitFor, totalWrites])
  · ((try simp only [stepWbt]); (repeat' split) <;> first | omega | (simp_all; done) | grind [ValidWbt, stepWbt, wbNormal, wbBackground, limitFor, totalWrites])
  · grind [ValidWbt, stepWbt, wbNormal, wbBackground, limitFor, totalWrites]
  · grind [ValidWbt, stepWbt, wbNormal, wbBackground, limitFor, totalWrites]
  · grind [ValidWbt, stepWbt, wbNormal, wbBackground, limitFor, totalWrites]
  · (simp_all [wbNormal, wbBackground, limitFor, totalWrites, initWbt, stepWbt, runWbt, ValidWbt, wbtWitnessTrace]; done)
  · rfl
  · rfl
  · rfl
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
