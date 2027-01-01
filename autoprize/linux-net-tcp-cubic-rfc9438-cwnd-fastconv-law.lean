/-
  AutoPrize (autoprize.org), problem linux-net-tcp-cubic-rfc9438-cwnd-fastconv-law
  Accepted 2026-12-31, proof id 60120, first solver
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
theorem cbz (a b : Nat) (h : a ≤ b) : (CUBIC_C_NUM * a * a * a) / CUBIC_C_DEN ≤ (CUBIC_C_NUM * b * b * b) / CUBIC_C_DEN :=
  Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h) h)
--nohint cbz


set_option maxHeartbeats 0 in
theorem step_ok (s : CubicState) (op : CubicOp) (h : ValidCubic s) : ValidCubic (stepCubic s op) := by
  simp only [ValidCubic] at h
  cases op <;> (try simp only [stepCubic]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidCubic]); (repeat' apply And.intro)))
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
theorem run_ok (ops : List CubicOp) : ∀ s, ValidCubic s → ValidCubic (runCubic s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initCwnd initRtt : Nat) (fastConv : Bool) : ValidCubic (initCubic initCwnd initRtt fastConv) := by
  first | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; done) | grind [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget] | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; omega)
theorem reach_ok (initCwnd initRtt : Nat) (fastConv : Bool) (ops : List CubicOp) : ValidCubic (runCubic (initCubic initCwnd initRtt fastConv) ops) := run_ok ops _ (init_ok initCwnd initRtt fastConv)
grind_pattern reach_ok => runCubic (initCubic initCwnd initRtt fastConv) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; done) | grind [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget] | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; omega))
  · grind [ValidCubic, stepCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]
  · rename_i w k a b h
    simp only [wCubic]; split <;> split
    · have := cbz (k - b) (k - a) (by omega); omega
    · exact Nat.max_le.2 ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)) (Nat.le_max_right _ _)⟩
    · omega
    · have := cbz (a - k) (b - k) (by omega); omega
  · grind [ValidCubic, stepCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]
  · rename_i w r a b h
    simp only [wEst]
    have : (EST_ALPHA_NUM * a) / (EST_ALPHA_DEN * max 1 r) ≤ (EST_ALPHA_NUM * b) / (EST_ALPHA_DEN * max 1 r) := Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
    omega
  · rfl
  · rfl
  · grind [ValidCubic, stepCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]
  · grind [ValidCubic, stepCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]
  · (simp_all [CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget, initCubic, stepCubic, runCubic, ValidCubic, cubicWitnessOps]; done)
  · grind [ValidCubic, stepCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]
  · grind [ValidCubic, stepCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]
  · grind [ValidCubic, stepCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]
  · (with_reducible apply run_ok; first | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; done) | grind [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget] | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; done) | grind [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget] | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; done) | grind [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget] | (simp [ValidCubic, initCubic, CWND_MIN, BETA_NUM, BETA_DEN, FAST_CONV_NUM, FAST_CONV_DEN, CUBIC_C_NUM, CUBIC_C_DEN, EST_ALPHA_NUM, EST_ALPHA_DEN, icbrtAux, icbrt, wCubic, wEst, cubicTarget]; omega))
  · decide +kernel
