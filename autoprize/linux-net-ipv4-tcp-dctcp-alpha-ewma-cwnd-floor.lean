/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-tcp-dctcp-alpha-ewma-cwnd-floor
  Accepted 2026-12-31, proof id 61148, first solver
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
theorem ds (c a : Nat) (h : a ≤ 1024) : c * a / 2048 ≤ c / 2 := by
  have : c * a ≤ c * 1024 := Nat.mul_le_mul_left c h
  omega
theorem dd (c a : Nat) : dctcpSsthresh c a = max 2 (c - c * a / 2048) := rfl
theorem d1 (c a : Nat) (h : a ≤ 1024) : max 2 (c / 2) ≤ dctcpSsthresh c a := by rw [dd]; have := ds c a h; omega
theorem d2 (c a b : Nat) (h : a ≤ b) : dctcpSsthresh c b ≤ dctcpSsthresh c a := by
  rw [dd, dd]; have : c * a / 2048 ≤ c * b / 2048 := Nat.div_le_div_right (Nat.mul_le_mul_left c h); omega
theorem d3 (c d a : Nat) (h : c ≤ d) (g : a ≤ 1024) : dctcpSsthresh c a ≤ dctcpSsthresh d a := by
  rw [dd, dd]; obtain ⟨k, rfl⟩ := Nat.le.dest h; have : k * a ≤ k * 1024 := Nat.mul_le_mul_left k g; rw [Nat.add_mul]; omega
theorem step_ok (s : DctcpState) (o : DctcpOp) (h : ValidDctcp s) : ValidDctcp (stepDctcp s o) := by
  have ⟨h1, h2, h3, h4, h5⟩ := h; have h1 : s.alpha ≤ 1024 := h1
  cases o with
  | ackSegment b e =>
    simp only [stepDctcp]; split
    · exact h
    · refine ⟨h1, h2, h3, h4, ?_⟩; dsimp only; split <;> omega
  | updateAlpha =>
    simp only [stepDctcp]; split
    · exact h
    · refine ⟨?_, h2, h3, h4, Nat.le_refl _⟩
      have : s.ackedBytesEcn * dctcpMaxAlpha / s.ackedBytesTotal ≤ 1024 := Nat.div_le_of_le_mul (Nat.mul_le_mul_right 1024 h5)
      show (15 * s.alpha + s.ackedBytesEcn * dctcpMaxAlpha / s.ackedBytesTotal) / 16 ≤ 1024; omega
  | enterCwr =>
    have a := d1 s.cwnd s.alpha h1; have b := dd s.cwnd s.alpha
    refine ⟨h1, ?_, ?_, ?_, h5⟩
    · show 2 ≤ dctcpSsthresh s.cwnd s.alpha; rw [dd]; omega
    · show dctcpSsthresh s.cwnd s.alpha ≤ s.cwndClamp; rw [dd]; omega
    · show 2 ≤ dctcpSsthresh s.cwnd s.alpha; rw [dd]; omega
  | additiveIncrease =>
    refine ⟨h1, ?_, ?_, h4, h5⟩
    · show 2 ≤ min s.cwndClamp (s.cwnd + 1); omega
    · show min s.cwndClamp (s.cwnd + 1) ≤ s.cwndClamp; omega
--nohint ds
--nohint dd
--nohint d1
--nohint d2
--nohint d3



theorem run_ok (ops : List DctcpOp) : ∀ s, ValidDctcp s → ValidDctcp (runDctcp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initAlpha cwndClamp : Nat) : ValidDctcp (initDctcp initAlpha cwndClamp) := by
  first | (simp [ValidDctcp, initDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]; done) | grind [ValidDctcp, initDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh] | (simp [ValidDctcp, initDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]; omega)
theorem reach_ok (initAlpha cwndClamp : Nat) (ops : List DctcpOp) : ValidDctcp (runDctcp (initDctcp initAlpha cwndClamp) ops) := run_ok ops _ (init_ok initAlpha cwndClamp)
grind_pattern reach_ok => runDctcp (initDctcp initAlpha cwndClamp) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDctcp, initDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]; done) | grind [ValidDctcp, initDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh] | (simp [ValidDctcp, initDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]; omega))
  · grind [ValidDctcp, stepDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]
  · grind [ValidDctcp, stepDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]
  · grind [ValidDctcp, stepDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]
  · grind [ValidDctcp, stepDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]
  · rename_i a b c; exact d1 _ _ b
  · rename_i a b c; exact d2 _ _ _ a
  · rename_i a b c; exact d3 _ _ _ c (Nat.le_trans a b)
  · rename_i h; exact d1 _ _ h.1
  · grind [ValidDctcp, stepDctcp, dctcpMaxAlpha, ewmaAlpha, dctcpSsthresh]
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
