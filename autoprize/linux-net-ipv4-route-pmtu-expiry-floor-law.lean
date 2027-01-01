/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-route-pmtu-expiry-floor-law
  Accepted 2026-12-30, proof id 59444, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : RoutePmtuState) (op : PmtuOp) (h : ValidPmtu s) : ValidPmtu (stepPmtu s op) := by
  rcases s with ⟨d, n, e, i⟩
  cases op <;> rcases e with _ | ⟨p, x⟩ <;>
    grind [ValidPmtu, stepPmtu, effectiveMtu, IPV4_MIN_MTU, PMTU_EXPIRES_SEC]
theorem run_ok (ops : List PmtuOp) : ∀ s, ValidPmtu s → ValidPmtu (runPmtu s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (d : Nat) : ValidPmtu (initPmtu d) := by
  simp [ValidPmtu, initPmtu]; omega
theorem eff_ok (s : RoutePmtuState) (h : ValidPmtu s) : IPV4_MIN_MTU ≤ effectiveMtu s := by
  rcases s with ⟨d, n, _ | ⟨p, x⟩, i⟩ <;> grind [ValidPmtu, effectiveMtu]

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | apply And.intro | intro _)
  · exact (run_ok _ _ (init_ok _)).1
  · exact (run_ok _ _ (init_ok _)).2
  · exact eff_ok _ (run_ok _ _ (init_ok _))
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
  · grind [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]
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
  · (simp [IPV4_MIN_MTU, PMTU_EXPIRES_SEC, effectiveMtu, initPmtu, stepPmtu, runPmtu, ValidPmtu, wPmtuOps]; done)
  · decide +kernel
  · decide +kernel
