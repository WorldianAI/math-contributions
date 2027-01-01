/-
  AutoPrize (autoprize.org), problem linux-net-sctp-handshake-cookie-tietag-law
  Accepted 2026-12-30, proof id 59565, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : SctpState) (op : SctpOp) (h : ValidSctp s) : ValidSctp (stepSctp s op) := by
  simp only [ValidSctp] at h
  cases op <;> (try simp only [stepSctp]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSctp]); (repeat' apply And.intro) <;> first | omega | grind [ValidSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie] | grind (splits := 20) [ValidSctp, Option.isSome, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie, cases SctpPhase] | (simp_all; done) | (simp_all [Option.isSome]; grind [cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie])))
theorem run_ok (ops : List SctpOp) : ∀ s, ValidSctp s → ValidSctp (runSctp s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (secret : Nat) : ValidSctp (initSctp secret) := by
  first | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; done) | grind [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie] | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; omega)
theorem reach_ok (secret : Nat) (ops : List SctpOp) : ValidSctp (runSctp (initSctp secret) ops) := run_ok ops _ (init_ok secret)
grind_pattern reach_ok => runSctp (initSctp secret) ops
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; done) | grind [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie] | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; omega))
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · (simp_all [cookieMac, mintCookie, validCookieMac, initSctp, stepSctp, runSctp, ValidSctp, wGoodCookie, wBadCookie, wServerOps]; done)
  · grind [ValidSctp, stepSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]
  · grind [ValidSctp, stepSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]
  · grind [ValidSctp, stepSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]
  · grind [ValidSctp, stepSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]
  · (with_reducible apply run_ok; first | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; done) | grind [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie] | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; done) | grind [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie] | (simp [ValidSctp, initSctp, cookieMac, mintCookie, validCookieMac, wGoodCookie, wBadCookie]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
