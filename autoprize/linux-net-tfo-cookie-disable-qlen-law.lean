/-
  AutoPrize (autoprize.org), problem linux-net-tfo-cookie-disable-qlen-law
  Accepted 2026-12-30, proof id 59478, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem step_ok (s : TfoState) (op : TfoOp) (h : ValidTfo s) : ValidTfo (stepTfo s op) := by
  simp only [ValidTfo] at h
  cases op <;> (try simp only [stepTfo]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidTfo]); (repeat' apply And.intro) <;> first | omega | (simp_all; done) | grind [ValidTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled] | grind (splits := 20) [ValidTfo, Option.isSome, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]))
theorem run_ok (ops : List TfoOp) : ∀ s, ValidTfo s → ValidTfo (runTfo s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; done) | grind [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled] | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; omega))
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · grind [ValidTfo, stepTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · (simp_all [cookieTag, validCookieLen, verifyCookie, isActiveDisabled, initTfo, stepTfo, runTfo, ValidTfo, wTfoOps]; done)
  · grind [ValidTfo, stepTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]
  · (with_reducible apply run_ok; first | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; done) | grind [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled] | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; done) | grind [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled] | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; done) | grind [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled] | (simp [ValidTfo, initTfo, cookieTag, validCookieLen, verifyCookie, isActiveDisabled]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
