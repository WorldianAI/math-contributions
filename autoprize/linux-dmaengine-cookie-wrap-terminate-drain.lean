/-
  AutoPrize (autoprize.org), problem linux-dmaengine-cookie-wrap-terminate-drain
  Accepted 2026-12-31, proof id 61177, first solver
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
theorem t1 : ∀ a b c : Fin 9, 1 ≤ a.val → 1 ≤ b.val → 1 ≤ c.val → (c.val ∈ cyclicRange a.val (cookieDist a.val b.val) ↔ dmaAsyncIsComplete a.val b.val c.val = .inProgress) := by decide +kernel
theorem t2 : ∀ a b : Fin 9, 1 ≤ a.val → 1 ≤ b.val → cookieDist a.val b.val + 1 < 8 → cyclicRange a.val (cookieDist a.val b.val) ++ [nextCookie b.val] = cyclicRange a.val (cookieDist a.val (nextCookie b.val)) := by decide +kernel
theorem t3 : ∀ a b : Fin 9, 1 ≤ a.val → 1 ≤ b.val → cyclicRange a.val (cookieDist a.val b.val) ≠ [] → cyclicRange a.val (cookieDist a.val b.val) = nextCookie a.val :: cyclicRange (nextCookie a.val) (cookieDist (nextCookie a.val) b.val) := by decide +kernel
theorem nc (b : Nat) : 1 ≤ nextCookie b ∧ nextCookie b ≤ 8 := by unfold nextCookie COOKIE_MAX; split <;> omega
theorem cl (a k : Nat) : (cyclicRange a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [cyclicRange, List.length_cons, ih]
theorem mk (s : DmaChanState) (h1 : 1 ≤ s.lastComplete) (h2 : s.lastComplete ≤ 8) (h3 : 1 ≤ s.lastUsed) (h4 : s.lastUsed ≤ 8) (h5 : s.pending = cyclicRange s.lastComplete (cookieDist s.lastComplete s.lastUsed)) (h6 : s.pending.length + s.completedCount + s.drainedCount = s.issuedCount) : ValidDmaChan s :=
  ⟨h1, h2, h3, h4, by rw [h5, cl]; show cookieDist _ _ < 8; simp only [cookieDist, COOKIE_MAX]; split <;> omega, h5, h6, fun c a b => by rw [h5]; exact t1 ⟨_, Nat.lt_succ_of_le h2⟩ ⟨_, Nat.lt_succ_of_le h4⟩ ⟨c, Nat.lt_succ_of_le b⟩ h1 h3 a⟩
theorem ini : ValidDmaChan initDmaChan := mk _ (by decide) (by decide) (by decide) (by decide) (by decide) rfl
theorem step_ok (s : DmaChanState) (o : DmaOp) (h : ValidDmaChan s) : ValidDmaChan (stepDmaChan s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases o with
  | issueTx =>
    simp only [stepDmaChan]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, COOKIE_MAX] at z; have n := nc s.lastUsed
      refine mk _ h1 h2 n.1 n.2 ?_ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      dsimp only; rw [h6]; exact t2 ⟨_, Nat.lt_succ_of_le h2⟩ ⟨_, Nat.lt_succ_of_le h4⟩ h1 h3 (by have w := z.2; rw [h6, cl] at w; exact Nat.lt_of_not_le fun q => w (decide_eq_true q))
  | completeNext =>
    simp only [stepDmaChan]; split
    · exact h
    · rename_i c r e; rw [e] at h6 h7; have q := t3 ⟨_, Nat.lt_succ_of_le h2⟩ ⟨_, Nat.lt_succ_of_le h4⟩ h1 h3 (by rw [← h6]; simp)
      have q := h6.trans q; injection q with q1 q2; have n := nc s.lastComplete; simp only [List.length_cons] at h7
      refine mk _ (by dsimp only; rw [q1]; exact n.1) (by dsimp only; rw [q1]; exact n.2) h3 h4 (by dsimp only; rw [q1]; exact q2) (by dsimp only; omega)
  | terminateStart =>
    simp only [stepDmaChan]; split
    · exact h
    · exact h
  | terminateDrain =>
    simp only [stepDmaChan]; split
    · exact h
    · refine mk _ h3 h4 h3 h4 ?_ (by simp only [List.length_nil]; omega)
      dsimp only; rw [show cookieDist s.lastUsed s.lastUsed = 0 by unfold cookieDist; rw [if_pos (Nat.le_refl _)]; omega]; rfl
--nohint t1
--nohint t2
--nohint t3
--nohint nc
--nohint cl
--nohint mk
--nohint ini



theorem run_ok (ops : List DmaOp) : ∀ s, ValidDmaChan s → ValidDmaChan (runDmaChan s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ ini
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · grind [ValidDmaChan, stepDmaChan, COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete]
  · grind [ValidDmaChan, stepDmaChan, COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete]
  · grind [ValidDmaChan, stepDmaChan, COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete]
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
  · (simp_all [COOKIE_MAX, nextCookie, cookieDist, cyclicRange, dmaAsyncIsComplete, initDmaChan, stepDmaChan, runDmaChan, ValidDmaChan, dmaWitness]; done)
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
  · decide +kernel
