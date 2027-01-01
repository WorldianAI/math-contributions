/-
  AutoPrize (autoprize.org), problem linux-net-rxrpc-rxkad-callno-mono-epoch-fresh
  Accepted 2026-12-31, proof id 61182, first solver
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
theorem sl (l : List Nat) (i v : Nat) : (setChanCall l i v).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih => cases i with
                   | zero => rfl
                   | succ j => exact congrArg (· + 1) (ih j)
theorem sm (l : List Nat) (i v : Nat) : ∀ x ∈ setChanCall l i v, x = v ∨ x ∈ l := by
  induction l generalizing i with
  | nil => intro x m; cases m
  | cons a t ih => cases i with
                   | zero => intro x m; exact (List.mem_cons.1 m).imp id (List.mem_cons_of_mem _)
                   | succ j => intro x m; rcases List.mem_cons.1 m with m | m
                               · rw [m]; exact Or.inr (by simp)
                               · exact (ih j x m).imp id (List.mem_cons_of_mem _)
theorem sg (l : List Nat) (i v : Nat) (h : i < l.length) : (setChanCall l i v).getD i 0 = v := by
  induction l generalizing i with
  | nil => cases h
  | cons a t ih => cases i with
                   | zero => rfl
                   | succ j => simp only [setChanCall, List.getD_cons_succ]; exact ih j (Nat.lt_of_succ_lt_succ h)
theorem step_ok (s : RxkadState) (o : RxkadOp) (h : ValidRxkad s) : ValidRxkad (stepRxkad s o) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have Z : ∀ c ∈ [0, 0, 0, 0], c ≤ maxRxkadCallNo := fun c m => by simp at m; rw [m]; exact Nat.zero_le _
  cases o with
  | issueChallenge => exact ⟨h1, h2, h3, h4, Nat.le_succ_of_le h5, fun p m => ⟨(h6 p m).1, Nat.lt_succ_of_lt (h6 p m).2⟩, rfl, Nat.lt_succ_self _, fun m => Nat.lt_irrefl _ (h6 _ m).2⟩
  | verifyResponse e n c =>
    simp only [stepRxkad]; split
    · exact h
    · rename_i z1; split
      · exact h
      · rename_i z2; split
        · exact h
        · rename_i z3; split
          · exact h
          · rename_i z4; split
            · exact h
            · simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.or_eq_true, not_or] at z1 z2 z3
              simp only [callNosValidRange, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, decide_eq_true_eq] at z4
              rw [z2.1] at h7; refine ⟨h1, h2, z3, z4, h5, fun p m => ?_, trivial⟩; rcases List.mem_cons.1 m with m | m
              · rw [m, z1]; exact ⟨Nat.le_refl _, h7.2.1⟩
              · exact h6 p m
  | advanceCall c =>
    simp only [stepRxkad]; split
    · exact h
    · split
      · exact h
      · rename_i z; refine ⟨h1, h2, by dsimp only; rw [sl]; exact h3, fun x m => ?_, h5, h6, h7⟩; rcases sm _ _ _ x m with q | q
        · omega
        · exact h4 x q
  | rotateEpoch =>
    simp only [stepRxkad]; split
    · exact h
    · exact ⟨Nat.le_succ_of_le h1, by dsimp only; omega, rfl, Z, h5, fun p m => ⟨Nat.le_succ_of_le (h6 p m).1, (h6 p m).2⟩, trivial⟩
theorem av (s : RxkadState) (c : Nat) (h : ValidRxkad s) (a : s.authed = true) (b : c < 4) (d : s.chanCallNos.getD c 0 < maxRxkadCallNo) : (stepRxkad s (.advanceCall c)).chanCallNos.getD c 0 = s.chanCallNos.getD c 0 + 1 := by
  simp only [stepRxkad]; rw [if_neg (by simp [a]; omega), if_neg (by omega)]; exact sg _ _ _ (by rw [h.2.2.1]; exact b)
--nohint sl
--nohint sm
--nohint sg
--nohint av



theorem run_ok (ops : List RxkadOp) : ∀ s, ValidRxkad s → ValidRxkad (runRxkad s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidRxkad (initRxkad ) := by
  first | (simp [ValidRxkad, initRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]; done) | grind [ValidRxkad, initRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone] | (simp [ValidRxkad, initRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]; omega)
theorem reach_ok  (ops : List RxkadOp) : ValidRxkad (runRxkad (initRxkad ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runRxkad (initRxkad ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRxkad, initRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]; done) | grind [ValidRxkad, initRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone] | (simp [ValidRxkad, initRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]; omega))
  · (rename_i s ops h; (try clear h2); (try clear h3); induction ops generalizing s with
       | nil => exact Nat.le_refl _
       | cons op t ih =>
         simp only [runRxkad]; refine Nat.le_trans ?_ (ih _ (step_ok _ _ h))
         simp only [ValidRxkad] at h; cases op <;> (try simp only [stepRxkad]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | rfl | omega | (dsimp only; omega) | grind [maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone])
  · (simp_all [maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone, initRxkad, stepRxkad, runRxkad, ValidRxkad, rxkadWitness]; done)
  · (simp_all [maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone, initRxkad, stepRxkad, runRxkad, ValidRxkad, rxkadWitness]; done)
  · (simp_all [maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone, initRxkad, stepRxkad, runRxkad, ValidRxkad, rxkadWitness]; done)
  · (simp_all [maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone, initRxkad, stepRxkad, runRxkad, ValidRxkad, rxkadWitness]; done)
  · grind [ValidRxkad, stepRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]
  · grind [ValidRxkad, stepRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]
  · grind [ValidRxkad, stepRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]
  · grind [ValidRxkad, stepRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]
  · rename_i a b c d; exact av _ _ a b c d
  · rename_i a b c d; rw [av _ _ a b c d]; exact d
  · grind [ValidRxkad, stepRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]
  · grind [ValidRxkad, stepRxkad, maxRxkadCallNo, setChanCall, callNosValidRange, callNosMonotone]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
