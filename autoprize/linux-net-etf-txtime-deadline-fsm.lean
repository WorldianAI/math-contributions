/-
  AutoPrize (autoprize.org), problem linux-net-etf-txtime-deadline-fsm
  Accepted 2026-12-31, proof id 60063, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumPktBytes_append (l m : List TxPkt) : sumPktBytes (l ++ m) = sumPktBytes l + sumPktBytes m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
theorem insertTx_ins_len (np : TxPkt) (l : List TxPkt) : (insertTx np l).length = l.length + 1 := by
  induction l <;> first | grind [insertTx] | grind (splits := 20) [insertTx, Option.isSome]
theorem insertTx_ins (np : TxPkt) (l : List TxPkt) (x : TxPkt) : x ∈ insertTx np l ↔ x = np ∨ x ∈ l := by
  induction l <;> first | grind [insertTx] | grind (splits := 20) [insertTx, Option.isSome]
theorem sumPktBytes_insertTx (np : TxPkt) (l : List TxPkt) : sumPktBytes (insertTx np l) = sumPktBytes l + (np.bytes) := by
  induction l <;> first | grind [insertTx, sumPktBytes] | grind (splits := 20) [insertTx, sumPktBytes, Option.isSome]
theorem sumPktBytes_app_add  (l m : List TxPkt) : sumPktBytes  (l ++ m) = sumPktBytes  l + sumPktBytes  m := by
  induction l <;> first | grind [sumPktBytes] | grind (splits := 20) [sumPktBytes, Option.isSome]
theorem ins_s (n : TxPkt) (l : List TxPkt) (hn : 1 ≤ n.bytes) : ∀ b, b ≤ n.txtime → sortedTx b l → sortedTx b (insertTx n l) := by
  induction l <;> grind [insertTx, sortedTx]
theorem st_mono (b c : Nat) (l : List TxPkt) (h : sortedTx b l) (h2 : c ≤ b) : sortedTx c l := by
  cases l <;> grind [sortedTx]
theorem ins_s2 (b : Nat) (t y : Nat) (l : List TxPkt) (hn : ¬y = 0) (h : b ≤ t) (h2 : sortedTx b l) : sortedTx b (insertTx { txtime := t, bytes := y } l) :=
  ins_s _ l (by dsimp only; omega) b h h2
--nohint ins_s
theorem sl (l : List TxPkt) : ∀ b, sortedTx b l → ∀ r ∈ l, b ≤ r.txtime := by
  induction l with
  | nil => simp
  | cons a t ih => intro b h r hr; rcases List.mem_cons.1 hr with g | g
                   · rw [g]; exact h.1
                   · exact Nat.le_trans h.1 (ih _ h.2.2 r g)
--nohint sl

theorem step_ok (s : EtfState) (op : EtfOp) (h : ValidEtf s) : ValidEtf (stepEtf s op) := by
  simp only [ValidEtf] at h
  cases op <;> (try simp only [stepEtf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidEtf]); (repeat' apply And.intro) <;> first | omega | grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2] | grind (splits := 20) [ValidEtf, Option.isSome, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]) | ((skip) <;> grind [ValidEtf, Option.isSome, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]) | (simp_all [Option.isSome]; grind [sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]) | grind (splits := 25) (ematch := 10) [ValidEtf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]))
theorem run_ok (ops : List EtfOp) : ∀ s, ValidEtf s → ValidEtf (runEtf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (deltaIn limitIn : Nat) : ValidEtf (initEtf deltaIn limitIn) := by
  first | (simp [ValidEtf, initEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; done) | grind [ValidEtf, initEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2] | (simp [ValidEtf, initEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; omega)
theorem reach_ok (deltaIn limitIn : Nat) (ops : List EtfOp) : ValidEtf (runEtf (initEtf deltaIn limitIn) ops) := run_ok ops _ (init_ok deltaIn limitIn)
grind_pattern reach_ok => runEtf (initEtf deltaIn limitIn) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidEtf, initEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; done) | grind [ValidEtf, initEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2] | (simp [ValidEtf, initEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; omega))
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · rename_i s p t h h1 h2 h3 r h4
    have q := h.2.2.2.1; rw [h1] at q; exact sl t _ q.2.2 r h4
  · (simp_all [sumPktBytes, sortedTx, insertTx, initEtf, stepEtf, runEtf, ValidEtf, etfWitnessOps, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; done)
  · (simp_all [sumPktBytes, sortedTx, insertTx, initEtf, stepEtf, runEtf, ValidEtf, etfWitnessOps, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; done)
  · (simp_all [sumPktBytes, sortedTx, insertTx, initEtf, stepEtf, runEtf, ValidEtf, etfWitnessOps, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; done)
  · (simp_all [sumPktBytes, sortedTx, insertTx, initEtf, stepEtf, runEtf, ValidEtf, etfWitnessOps, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]; done)
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · grind [ValidEtf, stepEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
       | cons op t ih =>
         simp only [runEtf] at *
         have h1 := ih (stepEtf s op)
         cases op <;> simp only [stepEtf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
       | cons op t ih =>
         simp only [runEtf] at *
         have h1 := ih (stepEtf s op)
         cases op <;> simp only [stepEtf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
       | cons op t ih =>
         simp only [runEtf] at *
         have h1 := ih (stepEtf s op)
         cases op <;> simp only [stepEtf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
       | cons op t ih =>
         simp only [runEtf] at *
         have h1 := ih (stepEtf s op)
         cases op <;> simp only [stepEtf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
       | cons op t ih =>
         simp only [runEtf] at *
         have h1 := ih (stepEtf s op)
         cases op <;> simp only [stepEtf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2])
  · (rename_i s ops h; induction ops generalizing s with
       | nil => first | assumption | grind [runEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2]
       | cons op t ih =>
         simp only [runEtf] at *
         have h1 := ih (stepEtf s op)
         cases op <;> simp only [stepEtf] at * <;> (repeat' split at *) <;> first | omega | grind [ValidEtf, sumPktBytes, sortedTx, insertTx, sumPktBytes_append, insertTx_ins_len, insertTx_ins, sumPktBytes_insertTx, sumPktBytes_app_add, st_mono, ins_s2])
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
