/-
  AutoPrize (autoprize.org), problem linux-net-ktls-sw-recseq-nonce-sg-order-law
  Accepted 2026-12-31, proof id 59687, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem sumList_append (l m : List Nat) : sumList (l ++ m) = sumList l + sumList m := by
  induction l <;> first | grind [sumList] | grind (splits := 20) [sumList, Option.isSome]
theorem recordsChain_st (a : SgRecord) (l : List SgRecord) (h : recordsChain (a :: l)) : recordsChain l := by
  induction l <;> first | grind [recordsChain] | grind (splits := 20) [recordsChain, Option.isSome]
theorem sumList_app_add  (l m : List Nat) : sumList  (l ++ m) = sumList  l + sumList  m := by
  induction l <;> first | grind [sumList] | grind (splits := 20) [sumList, Option.isSome]
theorem rc_app (e : SgRecord) (l : List SgRecord) (h : recordsChain l) (h2 : ∀ r, l.getLast? = some r → recOrdered r e) : recordsChain (l ++ [e]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => exact ⟨h2 a rfl, trivial⟩
    | cons b r => exact ⟨h.1, ih h.2 (fun x hx => h2 x (by simpa using hx))⟩
theorem nth_app (e : SgRecord) (l : List SgRecord) : ∀ i r, nthRec (l ++ [e]) i = some r → nthRec l i = some r ∨ r = e := by
  induction l with
  | nil => intro i r h; cases i <;> simp_all [nthRec]
  | cons a t ih => intro i r h; cases i <;> simp_all [nthRec]
theorem last_nth (l : List SgRecord) (r : SgRecord) (h : l.getLast? = some r) : ∃ i, nthRec l i = some r := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => exact ⟨0, by simpa [nthRec] using h⟩
    | cons b u => obtain ⟨i, hi⟩ := ih (by simpa using h); exact ⟨i + 1, hi⟩
theorem step_ok (s : KtlsState) (op : KtlsOp) (h : ValidKtls s) : ValidKtls (stepKtls s op) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases op with
  | sendSg f =>
    simp only [stepKtls]; split
    · exact ⟨h1, h2, h3, h4⟩
    · rename_i hc
      have hc1 : s.recSeq < SEQ64_LIMIT := by simp at hc; exact hc.2
      have hc2 : 0 < f.length := by cases f <;> simp at *
      refine ⟨hc1, rc_app _ _ h2 ?_, ?_, ?_⟩
      · intro r hr
        obtain ⟨i, hi⟩ := last_nth _ _ hr
        have := h3 i r hi
        refine ⟨?_, h4 r hr⟩
        dsimp only
        rcases Nat.lt_or_ge r.epoch s.keyEpoch with hl | hl
        · exact Or.inl hl
        · have he : r.epoch = s.keyEpoch := by omega
          exact Or.inr ⟨he, this.2.2.2.2.2 he⟩
      · intro i r hr
        rcases nth_app _ _ _ _ hr with hr | hr
        · have := h3 i r hr
          refine ⟨this.1, this.2.1, this.2.2.1, by dsimp only; omega, this.2.2.2.2.1, fun he => ?_⟩
          have := this.2.2.2.2.2 he
          exact ⟨by dsimp only; omega, this.2⟩
        · subst hr; exact ⟨hc1, rfl, hc2, Nat.le_refl _, Nat.le_refl _, fun _ => ⟨Nat.lt_succ_self _, rfl⟩⟩
      · intro r hr; simp at hr; subst hr; rfl
  | keyUpdate n =>
    refine ⟨Nat.zero_le _, h2, ?_, h4⟩
    intro i r hr
    have := h3 i r hr
    simp only [stepKtls]
    refine ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, by omega, fun he => by omega⟩
--nohint rc_app
--nohint nth_app
--nohint last_nth
theorem ch (l : List SgRecord) (h : recordsChain l) : ∀ i j ri rj, i < j → nthRec l i = some ri → nthRec l j = some rj → (ri.epoch < rj.epoch ∨ (ri.epoch = rj.epoch ∧ ri.recSeq < rj.recSeq ∧ ri.ivSalt = rj.ivSalt)) ∧ ri.fragStart + ri.fragCount ≤ rj.fragStart := by
  induction l with
  | nil => intro i j ri rj _ h1; cases i <;> simp [nthRec] at h1
  | cons a t ih =>
    intro i j ri rj hij h1 h2
    cases j with
    | zero => omega
    | succ j =>
      cases t with
      | nil => cases j <;> simp [nthRec] at h2
      | cons b r =>
        have i2 := ih h.2
        cases i with
        | succ i => exact i2 i j ri rj (by omega) h1 h2
        | zero =>
          have ha : a = ri := by simpa [nthRec] using h1
          subst ha
          have hr := h.1
          simp only [recOrdered] at hr
          cases j with
          | zero =>
            have hb : b = rj := by simpa [nthRec] using h2
            subst hb; exact ⟨hr.1, by omega⟩
          | succ j =>
            have := i2 0 (j + 1) b rj (by omega) rfl h2
            refine ⟨?_, by omega⟩
            rcases hr.1 with h5 | h5 <;> rcases this.1 with h6 | h6
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr ⟨by omega, by omega, h5.2.2.trans h6.2.2⟩
theorem xi (a b c : Nat) (h : a ^^^ b = a ^^^ c) : b = c := by
  have := congrArg (fun z => a ^^^ z) h
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using this
--nohint xi
--nohint ch


theorem run_ok (ops : List KtlsOp) : ∀ s, ValidKtls s → ValidKtls (runKtls s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (initSalt : Nat) : ValidKtls (initKtls initSalt) := by
  first | (simp [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done) | grind [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add] | (simp [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; omega)
theorem reach_ok (initSalt : Nat) (ops : List KtlsOp) : ValidKtls (runKtls (initKtls initSalt) ops) := run_ok ops _ (init_ok initSalt)
grind_pattern reach_ok => runKtls (initKtls initSalt) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done) | grind [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add] | (simp [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; omega))
  · rename_i a ops i j ri rj s hij h1 h2
    have hv : ValidKtls s := reach_ok _ _
    have hc := (ch _ hv.2.1 i j ri rj hij h1 h2).1
    have n1 := (hv.2.2.1 i ri h1).2.1
    have n2 := (hv.2.2.1 j rj h2).2.1
    rcases hc with hc | hc
    · exact Or.inl hc
    · refine Or.inr ⟨hc.1, hc.2.1, ?_⟩
      rw [n1, n2, hc.2.2]; intro e
      have := xi _ _ _ (show _ ^^^ _ = _ ^^^ _ from e)
      omega
  · rename_i a ops i j ri rj s hij h1 h2
    have hv : ValidKtls s := reach_ok _ _
    exact (ch _ hv.2.1 i j ri rj hij h1 h2).2
  · (simp_all [SEQ64_LIMIT, sumList, deriveNonce, initKtls, stepKtls, runKtls, nthRec, recOrdered, recordsChain, ValidKtls, ktlsWitnessOps, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done)
  · rfl
  · rfl
  · (simp_all [SEQ64_LIMIT, sumList, deriveNonce, initKtls, stepKtls, runKtls, nthRec, recOrdered, recordsChain, ValidKtls, ktlsWitnessOps, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done)
  · (simp_all [SEQ64_LIMIT, sumList, deriveNonce, initKtls, stepKtls, runKtls, nthRec, recOrdered, recordsChain, ValidKtls, ktlsWitnessOps, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done)
  · (simp_all [SEQ64_LIMIT, sumList, deriveNonce, initKtls, stepKtls, runKtls, nthRec, recOrdered, recordsChain, ValidKtls, ktlsWitnessOps, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done)
  · (with_reducible apply run_ok; first | (simp [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done) | grind [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add] | (simp [ValidKtls, initKtls, SEQ64_LIMIT, sumList, deriveNonce, nthRec, recOrdered, recordsChain, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (simp_all [SEQ64_LIMIT, sumList, deriveNonce, initKtls, stepKtls, runKtls, nthRec, recOrdered, recordsChain, ValidKtls, ktlsWitnessOps, exhaustedState, sumList_append, recordsChain_st, sumList_app_add]; done)
  · decide +kernel
