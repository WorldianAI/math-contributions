/-
  AutoPrize (autoprize.org), problem linux-security-ima-queue-pcr-extend-dedup-fsm
  Accepted 2026-12-31, proof id 59796, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findPcr_mem (k : Nat) (l : List PcrReg) (e : PcrReg) (h : findPcr k l = some e) : e ∈ l ∧ e.pcrIdx = k := by
  induction l <;> first | grind [findPcr] | grind (splits := 20) [findPcr, Option.isSome]
theorem findPcr_none (k : Nat) (l : List PcrReg) (h : findPcr k l = none) : ∀ e ∈ l, e.pcrIdx ≠ k := by
  induction l <;> first | grind [findPcr] | grind (splits := 20) [findPcr, Option.isSome]
theorem findPcr_isNone (k : Nat) (l : List PcrReg) (h : (findPcr k l).isSome = false) : findPcr k l = none := by
  induction l <;> first | grind [findPcr, Option.isSome] | grind (splits := 20) [findPcr, Option.isSome, Option.isSome]
theorem updatePcr_mem (k : Nat) (fn : PcrReg → PcrReg) (l : List PcrReg) (x : PcrReg) (h : x ∈ updatePcr k fn l) : x ∈ l ∨ ∃ e, findPcr k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findPcr, updatePcr] | grind (splits := 20) [findPcr, updatePcr, Option.isSome]
theorem updatePcr_same (k : Nat) (fn : PcrReg → PcrReg) (l : List PcrReg) (hf : ∀ e, (fn e).pcrIdx = e.pcrIdx) : findPcr k (updatePcr k fn l) = (findPcr k l).map fn := by
  induction l <;> first | grind [findPcr, updatePcr] | grind (splits := 20) [findPcr, updatePcr, Option.isSome]
theorem updatePcr_other (k j : Nat) (fn : PcrReg → PcrReg) (l : List PcrReg) (hf : ∀ e, (fn e).pcrIdx = e.pcrIdx) (h : j ≠ k) : findPcr j (updatePcr k fn l) = findPcr j l := by
  induction l <;> first | grind [findPcr, updatePcr] | grind (splits := 20) [findPcr, updatePcr, Option.isSome]
theorem updatePcr_length (k : Nat) (fn : PcrReg → PcrReg) (l : List PcrReg) : (updatePcr k fn l).length = l.length := by
  induction l <;> first | grind [updatePcr] | grind (splits := 20) [updatePcr, Option.isSome]
theorem findPcr_gs (idx : Nat) (l : List PcrReg) (x : PcrReg) (h : findPcr idx l = some x) : x ∈ l ∧ (x.pcrIdx == idx) := by
  induction l <;> first | grind [findPcr] | grind (splits := 20) [findPcr, Option.isSome]
theorem findPcr_gn (idx : Nat) (l : List PcrReg) (h : findPcr idx l = none) : ∀ x ∈ l, ¬(x.pcrIdx == idx) := by
  induction l <;> first | grind [findPcr] | grind (splits := 20) [findPcr, Option.isSome]
theorem noDupPcrs_n_hh (l : List PcrReg) : (noDupPcrs l) ↔ (l.map (·.pcrIdx)).Nodup := by
  induction l with
  | nil => simp [noDupPcrs]
  | cons a0 t ih => simp only [noDupPcrs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupPcrs_ap_id (a : PcrReg) (l : List PcrReg) (h : noDupPcrs l) (h2 : ∀ x ∈ l, x.pcrIdx ≠ a.pcrIdx) : noDupPcrs (l ++ [a]) := by
  rw [noDupPcrs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updatePcr_pcrIdx_s_hh (idx : Nat) (f : PcrReg → PcrReg) (l : List PcrReg) (hf_f : ∀ x, (f x).pcrIdx = x.pcrIdx) : ((updatePcr idx f l).map (·.pcrIdx)).Sublist (l.map (·.pcrIdx)) := by
  induction l with
  | nil => simp [updatePcr]
  | cons a0 t ih =>
    simp only [updatePcr, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupPcrs_updatePcr_id (idx : Nat) (f : PcrReg → PcrReg) (l : List PcrReg) (hf_f : ∀ x, (f x).pcrIdx = x.pcrIdx) (h : noDupPcrs l) : noDupPcrs (updatePcr idx f l) := by
  rw [noDupPcrs_n_hh] at h ⊢; exact h.sublist (updatePcr_pcrIdx_s_hh idx f l hf_f)
--w120
theorem ra (k : Nat) (e : ImaEntry) (l : List ImaEntry) : ∀ a, replayPcrAux k a (l ++ [e]) = if e.pcrIdx == k then pcrExtend (replayPcrAux k a l) e.digest else replayPcrAux k a l := by
  induction l with
  | nil => intro a; rfl
  | cons x t ih => intro a; exact ih _
theorem up (k : Nat) (f : PcrReg → PcrReg) (hf : ∀ x, (f x).pcrIdx = x.pcrIdx) (l : List PcrReg) (h : noDupPcrs l) : noDupPcrs (updatePcr k f l) ∧ (∀ x ∈ updatePcr k f l, (x ∈ l ∧ x.pcrIdx ≠ k) ∨ ∃ y ∈ l, y.pcrIdx = k ∧ x = f y) ∧ ∀ j, (findPcr j l).isSome = true → (findPcr j (updatePcr k f l)).isSome = true := by
  induction l with
  | nil => simp [updatePcr, noDupPcrs]
  | cons a t ih => obtain ⟨p, q, r⟩ := ih h.2; simp only [updatePcr]; split
                   · rename_i c; simp at c; refine ⟨⟨fun x hx => by rw [hf]; exact h.1 x hx, h.2⟩, fun x hx => ?_, fun j hj => ?_⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact Or.inr ⟨a, by simp, c, g⟩
                       · exact Or.inl ⟨by simp [g], by rw [← c]; exact h.1 x g⟩
                     · simp only [findPcr, hf] at *; split
                       · rfl
                       · rename_i d; rw [if_neg d] at hj; exact hj
                   · rename_i c; simp at c; refine ⟨⟨fun x hx => ?_, p⟩, fun x hx => ?_, fun j hj => ?_⟩
                     · rcases q x hx with g | ⟨y, g1, g2, g3⟩
                       · exact h.1 x g.1
                       · rw [g3, hf]; exact h.1 y g1
                     · rcases List.mem_cons.1 hx with g | g
                       · exact Or.inl ⟨by simp [g], by rw [g]; exact c⟩
                       · rcases q x g with e | ⟨y, g1, g2⟩
                         · exact Or.inl ⟨by simp [e.1], e.2⟩
                         · exact Or.inr ⟨y, by simp [g1], g2⟩
                     · simp only [findPcr] at *; split
                       · rfl
                       · rename_i d; rw [if_neg d] at hj; exact r j hj
theorem na (e : ImaEntry) (l : List ImaEntry) (h : noDupNormalEntries l) (h1 : e.isViolation = true ∨ ¬ hasNormalEntry e.pcrIdx e.digest l = true) : noDupNormalEntries (l ++ [e]) := by
  induction l with
  | nil => exact ⟨fun _ x hx => by simp at hx, trivial⟩
  | cons a t ih => refine ⟨fun ha x hx hv he hd => ?_, ih h.2 ?_⟩
                   · rcases List.mem_append.1 hx with g | g
                     · exact h.1 ha x g hv he hd
                     · simp at g; subst g; rcases h1 with q | q
                       · rw [hv] at q; cases q
                       · exact q (by simp [hasNormalEntry, ha, he, hd])
                   · rcases h1 with q | q
                     · exact Or.inl q
                     · right; intro g; exact q (by unfold hasNormalEntry at *; rw [List.any_cons, g, Bool.or_true])
theorem vv (s : ImaState) (k d : Nat) (b : Bool) (n m : Nat) (h : ValidIma s) (h0 : (findPcr k s.pcrs).isSome = true) (h1 : b = true ∨ ¬ hasNormalEntry k d s.log = true) (h2 : b = true → d = violationDigest) (hn : n + m = s.normalMeasured + s.violationsRecorded + 1) : ValidIma { s with pcrs := updatePcr k (fun p => { p with val := pcrExtend p.val d }) s.pcrs, log := s.log ++ [⟨k, d, b⟩], normalMeasured := n, violationsRecorded := m } := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h; obtain ⟨p, q, r⟩ := up k (fun p => { p with val := pcrExtend p.val d }) (fun _ => rfl) _ b1
  refine ⟨p, fun x hx => ?_, fun e he => ?_, na _ _ b4 h1, by simp only [List.length_append, List.length_singleton]; omega⟩
  · unfold replayPcr at *; rw [ra]; rcases q x hx with g | ⟨y, g1, g2, g3⟩
    · rw [if_neg (by simp; exact fun e => g.2 e.symm)]; exact b2 x g.1
    · subst g3; dsimp only; rw [if_pos (by simp [g2]), b2 y g1]
  · rcases List.mem_append.1 he with g | g
    · exact ⟨r _ (b3 e g).1, (b3 e g).2⟩
    · simp at g; subst g; exact ⟨r _ h0, h2⟩
theorem v1 (s : ImaState) (k d : Nat) (v : PcrReg) (h : ValidIma s) (e : findPcr k s.pcrs = some v) (h1 : ¬ hasNormalEntry k d s.log = true) : ValidIma { s with pcrs := updatePcr k (fun p => { p with val := pcrExtend p.val d }) s.pcrs, log := s.log ++ [⟨k, d, false⟩], normalMeasured := s.normalMeasured + 1 } := vv s k d false _ _ h (by rw [e]; rfl) (Or.inr h1) (by simp) (by omega)
theorem v2 (s : ImaState) (k : Nat) (v : PcrReg) (h : ValidIma s) (e : findPcr k s.pcrs = some v) : ValidIma { s with pcrs := updatePcr k (fun p => { p with val := pcrExtend p.val violationDigest }) s.pcrs, log := s.log ++ [⟨k, violationDigest, true⟩], violationsRecorded := s.violationsRecorded + 1 } := vv s k violationDigest true _ _ h (by rw [e]; rfl) (Or.inl rfl) (fun _ => rfl) (by omega)
--stepalt have q := v1 s _ _ _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2
--stepalt have q := v2 s _ _ hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2

--nohint ra
--nohint up
--nohint na
--nohint vv
--nohint v1
--nohint v2
theorem mp (n : Nat) : noDupPcrs (mkPcrs n) ∧ ∀ p ∈ mkPcrs n, p.pcrIdx < n ∧ p.val = 0 := by
  induction n with
  | zero => exact ⟨trivial, by simp [mkPcrs]⟩
  | succ n ih => refine ⟨⟨fun p hp => Nat.ne_of_lt (ih.2 p hp).1, ih.1⟩, fun p hp => ?_⟩
                 rcases List.mem_cons.1 hp with g | g
                 · rw [g]; exact ⟨Nat.lt_succ_self _, rfl⟩
                 · have := ih.2 p g; exact ⟨by omega, this.2⟩
theorem iv (n : Nat) : ValidIma (initIma n) := ⟨(mp n).1, fun p hp => (mp n).2 p hp |>.2, fun e he => (by cases he), trivial, rfl⟩
theorem sx (s : ImaState) (op : ImaOp) : ∃ u, (stepIma s op).log = s.log ++ u := by
  cases op <;> simp only [stepIma] <;> (repeat' split) <;> first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩
theorem rx (ops : List ImaOp) : ∀ s, ∃ u, (runIma s ops).log = s.log ++ u := by
  induction ops with
  | nil => intro s; exact ⟨[], (List.append_nil _).symm⟩
  | cons a t ih => intro s; obtain ⟨u, h⟩ := ih (stepIma s a); obtain ⟨v, h2⟩ := sx s a; exact ⟨v ++ u, by simp only [runIma]; rw [h, h2, List.append_assoc]⟩
--nohint mp
--nohint iv
--nohint sx
--nohint rx
--genstep
theorem step_ok (s : ImaState) (op : ImaOp) (h : ValidIma s) : ValidIma (stepIma s op) := by
  have hv0 := h
  cases op <;> (try simp only [stepIma]) <;> (repeat' split) <;> first | exact hv0 | (exact v1 s _ _ _ hv0 (by assumption) (by assumption)) | (exact v2 s _ _ hv0 (by assumption)) | (simp only [ValidIma] at h ⊢; (repeat' (with_reducible apply And.intro)) <;> first | (assumption) | omega | (simp_all; done) | (simp_all; omega) | grind [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries] | simp_all [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries] | skip)
--endgenstep


theorem run_ok (ops : List ImaOp) : ∀ s, ValidIma s → ValidIma (runIma s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (iv _)
  · rename_i s ops
    obtain ⟨u, h⟩ := rx ops s
    exact ⟨u, h, by rw [h, List.length_append]; omega⟩
  · (simp_all [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]; done)
  · (simp_all [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]; done)
  · (simp_all [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]; done)
  · grind [ValidIma, stepIma, violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]
  · grind [ValidIma, stepIma, violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]
  · grind [ValidIma, stepIma, violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]
  · (simp_all [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]; done)
  · (simp_all [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]; done)
  · (simp_all [violationDigest, pcrExtend, mkPcrs, findPcr, updatePcr, noDupPcrs, replayPcrAux, replayPcr, hasNormalEntry, noDupNormalEntries, initIma, stepIma, runIma, ValidIma, imaWitnessTrace, findPcr_mem, findPcr_none, findPcr_isNone, updatePcr_mem, updatePcr_same, updatePcr_other, updatePcr_length, findPcr_gs, findPcr_gn, noDupPcrs_ap_id, noDupPcrs_updatePcr_id]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
