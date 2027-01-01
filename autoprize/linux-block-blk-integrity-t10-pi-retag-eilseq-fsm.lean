/-
  AutoPrize (autoprize.org), problem linux-block-blk-integrity-t10-pi-retag-eilseq-fsm
  Accepted 2026-12-31, proof id 59964, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSector_mem (k : Nat) (l : List PiSector) (e : PiSector) (h : findSector k l = some e) : e ∈ l ∧ e.lba = k := by
  induction l <;> first | grind [findSector] | grind (splits := 20) [findSector, Option.isSome]
theorem findSector_none (k : Nat) (l : List PiSector) (h : findSector k l = none) : ∀ e ∈ l, e.lba ≠ k := by
  induction l <;> first | grind [findSector] | grind (splits := 20) [findSector, Option.isSome]
theorem findSector_isNone (k : Nat) (l : List PiSector) (h : (findSector k l).isSome = false) : findSector k l = none := by
  induction l <;> first | grind [findSector, Option.isSome] | grind (splits := 20) [findSector, Option.isSome, Option.isSome]
theorem updateSector_mem (k : Nat) (fn : PiSector → PiSector) (l : List PiSector) (x : PiSector) (h : x ∈ updateSector k fn l) : x ∈ l ∨ ∃ e, findSector k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSector, updateSector] | grind (splits := 20) [findSector, updateSector, Option.isSome]
theorem updateSector_same (k : Nat) (fn : PiSector → PiSector) (l : List PiSector) (hf : ∀ e, (fn e).lba = e.lba) : findSector k (updateSector k fn l) = (findSector k l).map fn := by
  induction l <;> first | grind [findSector, updateSector] | grind (splits := 20) [findSector, updateSector, Option.isSome]
theorem updateSector_other (k j : Nat) (fn : PiSector → PiSector) (l : List PiSector) (hf : ∀ e, (fn e).lba = e.lba) (h : j ≠ k) : findSector j (updateSector k fn l) = findSector j l := by
  induction l <;> first | grind [findSector, updateSector] | grind (splits := 20) [findSector, updateSector, Option.isSome]
theorem updateSector_length (k : Nat) (fn : PiSector → PiSector) (l : List PiSector) : (updateSector k fn l).length = l.length := by
  induction l <;> first | grind [updateSector] | grind (splits := 20) [updateSector, Option.isSome]
theorem findSector_gs (lba : Nat) (l : List PiSector) (x : PiSector) (h : findSector lba l = some x) : x ∈ l ∧ (x.lba == lba) := by
  induction l <;> first | grind [findSector] | grind (splits := 20) [findSector, Option.isSome]
theorem findSector_gn (lba : Nat) (l : List PiSector) (h : findSector lba l = none) : ∀ x ∈ l, ¬(x.lba == lba) := by
  induction l <;> first | grind [findSector] | grind (splits := 20) [findSector, Option.isSome]
theorem noDupLbas_n_hh (l : List PiSector) : (noDupLbas l) ↔ (l.map (·.lba)).Nodup := by
  induction l with
  | nil => simp [noDupLbas]
  | cons a0 t ih => simp only [noDupLbas, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupLbas_ap_id (a : PiSector) (l : List PiSector) (h : noDupLbas l) (h2 : ∀ x ∈ l, x.lba ≠ a.lba) : noDupLbas (l ++ [a]) := by
  rw [noDupLbas_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSector_lba_s_hh (lba : Nat) (f : PiSector → PiSector) (l : List PiSector) (hf_f : ∀ x, (f x).lba = x.lba) : ((updateSector lba f l).map (·.lba)).Sublist (l.map (·.lba)) := by
  induction l with
  | nil => simp [updateSector]
  | cons a0 t ih =>
    simp only [updateSector, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupLbas_updateSector_id (lba : Nat) (f : PiSector → PiSector) (l : List PiSector) (hf_f : ∀ x, (f x).lba = x.lba) (h : noDupLbas l) : noDupLbas (updateSector lba f l) := by
  rw [noDupLbas_n_hh] at h ⊢; exact h.sublist (updateSector_lba_s_hh lba f l hf_f)
--w152
theorem fn (k : Nat) (l : List PiSector) (h : findSector k l = none) : ∀ x ∈ l, x.lba ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findSector] at h; split at h
                   · cases h
                   · rename_i c; simp at c; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; exact c
                     · exact ih h x g
theorem up (k : Nat) (f : PiSector → PiSector) (hf : ∀ x, (f x).lba = x.lba) (l : List PiSector) : (∀ x ∈ updateSector k f l, ∃ y ∈ l, y.lba = x.lba) ∧ (noDupLbas l → noDupLbas (updateSector k f l)) := by
  induction l with
  | nil => simp [updateSector]
  | cons a t ih => simp only [updateSector]; split
                   · refine ⟨fun x hx => ?_, fun h => ⟨fun x hx => by rw [hf]; exact h.1 x hx, h.2⟩⟩
                     rcases List.mem_cons.1 hx with g | g
                     · exact ⟨a, by simp, by rw [g, hf]⟩
                     · exact ⟨x, by simp [g], rfl⟩
                   · refine ⟨fun x hx => ?_, fun h => ⟨fun x hx => ?_, ih.2 h.2⟩⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · exact ⟨a, by simp, by rw [g]⟩
                       · obtain ⟨y, y1, y2⟩ := ih.1 x g; exact ⟨y, by simp [y1], y2⟩
                     · obtain ⟨y, y1, y2⟩ := ih.1 x hx; rw [← y2]; exact h.1 y y1
theorem mp (d : Nat) (l : List PiSector) (h : noDupLbas l) : noDupLbas (l.map (remapSector d)) := by
  induction l with
  | nil => trivial
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩
                   obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have := h.1 y y1; rw [← y2]; simp only [remapSector]; omega
theorem step_ok (s : PiState) (op : PiOp) (h : ValidPi s) : ValidPi (stepPi s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases op with
  | writeGenerate k d a =>
    simp only [stepPi]; split
    · rename_i c; have c : findSector k s.sectors = none := by simpa using c
      exact ⟨⟨fun x hx => fn _ _ c x hx, h1⟩, h2, h3, fun z x hx => by rcases List.mem_cons.1 hx with g | g; (· rw [g]; exact ⟨rfl, rfl⟩); (· exact h4 z x g)⟩
    · exact h0
  | verifyRead k =>
    simp only [stepPi]; split
    · split
      · exact ⟨h1, fun _ => Nat.succ_pos _, by simp, h4⟩
      · rename_i v; exact ⟨h1, fun e => absurd (Option.some.inj e) v, fun _ => Nat.succ_pos _, h4⟩
    · exact h0
  | remapPartition d =>
    refine ⟨mp d _ h1, h2, h3, fun z x hx => ?_⟩
    obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have := h4 z y y1; rw [← y2]; exact ⟨this.1, by simp only [remapSector]; rw [this.2]⟩
  | corruptGuard k g =>
    simp only [stepPi]; split
    · exact ⟨(up k _ (by intro _; rfl) _).2 h1, h2, h3, fun z => absurd z (Nat.succ_ne_zero _)⟩
    · exact h0
  | corruptApp k g =>
    simp only [stepPi]; split
    · exact ⟨(up k _ (by intro _; rfl) _).2 h1, h2, h3, fun z => absurd z (Nat.succ_ne_zero _)⟩
    · exact h0
  | corruptRef k g =>
    simp only [stepPi]; split
    · exact ⟨(up k _ (by intro _; rfl) _).2 h1, h2, h3, fun z => absurd z (Nat.succ_ne_zero _)⟩
    · exact h0
--nohint fn
--nohint up
--nohint mp
--nohint step_ok


theorem run_ok (ops : List PiOp) : ∀ s, ValidPi s → ValidPi (runPi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (expApp : Nat) (chkApp : Bool) : ValidPi (initPi expApp chkApp) := by
  first | (simp [ValidPi, initPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done) | grind [ValidPi, initPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id] | (simp [ValidPi, initPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; omega)
theorem reach_ok (expApp : Nat) (chkApp : Bool) (ops : List PiOp) : ValidPi (runPi (initPi expApp chkApp) ops) := run_ok ops _ (init_ok expApp chkApp)
grind_pattern reach_ok => runPi (initPi expApp chkApp) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidPi, initPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done) | grind [ValidPi, initPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id] | (simp [ValidPi, initPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; omega))
  · (simp_all [crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, initPi, stepPi, runPi, ValidPi, piWitnessTrace, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done)
  · (simp_all [crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, initPi, stepPi, runPi, ValidPi, piWitnessTrace, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done)
  · (simp_all [crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, initPi, stepPi, runPi, ValidPi, piWitnessTrace, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done)
  · (simp_all [crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, initPi, stepPi, runPi, ValidPi, piWitnessTrace, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done)
  · (simp_all [crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, initPi, stepPi, runPi, ValidPi, piWitnessTrace, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done)
  · (simp_all [crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, initPi, stepPi, runPi, ValidPi, piWitnessTrace, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done)
  · (simp_all [crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, initPi, stepPi, runPi, ValidPi, piWitnessTrace, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]; done)
  · grind [ValidPi, stepPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]
  · grind [ValidPi, stepPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]
  · grind [ValidPi, stepPi, crc16T10, generateSector, verifySector, remapSector, findSector, updateSector, noDupLbas, findSector_mem, findSector_none, findSector_isNone, updateSector_mem, updateSector_same, updateSector_other, updateSector_length, findSector_gs, findSector_gn, noDupLbas_ap_id, noDupLbas_updateSector_id]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
