/-
  AutoPrize (autoprize.org), problem linux-drivers-gpio-gpiolib-desc-dir-polarity-fsm
  Accepted 2026-12-31, proof id 59976, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDesc_mem (k : Nat) (l : List GpioDesc) (e : GpioDesc) (h : findDesc k l = some e) : e ∈ l ∧ e.lineId = k := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem findDesc_none (k : Nat) (l : List GpioDesc) (h : findDesc k l = none) : ∀ e ∈ l, e.lineId ≠ k := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem findDesc_isNone (k : Nat) (l : List GpioDesc) (h : (findDesc k l).isSome = false) : findDesc k l = none := by
  induction l <;> first | grind [findDesc, Option.isSome] | grind (splits := 20) [findDesc, Option.isSome, Option.isSome]
theorem updateDesc_mem (k : Nat) (fn : GpioDesc → GpioDesc) (l : List GpioDesc) (x : GpioDesc) (h : x ∈ updateDesc k fn l) : x ∈ l ∨ ∃ e, findDesc k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDesc, updateDesc] | grind (splits := 20) [findDesc, updateDesc, Option.isSome]
theorem updateDesc_same (k : Nat) (fn : GpioDesc → GpioDesc) (l : List GpioDesc) (hf : ∀ e, (fn e).lineId = e.lineId) : findDesc k (updateDesc k fn l) = (findDesc k l).map fn := by
  induction l <;> first | grind [findDesc, updateDesc] | grind (splits := 20) [findDesc, updateDesc, Option.isSome]
theorem updateDesc_other (k j : Nat) (fn : GpioDesc → GpioDesc) (l : List GpioDesc) (hf : ∀ e, (fn e).lineId = e.lineId) (h : j ≠ k) : findDesc j (updateDesc k fn l) = findDesc j l := by
  induction l <;> first | grind [findDesc, updateDesc] | grind (splits := 20) [findDesc, updateDesc, Option.isSome]
theorem countRequested_updateDesc (k : Nat) (fn : GpioDesc → GpioDesc) (l : List GpioDesc) (e : GpioDesc) (h : findDesc k l = some e) : countRequested (updateDesc k fn l) + ((if e.flagRequested then 1 else 0)) = countRequested l + ((if (fn e).flagRequested then 1 else 0)) := by
  induction l <;> first | grind [findDesc, updateDesc, countRequested] | grind (splits := 20) [findDesc, updateDesc, countRequested, Option.isSome]
theorem countRequested_findDesc_le (k : Nat) (l : List GpioDesc) (e : GpioDesc) (h : findDesc k l = some e) : ((if e.flagRequested then 1 else 0)) ≤ countRequested l := by
  induction l <;> first | grind [findDesc, countRequested] | grind (splits := 20) [findDesc, countRequested, Option.isSome]
theorem updateDesc_length (k : Nat) (fn : GpioDesc → GpioDesc) (l : List GpioDesc) : (updateDesc k fn l).length = l.length := by
  induction l <;> first | grind [updateDesc] | grind (splits := 20) [updateDesc, Option.isSome]
theorem countRequested_append (l m : List GpioDesc) : countRequested (l ++ m) = countRequested l + countRequested m := by
  induction l <;> first | grind [countRequested] | grind (splits := 20) [countRequested, Option.isSome]
theorem findDesc_gs (lid : Nat) (l : List GpioDesc) (x : GpioDesc) (h : findDesc lid l = some x) : x ∈ l ∧ (x.lineId == lid) := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem findDesc_gn (lid : Nat) (l : List GpioDesc) (h : findDesc lid l = none) : ∀ x ∈ l, ¬(x.lineId == lid) := by
  induction l <;> first | grind [findDesc] | grind (splits := 20) [findDesc, Option.isSome]
theorem countRequested_app_add  (l m : List GpioDesc) : countRequested  (l ++ m) = countRequested  l + countRequested  m := by
  induction l <;> first | grind [countRequested] | grind (splits := 20) [countRequested, Option.isSome]
theorem noDupDescs_n_hh (l : List GpioDesc) : (noDupDescs l) ↔ (l.map (·.lineId)).Nodup := by
  induction l with
  | nil => simp [noDupDescs]
  | cons a0 t ih => simp only [noDupDescs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem noDupDescs_ap_id (a : GpioDesc) (l : List GpioDesc) (h : noDupDescs l) (h2 : ∀ x ∈ l, x.lineId ≠ a.lineId) : noDupDescs (l ++ [a]) := by
  rw [noDupDescs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateDesc_lineId_s_hh (lid : Nat) (f : GpioDesc → GpioDesc) (l : List GpioDesc) (hf_f : ∀ x, (f x).lineId = x.lineId) : ((updateDesc lid f l).map (·.lineId)).Sublist (l.map (·.lineId)) := by
  induction l with
  | nil => simp [updateDesc]
  | cons a0 t ih =>
    simp only [updateDesc, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem noDupDescs_updateDesc_id (lid : Nat) (f : GpioDesc → GpioDesc) (l : List GpioDesc) (hf_f : ∀ x, (f x).lineId = x.lineId) (h : noDupDescs l) : noDupDescs (updateDesc lid f l) := by
  rw [noDupDescs_n_hh] at h ⊢; exact h.sublist (updateDesc_lineId_s_hh lid f l hf_f)
theorem countRequested_findDesc_fle  (k0 : Nat) (l0 : List GpioDesc) (e0 : GpioDesc) (h : findDesc k0 l0 = some e0) : (if e0.flagRequested then 1 else 0) ≤ countRequested l0 := by
  induction l0 with
  | nil => simp [findDesc] at h
  | cons a0 t0 ih =>
    simp only [findDesc] at h; split at h
    · cases h; simp only [countRequested]; omega
    · have := ih h; simp only [countRequested]; omega
--auto
theorem mkz : ∀ n, (∀ c ∈ mkDescs n, c.lineId < n ∧ c.flagRequested = false ∧ c.owner = none ∧ c.flagIsOut = false) ∧ noDupDescs (mkDescs n) ∧ countRequested (mkDescs n) = 0 := by
  intro n; induction n with
  | zero => exact ⟨by simp [mkDescs], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ⟨fun x hx => Nat.ne_of_lt (ih.1 x hx).1, ih.2.1⟩, by simp [mkDescs, countRequested, ih.2.2]⟩
                 rcases List.mem_cons.1 hc with g | g
                 · rw [g]; exact ⟨Nat.lt_succ_self _, rfl, rfl, rfl⟩
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
theorem iz (n : Nat) : ValidGpio (initGpio n) := by
  obtain ⟨p, q, r⟩ := mkz n
  exact ⟨q, fun d hd => by obtain ⟨_, a, b, c⟩ := p d hd; simp [a, b, c], by simp only [initGpio, r]⟩
--nohint mkz
--nohint iz

theorem step_ok (s : GpioState) (op : GpioOp) (h : ValidGpio s) : ValidGpio (stepGpio s op) := by
  simp only [ValidGpio] at h
  cases op <;> (try simp only [stepGpio]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidGpio]); (repeat' apply And.intro) <;> first | omega | grind [ValidGpio, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle] | ((try have q0 := countRequested_findDesc_fle (h := by assumption) ..); first | omega | grind [ValidGpio, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]) | grind (splits := 20) [ValidGpio, Option.isSome, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidGpio, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]) | ((skip) <;> grind [ValidGpio, Option.isSome, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]) | (simp_all [Option.isSome]; grind [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]) | grind (splits := 25) (ematch := 10) [ValidGpio, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]))
theorem run_ok (ops : List GpioOp) : ∀ s, ValidGpio s → ValidGpio (runGpio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List GpioOp) : ∀ s : GpioState, ValidGpio s → ValidGpio (runGpio s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (step_ok s o h)

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact rz ops _ (iz n)
  · (simp_all [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, initGpio, stepGpio, runGpio, ValidGpio, gpioWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]; done)
  · (simp_all [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, initGpio, stepGpio, runGpio, ValidGpio, gpioWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]; done)
  · (simp_all [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, initGpio, stepGpio, runGpio, ValidGpio, gpioWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]; done)
  · grind [ValidGpio, stepGpio, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]
  · grind [ValidGpio, stepGpio, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]
  · grind [ValidGpio, stepGpio, applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]
  · (simp_all [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, initGpio, stepGpio, runGpio, ValidGpio, gpioWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]; done)
  · (simp_all [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, initGpio, stepGpio, runGpio, ValidGpio, gpioWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]; done)
  · (simp_all [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, initGpio, stepGpio, runGpio, ValidGpio, gpioWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]; done)
  · (simp_all [applyPolarity, gpiodGetValue, mkDescs, findDesc, updateDesc, noDupDescs, countRequested, initGpio, stepGpio, runGpio, ValidGpio, gpioWitnessTrace, findDesc_mem, findDesc_none, findDesc_isNone, updateDesc_mem, updateDesc_same, updateDesc_other, countRequested_updateDesc, countRequested_findDesc_le, updateDesc_length, countRequested_append, findDesc_gs, findDesc_gn, countRequested_app_add, noDupDescs_ap_id, noDupDescs_updateDesc_id, countRequested_findDesc_fle]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
