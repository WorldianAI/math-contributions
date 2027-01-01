/-
  AutoPrize (autoprize.org), problem linux-arch-arm64-sdei-priority-fsm
  Accepted 2026-12-31, proof id 59985, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findSdeiEv_mem (k : Nat) (l : List SdeiEvent) (e : SdeiEvent) (h : findSdeiEv k l = some e) : e ∈ l ∧ e.evId = k := by
  induction l <;> first | grind [findSdeiEv] | grind (splits := 20) [findSdeiEv, Option.isSome]
theorem findSdeiEv_none (k : Nat) (l : List SdeiEvent) (h : findSdeiEv k l = none) : ∀ e ∈ l, e.evId ≠ k := by
  induction l <;> first | grind [findSdeiEv] | grind (splits := 20) [findSdeiEv, Option.isSome]
theorem findSdeiEv_isNone (k : Nat) (l : List SdeiEvent) (h : (findSdeiEv k l).isSome = false) : findSdeiEv k l = none := by
  induction l <;> first | grind [findSdeiEv, Option.isSome] | grind (splits := 20) [findSdeiEv, Option.isSome, Option.isSome]
theorem findSdeiEv_uniq (l : List SdeiEvent) (e : SdeiEvent) (hn : NoDupSdeiEv l) (h : e ∈ l) : findSdeiEv e.evId l = some e := by
  induction l <;> first | grind [findSdeiEv, NoDupSdeiEv] | grind (splits := 20) [findSdeiEv, NoDupSdeiEv, Option.isSome]
theorem updateSdeiEv_mem (k : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (x : SdeiEvent) (h : x ∈ updateSdeiEv k fn l) : x ∈ l ∨ ∃ e, findSdeiEv k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSdeiEv, updateSdeiEv] | grind (splits := 20) [findSdeiEv, updateSdeiEv, Option.isSome]
theorem updateSdeiEv_same (k : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (hf : ∀ e, (fn e).evId = e.evId) : findSdeiEv k (updateSdeiEv k fn l) = (findSdeiEv k l).map fn := by
  induction l <;> first | grind [findSdeiEv, updateSdeiEv] | grind (splits := 20) [findSdeiEv, updateSdeiEv, Option.isSome]
theorem updateSdeiEv_other (k j : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (hf : ∀ e, (fn e).evId = e.evId) (h : j ≠ k) : findSdeiEv j (updateSdeiEv k fn l) = findSdeiEv j l := by
  induction l <;> first | grind [findSdeiEv, updateSdeiEv] | grind (splits := 20) [findSdeiEv, updateSdeiEv, Option.isSome]
theorem updateSdeiEv_memk (k : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (x : SdeiEvent) (hf : ∀ e, (fn e).evId = e.evId) (hn : NoDupSdeiEv l) (h : x ∈ updateSdeiEv k fn l) : (x ∈ l ∧ x.evId ≠ k) ∨ ∃ e, findSdeiEv k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findSdeiEv, updateSdeiEv, NoDupSdeiEv, updateSdeiEv_mem, findSdeiEv_mem] | grind (splits := 20) [findSdeiEv, updateSdeiEv, NoDupSdeiEv, updateSdeiEv_mem, findSdeiEv_mem, Option.isSome]
theorem updateSdeiEv_length (k : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) : (updateSdeiEv k fn l).length = l.length := by
  induction l <;> first | grind [updateSdeiEv] | grind (splits := 20) [updateSdeiEv, Option.isSome]
theorem NoDupSdeiEv_updateSdeiEv (k : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (hf : ∀ e, (fn e).evId = e.evId) (h : NoDupSdeiEv l) : NoDupSdeiEv (updateSdeiEv k fn l) := by
  induction l <;> first | grind [updateSdeiEv, NoDupSdeiEv, findSdeiEv_mem, updateSdeiEv_mem] | grind (splits := 20) [updateSdeiEv, NoDupSdeiEv, findSdeiEv_mem, updateSdeiEv_mem, Option.isSome]
theorem NoDupSdeiEv_append (l : List SdeiEvent) (a : SdeiEvent) (h : NoDupSdeiEv l) (h2 : ∀ x ∈ l, x.evId ≠ a.evId) : NoDupSdeiEv (l ++ [a]) := by
  induction l <;> first | grind [NoDupSdeiEv] | grind (splits := 20) [NoDupSdeiEv, Option.isSome]
theorem NoDupSdeiEv_cat_evId (l m : List SdeiEvent) : NoDupSdeiEv (l ++ m) ↔ NoDupSdeiEv l ∧ NoDupSdeiEv m ∧ ∀ x ∈ l, ∀ y ∈ m, x.evId ≠ y.evId := by
  induction l <;> first | grind [NoDupSdeiEv] | grind (splits := 20) [NoDupSdeiEv, Option.isSome]
theorem findSdeiEv_gs (eid : Nat) (l : List SdeiEvent) (x : SdeiEvent) (h : findSdeiEv eid l = some x) : x ∈ l ∧ (x.evId == eid) := by
  induction l <;> first | grind [findSdeiEv] | grind (splits := 20) [findSdeiEv, Option.isSome]
theorem findSdeiEv_gn (eid : Nat) (l : List SdeiEvent) (h : findSdeiEv eid l = none) : ∀ x ∈ l, ¬(x.evId == eid) := by
  induction l <;> first | grind [findSdeiEv] | grind (splits := 20) [findSdeiEv, Option.isSome]
theorem countSdeiState_app_add (st : SdeiEvState) (l m : List SdeiEvent) : countSdeiState st (l ++ m) = countSdeiState st l + countSdeiState st m := by
  induction l <;> first | grind [countSdeiState] | grind (splits := 20) [countSdeiState, Option.isSome]
theorem countRunningByPrio_app_add (pr : SdeiPrio) (l m : List SdeiEvent) : countRunningByPrio pr (l ++ m) = countRunningByPrio pr l + countRunningByPrio pr m := by
  induction l <;> first | grind [countRunningByPrio] | grind (splits := 20) [countRunningByPrio, Option.isSome]
theorem countSdeiState_updateSdeiEv (st : SdeiEvState) (k : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (e : SdeiEvent) (h : findSdeiEv k l = some e) : countSdeiState st (updateSdeiEv k fn l) + ((if e.state == st then 1 else 0)) = countSdeiState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findSdeiEv, updateSdeiEv, countSdeiState] | grind (splits := 20) [findSdeiEv, updateSdeiEv, countSdeiState, Option.isSome]
theorem countRunningByPrio_updateSdeiEv (pr : SdeiPrio) (k : Nat) (fn : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (e : SdeiEvent) (h : findSdeiEv k l = some e) : countRunningByPrio pr (updateSdeiEv k fn l) + ((if e.state == .running && e.prio == pr then 1 else 0)) = countRunningByPrio pr l + ((if (fn e).state == .running && (fn e).prio == pr then 1 else 0)) := by
  induction l <;> first | grind [findSdeiEv, updateSdeiEv, countRunningByPrio] | grind (splits := 20) [findSdeiEv, updateSdeiEv, countRunningByPrio, Option.isSome]
theorem countSdeiState_findSdeiEv_ge (st : SdeiEvState) (k : Nat) (l : List SdeiEvent) (e : SdeiEvent) (h : findSdeiEv k l = some e) : ((if e.state == st then 1 else 0)) ≤ countSdeiState st l := by
  induction l <;> first | grind [findSdeiEv, countSdeiState] | grind (splits := 20) [findSdeiEv, countSdeiState, Option.isSome]
theorem countRunningByPrio_findSdeiEv_ge (pr : SdeiPrio) (k : Nat) (l : List SdeiEvent) (e : SdeiEvent) (h : findSdeiEv k l = some e) : ((if e.state == .running && e.prio == pr then 1 else 0)) ≤ countRunningByPrio pr l := by
  induction l <;> first | grind [findSdeiEv, countRunningByPrio] | grind (splits := 20) [findSdeiEv, countRunningByPrio, Option.isSome]
theorem NoDupSdeiEv_n_hh (l : List SdeiEvent) : (NoDupSdeiEv l) ↔ (l.map (·.evId)).Nodup := by
  induction l with
  | nil => simp [NoDupSdeiEv]
  | cons a0 t ih => simp only [NoDupSdeiEv, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupSdeiEv_ap_id (a : SdeiEvent) (l : List SdeiEvent) (h : NoDupSdeiEv l) (h2 : ∀ x ∈ l, x.evId ≠ a.evId) : NoDupSdeiEv (l ++ [a]) := by
  rw [NoDupSdeiEv_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateSdeiEv_evId_s_hh (eid : Nat) (f : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (hf_f : ∀ x, (f x).evId = x.evId) : ((updateSdeiEv eid f l).map (·.evId)).Sublist (l.map (·.evId)) := by
  induction l with
  | nil => simp [updateSdeiEv]
  | cons a0 t ih =>
    simp only [updateSdeiEv, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupSdeiEv_updateSdeiEv_id (eid : Nat) (f : SdeiEvent → SdeiEvent) (l : List SdeiEvent) (hf_f : ∀ x, (f x).evId = x.evId) (h : NoDupSdeiEv l) : NoDupSdeiEv (updateSdeiEv eid f l) := by
  rw [NoDupSdeiEv_n_hh] at h ⊢; exact h.sublist (updateSdeiEv_evId_s_hh eid f l hf_f)
theorem countSdeiState_findSdeiEv_fle (st : SdeiEvState) (k0 : Nat) (l0 : List SdeiEvent) (e0 : SdeiEvent) (h : findSdeiEv k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countSdeiState st l0 := by
  induction l0 with
  | nil => simp [findSdeiEv] at h
  | cons a0 t0 ih =>
    simp only [findSdeiEv] at h; split at h
    · cases h; simp only [countSdeiState]; omega
    · have := ih h; simp only [countSdeiState]; omega
theorem countRunningByPrio_findSdeiEv_fle (pr : SdeiPrio) (k0 : Nat) (l0 : List SdeiEvent) (e0 : SdeiEvent) (h : findSdeiEv k0 l0 = some e0) : (if e0.state == .running && e0.prio == pr then 1 else 0) ≤ countRunningByPrio pr l0 := by
  induction l0 with
  | nil => simp [findSdeiEv] at h
  | cons a0 t0 ih =>
    simp only [findSdeiEv] at h; split at h
    · cases h; simp only [countRunningByPrio]; omega
    · have := ih h; simp only [countRunningByPrio]; omega
--auto
theorem mkz : ∀ n, (∀ c ∈ mkSdeiEvents n, c.evId < n ∧ c.state = .unregistered) ∧ NoDupSdeiEv (mkSdeiEvents n) ∧ (mkSdeiEvents n).length = n := by
  have ap : ∀ (l : List SdeiEvent) (a : SdeiEvent), (∀ x ∈ l, x.evId ≠ a.evId) → NoDupSdeiEv l → NoDupSdeiEv (l ++ [a]) := by
    intro l a; induction l with
    | nil => intro _ _; exact ⟨by simp, trivial⟩
    | cons b t ih => intro h1 h2; refine ⟨fun x hx => ?_, ih (fun x hx => h1 x (by simp [hx])) h2.2⟩
                     rcases List.mem_append.1 hx with g | g
                     · exact h2.1 x g
                     · simp at g; rw [g]; exact h1 b (by simp)
  intro n; induction n with
  | zero => exact ⟨by simp [mkSdeiEvents], trivial, rfl⟩
  | succ n ih => refine ⟨fun c hc => ?_, ap _ _ (fun x hx => Nat.ne_of_lt (ih.1 x hx).1) ih.2.1, by simp [mkSdeiEvents, ih.2.2]⟩
                 rcases List.mem_append.1 hc with g | g
                 · have := ih.1 c g; exact ⟨by omega, this.2⟩
                 · simp only [List.mem_singleton] at g; rw [g]; exact ⟨by simp, rfl⟩
--nohint mkz

theorem cuz (l : List SdeiEvent) (h : ∀ e ∈ l, e.state = .unregistered) : (∀ p, countRunningByPrio p l = 0) ∧ countSdeiState .unregistered l = l.length ∧ countSdeiState .regDisabled l = 0 ∧ countSdeiState .regEnabled l = 0 ∧ countSdeiState .running l = 0 := by
  induction l with
  | nil => simp [countRunningByPrio, countSdeiState]
  | cons a t ih => obtain ⟨a1, a2, a3, a4, a5⟩ := ih (fun e he => h e (by simp [he])); have := h a (by simp)
                   simp [countRunningByPrio, countSdeiState, this, a1, a2, a3, a4, a5]; omega
theorem iz (n : Nat) : ValidSdei (initSdei n) := by
  obtain ⟨p, q, r⟩ := mkz (if n == 0 then 1 else n); obtain ⟨a1, a2, a3, a4, a5⟩ := cuz _ (fun e he => (p e he).2)
  refine ⟨?_, q, a1 _, a1 _, ?_, ?_⟩
  · show 0 < (mkSdeiEvents _).length; rw [r]; split <;> simp_all; omega
  · show countSdeiState _ (mkSdeiEvents _) + countSdeiState _ (mkSdeiEvents _) + countSdeiState _ (mkSdeiEvents _) + countSdeiState _ (mkSdeiEvents _) = (mkSdeiEvents _).length; omega
  · show 0 = countSdeiState _ (mkSdeiEvents _) + 0; omega
--nohint cuz
--nohint iz

theorem step_ok (s : SdeiState) (op : SdeiOp) (h : ValidSdei s) : ValidSdei (stepSdei s op) := by
  simp only [ValidSdei] at h
  cases op <;> (try simp only [stepSdei]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidSdei]); (repeat' apply And.intro) <;> first | omega | grind [ValidSdei, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle] | ((try have q0 := countSdeiState_findSdeiEv_fle (h := by assumption) ..); (try have q1 := countRunningByPrio_findSdeiEv_fle (h := by assumption) ..); first | omega | grind [ValidSdei, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]) | grind (splits := 20) [ValidSdei, Option.isSome, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle, cases SdeiPrio, cases SdeiEvState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidSdei, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle, cases SdeiPrio, cases SdeiEvState]) | ((skip) <;> grind [ValidSdei, Option.isSome, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle, cases SdeiPrio, cases SdeiEvState]) | (simp_all [Option.isSome]; grind [findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]) | grind (splits := 25) (ematch := 10) [ValidSdei, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle, cases SdeiPrio, cases SdeiEvState]))
theorem run_ok (ops : List SdeiOp) : ∀ s, ValidSdei s → ValidSdei (runSdei s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem rz (ops : List SdeiOp) : ∀ s : SdeiState, ValidSdei s → ValidSdei (runSdei s ops) := by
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
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepSdei]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepSdei]) <;> (repeat' split) <;> first | rfl | grind [findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]))
  · (simp_all [findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, initSdei, stepSdei, runSdei, NoDupSdeiEv, ValidSdei, sdeiWitnessTrace, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]; done)
  · (simp_all [findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, initSdei, stepSdei, runSdei, NoDupSdeiEv, ValidSdei, sdeiWitnessTrace, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]; done)
  · grind [ValidSdei, stepSdei, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]
  · grind [ValidSdei, stepSdei, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]
  · grind [ValidSdei, stepSdei, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]
  · grind [ValidSdei, stepSdei, findSdeiEv, updateSdeiEv, countSdeiState, countRunningByPrio, mkSdeiEvents, NoDupSdeiEv, findSdeiEv_mem, findSdeiEv_none, findSdeiEv_isNone, findSdeiEv_uniq, updateSdeiEv_mem, updateSdeiEv_same, updateSdeiEv_other, updateSdeiEv_memk, updateSdeiEv_length, NoDupSdeiEv_updateSdeiEv, NoDupSdeiEv_append, NoDupSdeiEv_cat_evId, findSdeiEv_gs, findSdeiEv_gn, countSdeiState_app_add, countRunningByPrio_app_add, countSdeiState_updateSdeiEv, countRunningByPrio_updateSdeiEv, countSdeiState_findSdeiEv_ge, countRunningByPrio_findSdeiEv_ge, NoDupSdeiEv_ap_id, NoDupSdeiEv_updateSdeiEv_id, countSdeiState_findSdeiEv_fle, countRunningByPrio_findSdeiEv_fle]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
