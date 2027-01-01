/-
  AutoPrize (autoprize.org), problem linux-fs-verity-enable-writecount-immutable-safety
  Accepted 2026-12-31, proof id 59755, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVerityFile_mem (k : Nat) (l : List VerityFile) (e : VerityFile) (h : findVerityFile k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findVerityFile] | grind (splits := 20) [findVerityFile, Option.isSome]
theorem findVerityFile_none (k : Nat) (l : List VerityFile) (h : findVerityFile k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findVerityFile] | grind (splits := 20) [findVerityFile, Option.isSome]
theorem findVerityFile_isNone (k : Nat) (l : List VerityFile) (h : (findVerityFile k l).isSome = false) : findVerityFile k l = none := by
  induction l <;> first | grind [findVerityFile, Option.isSome] | grind (splits := 20) [findVerityFile, Option.isSome, Option.isSome]
theorem findVerityFile_uniq (l : List VerityFile) (e : VerityFile) (hn : NoDupVerityFiles l) (h : e ∈ l) : findVerityFile e.ino l = some e := by
  induction l <;> first | grind [findVerityFile, NoDupVerityFiles] | grind (splits := 20) [findVerityFile, NoDupVerityFiles, Option.isSome]
theorem updVerityFile_mem (k : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (x : VerityFile) (h : x ∈ updVerityFile k fn l) : x ∈ l ∨ ∃ e, findVerityFile k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVerityFile, updVerityFile] | grind (splits := 20) [findVerityFile, updVerityFile, Option.isSome]
theorem updVerityFile_same (k : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (hf : ∀ e, (fn e).ino = e.ino) : findVerityFile k (updVerityFile k fn l) = (findVerityFile k l).map fn := by
  induction l <;> first | grind [findVerityFile, updVerityFile] | grind (splits := 20) [findVerityFile, updVerityFile, Option.isSome]
theorem updVerityFile_other (k j : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findVerityFile j (updVerityFile k fn l) = findVerityFile j l := by
  induction l <;> first | grind [findVerityFile, updVerityFile] | grind (splits := 20) [findVerityFile, updVerityFile, Option.isSome]
theorem updVerityFile_memk (k : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (x : VerityFile) (hf : ∀ e, (fn e).ino = e.ino) (hn : NoDupVerityFiles l) (h : x ∈ updVerityFile k fn l) : (x ∈ l ∧ x.ino ≠ k) ∨ ∃ e, findVerityFile k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVerityFile, updVerityFile, NoDupVerityFiles, updVerityFile_mem, findVerityFile_mem] | grind (splits := 20) [findVerityFile, updVerityFile, NoDupVerityFiles, updVerityFile_mem, findVerityFile_mem, Option.isSome]
theorem updVerityFile_length (k : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) : (updVerityFile k fn l).length = l.length := by
  induction l <;> first | grind [updVerityFile] | grind (splits := 20) [updVerityFile, Option.isSome]
theorem NoDupVerityFiles_updVerityFile (k : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (hf : ∀ e, (fn e).ino = e.ino) (h : NoDupVerityFiles l) : NoDupVerityFiles (updVerityFile k fn l) := by
  induction l <;> first | grind [updVerityFile, NoDupVerityFiles, findVerityFile_mem, updVerityFile_mem] | grind (splits := 20) [updVerityFile, NoDupVerityFiles, findVerityFile_mem, updVerityFile_mem, Option.isSome]
theorem NoDupVerityFiles_append (l : List VerityFile) (a : VerityFile) (h : NoDupVerityFiles l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupVerityFiles (l ++ [a]) := by
  induction l <;> first | grind [NoDupVerityFiles] | grind (splits := 20) [NoDupVerityFiles, Option.isSome]
theorem NoDupVerityFiles_cat_ino (l m : List VerityFile) : NoDupVerityFiles (l ++ m) ↔ NoDupVerityFiles l ∧ NoDupVerityFiles m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ino ≠ y.ino := by
  induction l <;> first | grind [NoDupVerityFiles] | grind (splits := 20) [NoDupVerityFiles, Option.isSome]
theorem findVerityFile_gs (ino : Nat) (l : List VerityFile) (x : VerityFile) (h : findVerityFile ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findVerityFile] | grind (splits := 20) [findVerityFile, Option.isSome]
theorem findVerityFile_gn (ino : Nat) (l : List VerityFile) (h : findVerityFile ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findVerityFile] | grind (splits := 20) [findVerityFile, Option.isSome]
theorem countVerityState_app_add (st : VerityState) (l m : List VerityFile) : countVerityState st (l ++ m) = countVerityState st l + countVerityState st m := by
  induction l <;> first | grind [countVerityState] | grind (splits := 20) [countVerityState, Option.isSome]
theorem countVerityState_updVerityFile (st : VerityState) (k : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (e : VerityFile) (h : findVerityFile k l = some e) : countVerityState st (updVerityFile k fn l) + ((if e.state == st then 1 else 0)) = countVerityState st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findVerityFile, updVerityFile, countVerityState] | grind (splits := 20) [findVerityFile, updVerityFile, countVerityState, Option.isSome]
theorem countVerityState_findVerityFile_ge (st : VerityState) (k : Nat) (l : List VerityFile) (e : VerityFile) (h : findVerityFile k l = some e) : ((if e.state == st then 1 else 0)) ≤ countVerityState st l := by
  induction l <;> first | grind [findVerityFile, countVerityState] | grind (splits := 20) [findVerityFile, countVerityState, Option.isSome]
theorem NoDupVerityFiles_n_hh (l : List VerityFile) : (NoDupVerityFiles l) ↔ (l.map (·.ino)).Nodup := by
  induction l with
  | nil => simp [NoDupVerityFiles]
  | cons a0 t ih => simp only [NoDupVerityFiles, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupVerityFiles_ap_id (a : VerityFile) (l : List VerityFile) (h : NoDupVerityFiles l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupVerityFiles (l ++ [a]) := by
  rw [NoDupVerityFiles_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updVerityFile_ino_s_hh (ino : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (hf_fn : ∀ x, (fn x).ino = x.ino) : ((updVerityFile ino fn l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updVerityFile]
  | cons a0 t ih =>
    simp only [updVerityFile, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupVerityFiles_updVerityFile_id (ino : Nat) (fn : VerityFile → VerityFile) (l : List VerityFile) (hf_fn : ∀ x, (fn x).ino = x.ino) (h : NoDupVerityFiles l) : NoDupVerityFiles (updVerityFile ino fn l) := by
  rw [NoDupVerityFiles_n_hh] at h ⊢; exact h.sublist (updVerityFile_ino_s_hh ino fn l hf_fn)
theorem countVerityState_findVerityFile_fle (st : VerityState) (k0 : Nat) (l0 : List VerityFile) (e0 : VerityFile) (h : findVerityFile k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countVerityState st l0 := by
  induction l0 with
  | nil => simp [findVerityFile] at h
  | cons a0 t0 ih =>
    simp only [findVerityFile] at h; split at h
    · cases h; simp only [countVerityState]; omega
    · have := ih h; simp only [countVerityState]; omega
--w99

theorem step_ok (s : FsVerityState) (op : VerityOp) (h : ValidVerity s) : ValidVerity (stepVerity s op) := by
  simp only [ValidVerity] at h
  cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidVerity]); (repeat' apply And.intro) <;> first | omega | grind [ValidVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle] | ((try have q0 := countVerityState_findVerityFile_fle (h := by assumption) ..); first | omega | grind [ValidVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]) | grind (splits := 20) [ValidVerity, Option.isSome, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle, cases VerityState] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle, cases VerityState]) | ((skip) <;> grind [ValidVerity, Option.isSome, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle, cases VerityState]) | (simp_all [Option.isSome]; grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]) | grind (splits := 25) (ematch := 10) [ValidVerity, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle, cases VerityState]))
theorem run_ok (ops : List VerityOp) : ∀ s, ValidVerity s → ValidVerity (runVerity s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidVerity (initVerity ) := by
  first | (simp [ValidVerity, initVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; done) | grind [ValidVerity, initVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle] | (simp [ValidVerity, initVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; omega)
theorem reach_ok  (ops : List VerityOp) : ValidVerity (runVerity (initVerity ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runVerity (initVerity ) ops


def VK (f e : VerityFile) : Prop := e.state = VerityState.enabled ∧ e.dataBlocks = f.dataBlocks ∧ e.merkleHash = f.merkleHash ∧ e.expectedHash = f.expectedHash
theorem vmem (i : Nat) (l : List VerityFile) (e : VerityFile) (h : findVerityFile i l = some e) : e ∈ l ∧ e.ino = i := by
  induction l with
  | nil => simp [findVerityFile] at h
  | cons a t ih => simp only [findVerityFile] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem vapp (i : Nat) (l m : List VerityFile) (e : VerityFile) (h : findVerityFile i l = some e) : findVerityFile i (l ++ m) = some e := by
  induction l with
  | nil => simp [findVerityFile] at h
  | cons a t ih => simp only [findVerityFile] at h; simp only [List.cons_append, findVerityFile]; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem vup (i j : Nat) (g : VerityFile → VerityFile) (hg : ∀ x, (g x).ino = x.ino) (l : List VerityFile) (f e : VerityFile) (h : findVerityFile i l = some e) (hk : VK f e) (hc : i = j → VK f (g e)) : ∃ e', findVerityFile i (updVerityFile j g l) = some e' ∧ VK f e' := by
  induction l with
  | nil => simp [findVerityFile] at h
  | cons a t ih =>
    simp only [findVerityFile] at h; simp only [updVerityFile]; split at h
    · rename_i c; cases h; split
      · rename_i d; simp at c d; exact ⟨g e, by simp [findVerityFile, hg, c], hc (by omega)⟩
      · exact ⟨e, by simp only [findVerityFile]; rw [if_pos c], hk⟩
    · rename_i c; split
      · refine ⟨e, ?_, hk⟩; simp only [findVerityFile, hg]; rw [if_neg c]; exact h
      · simp only [findVerityFile]; rw [if_neg c]; exact ih h
theorem vst (s : FsVerityState) (op : VerityOp) (hv : ValidVerity s) (k : Nat) (f : VerityFile) (h : ∃ e, findVerityFile k s.files = some e ∧ VK f e) : ∃ e, findVerityFile k (stepVerity s op).files = some e ∧ VK f e := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h; have hm := vmem _ _ _ h
  cases op <;> simp only [stepVerity] <;> (repeat' split) <;> first
    | exact h0
    | (refine vup _ _ _ ?_ _ _ _ h hk ?_
       · intro x; rfl
       · intro q; first | exact hk | grind [VK])
    | exact ⟨e, vapp _ _ _ _ h, hk⟩
    | (refine ⟨e, ?_, hk⟩; simp only [findVerityFile]; split
       · rename_i c; simp at c; first | grind | (have := hv.2.1 e hm.1; omega)
       · exact h)
theorem vrn (ops : List VerityOp) (k : Nat) (f : VerityFile) : ∀ s, ValidVerity s → (∃ e, findVerityFile k s.files = some e ∧ VK f e) → ∃ e, findVerityFile k (runVerity s ops).files = some e ∧ VK f e := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o t ih => intro s hv h; exact ih _ (step_ok _ _ hv) (vst _ _ hv _ _ h)
--nohint vup
--nohint vst
--nohint vrn
--nohint vapp
--nohint vmem


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVerity, initVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; done) | grind [ValidVerity, initVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle] | (simp [ValidVerity, initVerity, findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; omega))
  · (simp_all [findVerityFile, updVerityFile, countVerityState, initVerity, stepVerity, runVerity, NoDupVerityFiles, ValidVerity, verityWitnessTrace, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; done)
  · (simp_all [findVerityFile, updVerityFile, countVerityState, initVerity, stepVerity, runVerity, NoDupVerityFiles, ValidVerity, verityWitnessTrace, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; done)
  · (simp_all [findVerityFile, updVerityFile, countVerityState, initVerity, stepVerity, runVerity, NoDupVerityFiles, ValidVerity, verityWitnessTrace, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; done)
  · (simp_all [findVerityFile, updVerityFile, countVerityState, initVerity, stepVerity, runVerity, NoDupVerityFiles, ValidVerity, verityWitnessTrace, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; done)
  · (simp_all [findVerityFile, updVerityFile, countVerityState, initVerity, stepVerity, runVerity, NoDupVerityFiles, ValidVerity, verityWitnessTrace, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]; done)
  · rename_i s ops k f hv h h1
    exact vrn ops k f s hv ⟨f, h, h1, rfl, rfl, rfl⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerityFile, updVerityFile, countVerityState, NoDupVerityFiles, findVerityFile_mem, findVerityFile_none, findVerityFile_isNone, findVerityFile_uniq, updVerityFile_mem, updVerityFile_same, updVerityFile_other, updVerityFile_memk, updVerityFile_length, NoDupVerityFiles_updVerityFile, NoDupVerityFiles_append, NoDupVerityFiles_cat_ino, findVerityFile_gs, findVerityFile_gn, countVerityState_app_add, countVerityState_updVerityFile, countVerityState_findVerityFile_ge, NoDupVerityFiles_ap_id, NoDupVerityFiles_updVerityFile_id, countVerityState_findVerityFile_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
