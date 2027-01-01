/-
  AutoPrize (autoprize.org), problem linux-security-keys-instantiate-revoke-fsm
  Accepted 2026-12-31, proof id 59759, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKey_mem (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : e ∈ l ∧ e.keyId = k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_none (k : Nat) (l : List KeyObj) (h : findKey k l = none) : ∀ e ∈ l, e.keyId ≠ k := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_isNone (k : Nat) (l : List KeyObj) (h : (findKey k l).isSome = false) : findKey k l = none := by
  induction l <;> first | grind [findKey, Option.isSome] | grind (splits := 20) [findKey, Option.isSome, Option.isSome]
theorem findKey_uniq (l : List KeyObj) (e : KeyObj) (hn : NoDupKeyId l) (h : e ∈ l) : findKey e.keyId l = some e := by
  induction l <;> first | grind [findKey, NoDupKeyId] | grind (splits := 20) [findKey, NoDupKeyId, Option.isSome]
theorem updateKey_mem (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (x : KeyObj) (h : x ∈ updateKey k fn l) : x ∈ l ∨ ∃ e, findKey k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem updateKey_same (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) : findKey k (updateKey k fn l) = (findKey k l).map fn := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem updateKey_other (k j : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (h : j ≠ k) : findKey j (updateKey k fn l) = findKey j l := by
  induction l <;> first | grind [findKey, updateKey] | grind (splits := 20) [findKey, updateKey, Option.isSome]
theorem updateKey_memk (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (x : KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (hn : NoDupKeyId l) (h : x ∈ updateKey k fn l) : (x ∈ l ∧ x.keyId ≠ k) ∨ ∃ e, findKey k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKey, updateKey, NoDupKeyId, updateKey_mem, findKey_mem] | grind (splits := 20) [findKey, updateKey, NoDupKeyId, updateKey_mem, findKey_mem, Option.isSome]
theorem updateKey_length (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) : (updateKey k fn l).length = l.length := by
  induction l <;> first | grind [updateKey] | grind (splits := 20) [updateKey, Option.isSome]
theorem NoDupKeyId_updateKey (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (hf : ∀ e, (fn e).keyId = e.keyId) (h : NoDupKeyId l) : NoDupKeyId (updateKey k fn l) := by
  induction l <;> first | grind [updateKey, NoDupKeyId, findKey_mem, updateKey_mem] | grind (splits := 20) [updateKey, NoDupKeyId, findKey_mem, updateKey_mem, Option.isSome]
theorem NoDupKeyId_append (l : List KeyObj) (a : KeyObj) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem NoDupKeyId_cat_keyId (l m : List KeyObj) : NoDupKeyId (l ++ m) ↔ NoDupKeyId l ∧ NoDupKeyId m ∧ ∀ x ∈ l, ∀ y ∈ m, x.keyId ≠ y.keyId := by
  induction l <;> first | grind [NoDupKeyId] | grind (splits := 20) [NoDupKeyId, Option.isSome]
theorem findKey_gs (keyId : Nat) (l : List KeyObj) (x : KeyObj) (h : findKey keyId l = some x) : x ∈ l ∧ (x.keyId == keyId) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem findKey_gn (keyId : Nat) (l : List KeyObj) (h : findKey keyId l = none) : ∀ x ∈ l, ¬(x.keyId == keyId) := by
  induction l <;> first | grind [findKey] | grind (splits := 20) [findKey, Option.isSome]
theorem countPhase_app_add (ph : KeyPhase) (l m : List KeyObj) : countPhase ph (l ++ m) = countPhase ph l + countPhase ph m := by
  induction l <;> first | grind [countPhase] | grind (splits := 20) [countPhase, Option.isSome]
theorem countPhase_updateKey (ph : KeyPhase) (k : Nat) (fn : KeyObj → KeyObj) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : countPhase ph (updateKey k fn l) + ((if e.phase == ph then 1 else 0)) = countPhase ph l + ((if (fn e).phase == ph then 1 else 0)) := by
  induction l <;> first | grind [findKey, updateKey, countPhase] | grind (splits := 20) [findKey, updateKey, countPhase, Option.isSome]
theorem countPhase_findKey_ge (ph : KeyPhase) (k : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey k l = some e) : ((if e.phase == ph then 1 else 0)) ≤ countPhase ph l := by
  induction l <;> first | grind [findKey, countPhase] | grind (splits := 20) [findKey, countPhase, Option.isSome]
theorem NoDupKeyId_n_hh (l : List KeyObj) : (NoDupKeyId l) ↔ (l.map (·.keyId)).Nodup := by
  induction l with
  | nil => simp [NoDupKeyId]
  | cons a0 t ih => simp only [NoDupKeyId, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupKeyId_ap_id (a : KeyObj) (l : List KeyObj) (h : NoDupKeyId l) (h2 : ∀ x ∈ l, x.keyId ≠ a.keyId) : NoDupKeyId (l ++ [a]) := by
  rw [NoDupKeyId_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updateKey_keyId_s_hh (keyId : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (hf_f : ∀ x, (f x).keyId = x.keyId) : ((updateKey keyId f l).map (·.keyId)).Sublist (l.map (·.keyId)) := by
  induction l with
  | nil => simp [updateKey]
  | cons a0 t ih =>
    simp only [updateKey, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupKeyId_updateKey_id (keyId : Nat) (f : KeyObj → KeyObj) (l : List KeyObj) (hf_f : ∀ x, (f x).keyId = x.keyId) (h : NoDupKeyId l) : NoDupKeyId (updateKey keyId f l) := by
  rw [NoDupKeyId_n_hh] at h ⊢; exact h.sublist (updateKey_keyId_s_hh keyId f l hf_f)
theorem countPhase_findKey_fle (ph : KeyPhase) (k0 : Nat) (l0 : List KeyObj) (e0 : KeyObj) (h : findKey k0 l0 = some e0) : (if e0.phase == ph then 1 else 0) ≤ countPhase ph l0 := by
  induction l0 with
  | nil => simp [findKey] at h
  | cons a0 t0 ih =>
    simp only [findKey] at h; split at h
    · cases h; simp only [countPhase]; omega
    · have := ih h; simp only [countPhase]; omega
--w99

theorem step_ok (s : KeyringState) (op : KeyOp) (h : ValidKeyring s) : ValidKeyring (stepKeyring s op) := by
  simp only [ValidKeyring] at h
  cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidKeyring]); (repeat' apply And.intro) <;> first | omega | grind [ValidKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle] | ((try have q0 := countPhase_findKey_fle (h := by assumption) ..); first | omega | grind [ValidKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]) | grind (splits := 20) [ValidKeyring, Option.isSome, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle, cases KeyPhase] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle, cases KeyPhase]) | ((skip) <;> grind [ValidKeyring, Option.isSome, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle, cases KeyPhase]) | (simp_all [Option.isSome]; grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]) | grind (splits := 25) (ematch := 10) [ValidKeyring, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle, cases KeyPhase]))
theorem run_ok (ops : List KeyOp) : ∀ s, ValidKeyring s → ValidKeyring (runKeyring s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxKeys : Nat) : ValidKeyring (initKeyring maxKeys) := by
  first | (simp [ValidKeyring, initKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done) | grind [ValidKeyring, initKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle] | (simp [ValidKeyring, initKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; omega)
theorem reach_ok (maxKeys : Nat) (ops : List KeyOp) : ValidKeyring (runKeyring (initKeyring maxKeys) ops) := run_ok ops _ (init_ok maxKeys)
grind_pattern reach_ok => runKeyring (initKeyring maxKeys) ops


def VK (f e : KeyObj) : Prop := e.phase = KeyPhase.invalidated ∧ f = f
theorem vmem (i : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey i l = some e) : e ∈ l ∧ e.keyId = i := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [findKey] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem vapp (i : Nat) (l m : List KeyObj) (e : KeyObj) (h : findKey i l = some e) : findKey i (l ++ m) = some e := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [findKey] at h; simp only [List.cons_append, findKey]; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem vup (i j : Nat) (g : KeyObj → KeyObj) (hg : ∀ x, (g x).keyId = x.keyId) (l : List KeyObj) (f e : KeyObj) (h : findKey i l = some e) (hk : VK f e) (hc : i = j → VK f (g e)) : ∃ e', findKey i (updateKey j g l) = some e' ∧ VK f e' := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih =>
    simp only [findKey] at h; simp only [updateKey]; split at h
    · rename_i c; cases h; split
      · rename_i d; simp at c d; exact ⟨g e, by simp [findKey, hg, c], hc (by omega)⟩
      · exact ⟨e, by simp only [findKey]; rw [if_pos c], hk⟩
    · rename_i c; split
      · refine ⟨e, ?_, hk⟩; simp only [findKey, hg]; rw [if_neg c]; exact h
      · simp only [findKey]; rw [if_neg c]; exact ih h
theorem vst (s : KeyringState) (op : KeyOp) (hv : ValidKeyring s) (k : Nat) (f : KeyObj) (h : ∃ e, findKey k s.keys = some e ∧ VK f e) : ∃ e, findKey k (stepKeyring s op).keys = some e ∧ VK f e := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h; have hm := vmem _ _ _ h
  cases op <;> simp only [stepKeyring] <;> (repeat' split) <;> first
    | exact h0
    | (refine vup _ _ _ ?_ _ _ _ h hk ?_
       · intro x; rfl
       · intro q; first | exact hk | grind [VK])
    | exact ⟨e, vapp _ _ _ _ h, hk⟩
    | (refine ⟨e, ?_, hk⟩; simp only [findKey]; split
       · rename_i c; simp at c; first | grind | (have := hv.2.1 e hm.1; omega)
       · exact h)
theorem vrn (ops : List KeyOp) (k : Nat) (f : KeyObj) : ∀ s, ValidKeyring s → (∃ e, findKey k s.keys = some e ∧ VK f e) → ∃ e, findKey k (runKeyring s ops).keys = some e ∧ VK f e := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o t ih => intro s hv h; exact ih _ (step_ok _ _ hv) (vst _ _ hv _ _ h)
--nohint vup
--nohint vst
--nohint vrn
--nohint vapp
--nohint vmem

def VKb (f e : KeyObj) : Prop := (e.phase = KeyPhase.revoked ∨ e.phase = KeyPhase.invalidated) ∧ f = f
theorem vmemb (i : Nat) (l : List KeyObj) (e : KeyObj) (h : findKey i l = some e) : e ∈ l ∧ e.keyId = i := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [findKey] at h; split at h
                   · rename_i c; simp at c; cases h; exact ⟨by simp, c⟩
                   · have := ih h; exact ⟨by simp [this.1], this.2⟩
theorem vappb (i : Nat) (l m : List KeyObj) (e : KeyObj) (h : findKey i l = some e) : findKey i (l ++ m) = some e := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih => simp only [findKey] at h; simp only [List.cons_append, findKey]; split at h
                   · rename_i c; rw [if_pos c]; exact h
                   · rename_i c; rw [if_neg c]; exact ih h
theorem vupb (i j : Nat) (g : KeyObj → KeyObj) (hg : ∀ x, (g x).keyId = x.keyId) (l : List KeyObj) (f e : KeyObj) (h : findKey i l = some e) (hk : VKb f e) (hc : i = j → VKb f (g e)) : ∃ e', findKey i (updateKey j g l) = some e' ∧ VKb f e' := by
  induction l with
  | nil => simp [findKey] at h
  | cons a t ih =>
    simp only [findKey] at h; simp only [updateKey]; split at h
    · rename_i c; cases h; split
      · rename_i d; simp at c d; exact ⟨g e, by simp [findKey, hg, c], hc (by omega)⟩
      · exact ⟨e, by simp only [findKey]; rw [if_pos c], hk⟩
    · rename_i c; split
      · refine ⟨e, ?_, hk⟩; simp only [findKey, hg]; rw [if_neg c]; exact h
      · simp only [findKey]; rw [if_neg c]; exact ih h
theorem vstb (s : KeyringState) (op : KeyOp) (hv : ValidKeyring s) (k : Nat) (f : KeyObj) (h : ∃ e, findKey k s.keys = some e ∧ VKb f e) : ∃ e, findKey k (stepKeyring s op).keys = some e ∧ VKb f e := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h; have hm := vmemb _ _ _ h
  cases op <;> simp only [stepKeyring] <;> (repeat' split) <;> first
    | exact h0
    | (refine vupb _ _ _ ?_ _ _ _ h hk ?_
       · intro x; rfl
       · intro q; first | exact hk | grind [VKb])
    | exact ⟨e, vappb _ _ _ _ h, hk⟩
    | (refine ⟨e, ?_, hk⟩; simp only [findKey]; split
       · rename_i c; simp at c; first | grind | (have := hv.2.1 e hm.1; omega)
       · exact h)
theorem vrnb (ops : List KeyOp) (k : Nat) (f : KeyObj) : ∀ s, ValidKeyring s → (∃ e, findKey k s.keys = some e ∧ VKb f e) → ∃ e, findKey k (runKeyring s ops).keys = some e ∧ VKb f e := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o t ih => intro s hv h; exact ih _ (step_ok _ _ hv) (vstb _ _ hv _ _ h)
--nohint vupb
--nohint vstb
--nohint vrnb
--nohint vappb
--nohint vmemb


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidKeyring, initKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done) | grind [ValidKeyring, initKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle] | (simp [ValidKeyring, initKeyring, findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepKeyring]) <;> (repeat' split) <;> first | rfl | grind [findKey, updateKey, countPhase, NoDupKeyId, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]))
  · (simp_all [findKey, updateKey, countPhase, NoDupKeyId, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done)
  · (simp_all [findKey, updateKey, countPhase, NoDupKeyId, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done)
  · (simp_all [findKey, updateKey, countPhase, NoDupKeyId, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done)
  · (simp_all [findKey, updateKey, countPhase, NoDupKeyId, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done)
  · rename_i s ops k f hv h h1
    obtain ⟨e, p, q, _⟩ := vrn ops k f s hv ⟨f, h, h1, rfl⟩
    exact ⟨e, p, q⟩
  · rename_i s ops k f hv h h1
    obtain ⟨e, p, q, _⟩ := vrnb ops k f s hv ⟨f, h, Or.inl h1, rfl⟩
    exact ⟨e, p, q⟩
  · (simp_all [findKey, updateKey, countPhase, NoDupKeyId, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done)
  · (simp_all [findKey, updateKey, countPhase, NoDupKeyId, initKeyring, stepKeyring, runKeyring, ValidKeyring, keyringWitnessTrace, findKey_mem, findKey_none, findKey_isNone, findKey_uniq, updateKey_mem, updateKey_same, updateKey_other, updateKey_memk, updateKey_length, NoDupKeyId_updateKey, NoDupKeyId_append, NoDupKeyId_cat_keyId, findKey_gs, findKey_gn, countPhase_app_add, countPhase_updateKey, countPhase_findKey_ge, NoDupKeyId_ap_id, NoDupKeyId_updateKey_id, countPhase_findKey_fle]; done)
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
