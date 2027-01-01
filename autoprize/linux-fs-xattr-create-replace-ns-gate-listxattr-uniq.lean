/-
  AutoPrize (autoprize.org), problem linux-fs-xattr-create-replace-ns-gate-listxattr-uniq
  Accepted 2026-12-31, proof id 59957, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem remXattr_mem (k : XattrKey) (l : List XattrEntry) (x : XattrEntry) (h : x ∈ remXattr k l) : x ∈ l := by
  induction l <;> first | grind [remXattr] | grind (splits := 20) [remXattr, Option.isSome]
theorem NoDupXattrEntries_remXattr (k : XattrKey) (l : List XattrEntry) (h : NoDupXattrEntries l) : NoDupXattrEntries (remXattr k l) := by
  induction l <;> first | grind [remXattr, NoDupXattrEntries, remXattr_mem] | grind (splits := 20) [remXattr, NoDupXattrEntries, remXattr_mem, Option.isSome]
theorem remXattr_ne (k : XattrKey) (l : List XattrEntry) (x : XattrEntry) (hn : NoDupXattrEntries l) (h : x ∈ remXattr k l) : x.key ≠ k := by
  induction l <;> first | grind [remXattr, NoDupXattrEntries, remXattr_mem] | grind (splits := 20) [remXattr, NoDupXattrEntries, remXattr_mem, Option.isSome]
theorem NoDupXattrEntries_append (l : List XattrEntry) (a : XattrEntry) (h : NoDupXattrEntries l) (h2 : ∀ x ∈ l, x.key ≠ a.key) : NoDupXattrEntries (l ++ [a]) := by
  induction l <;> first | grind [NoDupXattrEntries] | grind (splits := 20) [NoDupXattrEntries, Option.isSome]
theorem updXattr_len_le (k : XattrKey) (val : Nat) (l : List XattrEntry) : (updXattr k val l).length ≤ l.length := by
  induction l <;> first | grind [updXattr] | grind (splits := 20) [updXattr, Option.isSome]
theorem updXattr_len_eq (k : XattrKey) (val : Nat) (l : List XattrEntry) : (updXattr k val l).length = l.length := by
  induction l <;> first | grind [updXattr] | grind (splits := 20) [updXattr, Option.isSome]
theorem updXattr_key (k : XattrKey) (val : Nat) (l : List XattrEntry) (x : XattrEntry) (h : x ∈ updXattr k val l) : ∃ y ∈ l, y.key = x.key := by
  induction l <;> first | grind [updXattr] | grind (splits := 20) [updXattr, Option.isSome]
theorem NoDupXattrEntries_updXattr_p (k : XattrKey) (val : Nat) (l : List XattrEntry) (h : NoDupXattrEntries l) : NoDupXattrEntries (updXattr k val l) := by
  induction l <;> first | grind [updXattr, NoDupXattrEntries, updXattr_key] | grind (splits := 20) [updXattr, NoDupXattrEntries, updXattr_key, Option.isSome]
theorem NoDupXattrEntries_cat_key (l m : List XattrEntry) : NoDupXattrEntries (l ++ m) ↔ NoDupXattrEntries l ∧ NoDupXattrEntries m ∧ ∀ x ∈ l, ∀ y ∈ m, x.key ≠ y.key := by
  induction l <;> first | grind [NoDupXattrEntries] | grind (splits := 20) [NoDupXattrEntries, Option.isSome]
theorem remXattr_gm (k : XattrKey) (l : List XattrEntry) (x : XattrEntry) (h : x ∈ remXattr k l) : x ∈ l := by
  induction l <;> first | grind [remXattr] | grind (splits := 20) [remXattr, Option.isSome]
theorem remXattr_gi (k : XattrKey) (l : List XattrEntry) (x : XattrEntry) : x ∈ remXattr k l ↔ x ∈ l ∧ ¬(x.key == k) := by
  induction l <;> first | grind [remXattr] | grind (splits := 20) [remXattr, Option.isSome]
theorem remXattr_idn (k : XattrKey) (l : List XattrEntry) (h : ∀ e ∈ l, e.key ≠ k) : remXattr k l = l := by
  induction l <;> first | grind [remXattr] | grind (splits := 20) [remXattr, Option.isSome]
theorem NoDupXattrEntries_n_hh (l : List XattrEntry) : (NoDupXattrEntries l) ↔ (l.map (·.key)).Nodup := by
  induction l with
  | nil => simp [NoDupXattrEntries]
  | cons a0 t ih => simp only [NoDupXattrEntries, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupXattrEntries_ap_id (a : XattrEntry) (l : List XattrEntry) (h : NoDupXattrEntries l) (h2 : ∀ x ∈ l, x.key ≠ a.key) : NoDupXattrEntries (l ++ [a]) := by
  rw [NoDupXattrEntries_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updXattr_key_s_hh (k : XattrKey) (val : Nat) (l : List XattrEntry) : ((updXattr k val l).map (·.key)).Sublist (l.map (·.key)) := by
  induction l with
  | nil => simp [updXattr]
  | cons a0 t ih =>
    simp only [updXattr, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupXattrEntries_updXattr_id (k : XattrKey) (val : Nat) (l : List XattrEntry) (h : NoDupXattrEntries l) : NoDupXattrEntries (updXattr k val l) := by
  rw [NoDupXattrEntries_n_hh] at h ⊢; exact h.sublist (updXattr_key_s_hh k val l)
theorem remXattr_key_s_hh (k : XattrKey) (l : List XattrEntry) : ((remXattr k l).map (·.key)).Sublist (l.map (·.key)) := by
  induction l with
  | nil => simp [remXattr]
  | cons a0 t ih =>
    simp only [remXattr, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupXattrEntries_remXattr_id (k : XattrKey) (l : List XattrEntry) (h : NoDupXattrEntries l) : NoDupXattrEntries (remXattr k l) := by
  rw [NoDupXattrEntries_n_hh] at h ⊢; exact h.sublist (remXattr_key_s_hh k l)
theorem fn (k : XattrKey) (l : List XattrEntry) (h : findXattr k l = none) (e : XattrEntry) (he : e ∈ l) : e.key ≠ k := by
  induction l with
  | nil => simp at he
  | cons a t ih => simp only [findXattr] at h; split at h <;> grind
theorem fuz (k : XattrKey) (v : Nat) (l : List XattrEntry) (h : (findXattr k l).isSome = true) : findXattr k (updXattr k v l) = some v := by
  induction l with
  | nil => simp [findXattr] at h
  | cons a t ih => simp only [findXattr] at h; simp only [updXattr]; split at h
                   · rename_i c; rw [if_pos c]; simp only [findXattr]; rw [if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findXattr]; rw [if_neg c]; exact ih h
theorem lmz (c : Cred) (k : XattrKey) (l : List XattrEntry) (h : k ∈ listxattr c l) : (∃ e ∈ l, e.key = k) ∧ (k.ns = .trusted → c.capSysAdmin = true) := by
  induction l with
  | nil => simp [listxattr] at h
  | cons a t ih => simp only [listxattr] at h; split at h
                   · obtain ⟨⟨e, e1, e2⟩, b⟩ := ih h; exact ⟨⟨e, by simp [e1], e2⟩, b⟩
                   · rename_i z; rcases List.mem_cons.1 h with g | g
                     · refine ⟨⟨a, by simp, g.symm⟩, fun q => ?_⟩; rw [g] at q; simpa [q] using z
                     · obtain ⟨⟨e, e1, e2⟩, b⟩ := ih g; exact ⟨⟨e, by simp [e1], e2⟩, b⟩
theorem lnz (c : Cred) (l : List XattrEntry) (h : NoDupXattrEntries l) : NoDupKeys (listxattr c l) := by
  induction l with
  | nil => trivial
  | cons a t ih => simp only [listxattr]; split
                   · exact ih h.2
                   · exact ⟨fun x hx e => by obtain ⟨⟨y, y1, y2⟩, _⟩ := lmz c x t hx; exact h.1 y y1 (e.trans y2.symm), ih h.2⟩
theorem fsz (l : List XattrEntry) (e : XattrEntry) (h : e ∈ l) : (findXattr e.key l).isSome = true := by
  cases q : findXattr e.key l with
  | some _ => rfl
  | none => exact absurd rfl (fn _ _ q e h)
--nohint fuz
--nohint lmz
--nohint lnz
--nohint fsz

theorem step_ok (s : XattrState) (op : XattrOp) (h : ValidXattr s) : ValidXattr (stepXattr s op) := by
  simp only [ValidXattr] at h
  cases op <;> (try simp only [stepXattr]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidXattr]); (repeat' apply And.intro) <;> first | omega | grind [ValidXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn] | grind (splits := 20) [ValidXattr, Option.isSome, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn, cases XattrNs, cases XattrFlag, cases XattrErr] | (simp_all; done) | ((cases hq0 : s.lastErr) <;> simp_all [Option.isSome] <;> grind [ValidXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn, cases XattrNs, cases XattrFlag, cases XattrErr]) | ((cases hq0 : s.lastErr) <;> grind [ValidXattr, Option.isSome, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn, cases XattrNs, cases XattrFlag, cases XattrErr]) | (simp_all [Option.isSome]; grind [nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]) | grind (splits := 25) (ematch := 10) [ValidXattr, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn, cases XattrNs, cases XattrFlag, cases XattrErr]))
theorem run_ok (ops : List XattrOp) : ∀ s, ValidXattr s → ValidXattr (runXattr s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (isRegOrDir : Bool) : ValidXattr (initXattr isRegOrDir) := by
  first | (simp [ValidXattr, initXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done) | grind [ValidXattr, initXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn] | (simp [ValidXattr, initXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; omega)
theorem reach_ok (isRegOrDir : Bool) (ops : List XattrOp) : ValidXattr (runXattr (initXattr isRegOrDir) ops) := run_ok ops _ (init_ok isRegOrDir)
grind_pattern reach_ok => runXattr (initXattr isRegOrDir) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidXattr, initXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done) | grind [ValidXattr, initXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn] | (simp [ValidXattr, initXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; omega))
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · rename_i s c k v h h1 h2
    have h3 := h2
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
    simp only [stepXattr, h1, hw]; rw [if_neg (by decide)]
    exact fuz k v _ h3
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · grind [ValidXattr, stepXattr, nsAllowed, findXattr, updXattr, remXattr, listxattr, NoDupXattrEntries, NoDupKeys, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · (simp_all [nsAllowed, findXattr, updXattr, remXattr, listxattr, initXattr, stepXattr, runXattr, NoDupXattrEntries, NoDupKeys, ValidXattr, xattrWitnessTrace, remXattr_mem, NoDupXattrEntries_remXattr, remXattr_ne, NoDupXattrEntries_append, updXattr_len_le, updXattr_len_eq, updXattr_key, NoDupXattrEntries_updXattr_p, NoDupXattrEntries_cat_key, remXattr_gm, remXattr_gi, remXattr_idn, NoDupXattrEntries_ap_id, NoDupXattrEntries_updXattr_id, NoDupXattrEntries_remXattr_id, fn]; done)
  · rename_i s c h
    exact lnz c _ h.1
  · rename_i s c h h1 k h2 h3
    have := (lmz c k _ h2).2 h3; rw [h1] at this; cases this
  · rename_i s c h k h1
    obtain ⟨⟨e, a, b⟩, _⟩ := lmz c k _ h1
    rw [← b]; exact fsz _ e a
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
