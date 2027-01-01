/-
  AutoPrize (autoprize.org), problem linux-mm-mseal-vma-irreversible-prot-unmap-remap-safety
  Accepted 2026-12-31, proof id 60055, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVma_mem (k : Nat) (l : List MsealVma) (e : MsealVma) (h : findVma k l = some e) : e ∈ l ∧ e.vid = k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_none (k : Nat) (l : List MsealVma) (h : findVma k l = none) : ∀ e ∈ l, e.vid ≠ k := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_isNone (k : Nat) (l : List MsealVma) (h : (findVma k l).isSome = false) : findVma k l = none := by
  induction l <;> first | grind [findVma, Option.isSome] | grind (splits := 20) [findVma, Option.isSome, Option.isSome]
theorem findVma_uniq (l : List MsealVma) (e : MsealVma) (hn : NoDupVids l) (h : e ∈ l) : findVma e.vid l = some e := by
  induction l <;> first | grind [findVma, NoDupVids] | grind (splits := 20) [findVma, NoDupVids, Option.isSome]
theorem updVma_mem (k : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (x : MsealVma) (h : x ∈ updVma k fn l) : x ∈ l ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_same (k : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (hf : ∀ e, (fn e).vid = e.vid) : findVma k (updVma k fn l) = (findVma k l).map fn := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_other (k j : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (hf : ∀ e, (fn e).vid = e.vid) (h : j ≠ k) : findVma j (updVma k fn l) = findVma j l := by
  induction l <;> first | grind [findVma, updVma] | grind (splits := 20) [findVma, updVma, Option.isSome]
theorem updVma_memk (k : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (x : MsealVma) (hf : ∀ e, (fn e).vid = e.vid) (hn : NoDupVids l) (h : x ∈ updVma k fn l) : (x ∈ l ∧ x.vid ≠ k) ∨ ∃ e, findVma k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVma, updVma, NoDupVids, updVma_mem, findVma_mem] | grind (splits := 20) [findVma, updVma, NoDupVids, updVma_mem, findVma_mem, Option.isSome]
theorem countPresent_updVma (k : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (e : MsealVma) (h : findVma k l = some e) : countPresent (updVma k fn l) + ((if e.present then 1 else 0)) = countPresent l + ((if (fn e).present then 1 else 0)) := by
  induction l <;> first | grind [findVma, updVma, countPresent] | grind (splits := 20) [findVma, updVma, countPresent, Option.isSome]
theorem countSealed_updVma (k : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (e : MsealVma) (h : findVma k l = some e) : countSealed (updVma k fn l) + ((if e.sealed then 1 else 0)) = countSealed l + ((if (fn e).sealed then 1 else 0)) := by
  induction l <;> first | grind [findVma, updVma, countSealed] | grind (splits := 20) [findVma, updVma, countSealed, Option.isSome]
theorem countPresent_findVma_le (k : Nat) (l : List MsealVma) (e : MsealVma) (h : findVma k l = some e) : ((if e.present then 1 else 0)) ≤ countPresent l := by
  induction l <;> first | grind [findVma, countPresent] | grind (splits := 20) [findVma, countPresent, Option.isSome]
theorem countSealed_findVma_le (k : Nat) (l : List MsealVma) (e : MsealVma) (h : findVma k l = some e) : ((if e.sealed then 1 else 0)) ≤ countSealed l := by
  induction l <;> first | grind [findVma, countSealed] | grind (splits := 20) [findVma, countSealed, Option.isSome]
theorem updVma_length (k : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) : (updVma k fn l).length = l.length := by
  induction l <;> first | grind [updVma] | grind (splits := 20) [updVma, Option.isSome]
theorem NoDupVids_updVma (k : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (hf : ∀ e, (fn e).vid = e.vid) (h : NoDupVids l) : NoDupVids (updVma k fn l) := by
  induction l <;> first | grind [updVma, NoDupVids, findVma_mem, updVma_mem] | grind (splits := 20) [updVma, NoDupVids, findVma_mem, updVma_mem, Option.isSome]
theorem countPresent_append (l m : List MsealVma) : countPresent (l ++ m) = countPresent l + countPresent m := by
  induction l <;> first | grind [countPresent] | grind (splits := 20) [countPresent, Option.isSome]
theorem countSealed_append (l m : List MsealVma) : countSealed (l ++ m) = countSealed l + countSealed m := by
  induction l <;> first | grind [countSealed] | grind (splits := 20) [countSealed, Option.isSome]
theorem NoDupVids_append (l : List MsealVma) (a : MsealVma) (h : NoDupVids l) (h2 : ∀ x ∈ l, x.vid ≠ a.vid) : NoDupVids (l ++ [a]) := by
  induction l <;> first | grind [NoDupVids] | grind (splits := 20) [NoDupVids, Option.isSome]
theorem NoDupVids_cat_vid (l m : List MsealVma) : NoDupVids (l ++ m) ↔ NoDupVids l ∧ NoDupVids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.vid ≠ y.vid := by
  induction l <;> first | grind [NoDupVids] | grind (splits := 20) [NoDupVids, Option.isSome]
theorem findVma_gs (vid : Nat) (l : List MsealVma) (x : MsealVma) (h : findVma vid l = some x) : x ∈ l ∧ (x.vid == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem findVma_gn (vid : Nat) (l : List MsealVma) (h : findVma vid l = none) : ∀ x ∈ l, ¬(x.vid == vid) := by
  induction l <;> first | grind [findVma] | grind (splits := 20) [findVma, Option.isSome]
theorem countPresent_app_add  (l m : List MsealVma) : countPresent  (l ++ m) = countPresent  l + countPresent  m := by
  induction l <;> first | grind [countPresent] | grind (splits := 20) [countPresent, Option.isSome]
theorem countSealed_app_add  (l m : List MsealVma) : countSealed  (l ++ m) = countSealed  l + countSealed  m := by
  induction l <;> first | grind [countSealed] | grind (splits := 20) [countSealed, Option.isSome]
theorem NoDupVids_n_hh (l : List MsealVma) : (NoDupVids l) ↔ (l.map (·.vid)).Nodup := by
  induction l with
  | nil => simp [NoDupVids]
  | cons a0 t ih => simp only [NoDupVids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupVids_ap_id (a : MsealVma) (l : List MsealVma) (h : NoDupVids l) (h2 : ∀ x ∈ l, x.vid ≠ a.vid) : NoDupVids (l ++ [a]) := by
  rw [NoDupVids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updVma_vid_s_hh (vid : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (hf_fn : ∀ x, (fn x).vid = x.vid) : ((updVma vid fn l).map (·.vid)).Sublist (l.map (·.vid)) := by
  induction l with
  | nil => simp [updVma]
  | cons a0 t ih =>
    simp only [updVma, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupVids_updVma_id (vid : Nat) (fn : MsealVma → MsealVma) (l : List MsealVma) (hf_fn : ∀ x, (fn x).vid = x.vid) (h : NoDupVids l) : NoDupVids (updVma vid fn l) := by
  rw [NoDupVids_n_hh] at h ⊢; exact h.sublist (updVma_vid_s_hh vid fn l hf_fn)
theorem countPresent_findVma_fle  (k0 : Nat) (l0 : List MsealVma) (e0 : MsealVma) (h : findVma k0 l0 = some e0) : (if e0.present then 1 else 0) ≤ countPresent l0 := by
  induction l0 with
  | nil => simp [findVma] at h
  | cons a0 t0 ih =>
    simp only [findVma] at h; split at h
    · cases h; simp only [countPresent]; omega
    · have := ih h; simp only [countPresent]; omega
theorem countSealed_findVma_fle  (k0 : Nat) (l0 : List MsealVma) (e0 : MsealVma) (h : findVma k0 l0 = some e0) : (if e0.sealed then 1 else 0) ≤ countSealed l0 := by
  induction l0 with
  | nil => simp [findVma] at h
  | cons a0 t0 ih =>
    simp only [findVma] at h; split at h
    · cases h; simp only [countSealed]; omega
    · have := ih h; simp only [countSealed]; omega
theorem cle (l : List MsealVma) (h : ∀ v ∈ l, v.sealed = true → v.present = true) : countSealed l ≤ countPresent l := by
  induction l <;> grind [countSealed, countPresent]
theorem clt (l : List MsealVma) (v : MsealVma) (h : ∀ v, v ∈ l → v.sealed = true → v.present = true ∧ v.prot = v.sealedAtProt) (hm : v ∈ l) (h1 : v.present = true) (h2 : v.sealed = false) : countSealed l < countPresent l := by
  induction l with
  | nil => simp at hm
  | cons a t ih =>
    have c := cle t (fun x hx hs => (h x (List.mem_cons_of_mem _ hx) hs).1)
    have q := h a (by simp)
    simp only [countSealed, countPresent]
    rcases List.mem_cons.1 hm with rfl | hm
    · simp only [h1, h2, if_true, Bool.false_eq_true, if_false]; omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hm
      cases p : a.sealed with
      | true => simp only [(q p).1, if_true]; omega
      | false => cases a.present <;> simp <;> omega
--nohint cle
theorem foz (j k : Nat) (f : MsealVma → MsealVma) (hf : ∀ x, (f x).vid = x.vid) (l : List MsealVma) (h : j ≠ k) : findVma j (updVma k f l) = findVma j l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updVma]; split
                   · rename_i c; simp only [beq_iff_eq] at c; have z : ¬ (a.vid == j) = true := by simp only [beq_iff_eq]; exact fun z => h (z.symm.trans c)
                     simp only [findVma, hf, if_neg z]
                   · simp only [findVma, ih]
theorem fqz (k : Nat) (f : MsealVma → MsealVma) (hf : ∀ x, (f x).vid = x.vid) (l : List MsealVma) (e : MsealVma) (h : findVma k l = some e) : findVma k (updVma k f l) = some (f e) := by
  induction l with
  | nil => simp [findVma] at h
  | cons a t ih => simp only [findVma] at h; simp only [updVma]; split at h
                   · rename_i c; rw [if_pos c]; have h := Option.some.inj h; subst h; simp only [findVma, hf, if_pos c]
                   · rename_i c; rw [if_neg c]; simp only [findVma, if_neg c]; exact ih h
--nohint foz
--nohint fqz

theorem fzz (s : MsealState) (op : MsealOp) (k : Nat) (v : MsealVma) (hp : v.sealed = true) (h : findVma k s.vmas = some v) : findVma k (stepMseal s op).vmas = some v := by
  cases op <;> simp only [stepMseal] <;> (repeat' split) <;> first | exact h | (refine (foz _ _ _ (by intro _; rfl) _ ?_).trans h; intro e; subst e; simp_all; done) | (simp only [findVma]; split <;> simp_all; done) | grind
theorem fzr (k : Nat) (v : MsealVma) (hp : v.sealed = true) (ops : List MsealOp) : ∀ s : MsealState, findVma k s.vmas = some v → findVma k (runMseal s ops).vmas = some v := by
  induction ops with
  | nil => intro s h; exact h
  | cons o r ih => intro s h; exact ih _ (fzz s o k v hp h)
--nohint fzz
--nohint fzr

theorem step_ok (s : MsealState) (op : MsealOp) (h : ValidMseal s) : ValidMseal (stepMseal s op) := by
  simp only [ValidMseal] at h
  cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidMseal]); (repeat' apply And.intro) <;> first | omega | grind [ValidMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt] | ((try have q0 := countPresent_findVma_fle (h := by assumption) ..); (try have q1 := countSealed_findVma_fle (h := by assumption) ..); first | omega | grind [ValidMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]) | grind (splits := 20) [ValidMseal, Option.isSome, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]) | ((skip) <;> grind [ValidMseal, Option.isSome, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]) | (simp_all [Option.isSome]; grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]) | grind (splits := 25) (ematch := 10) [ValidMseal, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]))
theorem run_ok (ops : List MsealOp) : ∀ s, ValidMseal s → ValidMseal (runMseal s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidMseal (initMseal ) := by
  first | (simp [ValidMseal, initMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]; done) | grind [ValidMseal, initMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt] | (simp [ValidMseal, initMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]; omega)
theorem reach_ok  (ops : List MsealOp) : ValidMseal (runMseal (initMseal ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runMseal (initMseal ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidMseal, initMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]; done) | grind [ValidMseal, initMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt] | (simp [ValidMseal, initMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]; omega))
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · grind [ValidMseal, stepMseal, findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]
  · rename_i s ops k v h h1 h2
    exact fzr k v h2 ops s h1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepMseal]) <;> (repeat' split) <;> first | rfl | grind [findVma, updVma, countPresent, countSealed, NoDupVids, findVma_mem, findVma_none, findVma_isNone, findVma_uniq, updVma_mem, updVma_same, updVma_other, updVma_memk, countPresent_updVma, countSealed_updVma, countPresent_findVma_le, countSealed_findVma_le, updVma_length, NoDupVids_updVma, countPresent_append, countSealed_append, NoDupVids_append, NoDupVids_cat_vid, findVma_gs, findVma_gn, countPresent_app_add, countSealed_app_add, NoDupVids_ap_id, NoDupVids_updVma_id, countPresent_findVma_fle, countSealed_findVma_fle, clt]))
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
