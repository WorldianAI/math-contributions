/-
  AutoPrize (autoprize.org), problem linux-fs-verity-enable-immutability-merkle-safety
  Accepted 2026-12-31, proof id 59745, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findVerity_mem (k : Nat) (l : List VerityInode) (e : VerityInode) (h : findVerity k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l <;> first | grind [findVerity] | grind (splits := 20) [findVerity, Option.isSome]
theorem findVerity_none (k : Nat) (l : List VerityInode) (h : findVerity k l = none) : ∀ e ∈ l, e.ino ≠ k := by
  induction l <;> first | grind [findVerity] | grind (splits := 20) [findVerity, Option.isSome]
theorem findVerity_isNone (k : Nat) (l : List VerityInode) (h : (findVerity k l).isSome = false) : findVerity k l = none := by
  induction l <;> first | grind [findVerity, Option.isSome] | grind (splits := 20) [findVerity, Option.isSome, Option.isSome]
theorem findVerity_uniq (l : List VerityInode) (e : VerityInode) (hn : NoDupVerity l) (h : e ∈ l) : findVerity e.ino l = some e := by
  induction l <;> first | grind [findVerity, NoDupVerity] | grind (splits := 20) [findVerity, NoDupVerity, Option.isSome]
theorem updVerity_mem (k : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (x : VerityInode) (h : x ∈ updVerity k fn l) : x ∈ l ∨ ∃ e, findVerity k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVerity, updVerity] | grind (splits := 20) [findVerity, updVerity, Option.isSome]
theorem updVerity_same (k : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (hf : ∀ e, (fn e).ino = e.ino) : findVerity k (updVerity k fn l) = (findVerity k l).map fn := by
  induction l <;> first | grind [findVerity, updVerity] | grind (splits := 20) [findVerity, updVerity, Option.isSome]
theorem updVerity_other (k j : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (hf : ∀ e, (fn e).ino = e.ino) (h : j ≠ k) : findVerity j (updVerity k fn l) = findVerity j l := by
  induction l <;> first | grind [findVerity, updVerity] | grind (splits := 20) [findVerity, updVerity, Option.isSome]
theorem updVerity_memk (k : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (x : VerityInode) (hf : ∀ e, (fn e).ino = e.ino) (hn : NoDupVerity l) (h : x ∈ updVerity k fn l) : (x ∈ l ∧ x.ino ≠ k) ∨ ∃ e, findVerity k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findVerity, updVerity, NoDupVerity, updVerity_mem, findVerity_mem] | grind (splits := 20) [findVerity, updVerity, NoDupVerity, updVerity_mem, findVerity_mem, Option.isSome]
theorem sumWriters_updVerity (k : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (e : VerityInode) (h : findVerity k l = some e) : sumWriters (updVerity k fn l) + (e.openWriters) = sumWriters l + ((fn e).openWriters) := by
  induction l <;> first | grind [findVerity, updVerity, sumWriters] | grind (splits := 20) [findVerity, updVerity, sumWriters, Option.isSome]
theorem sumWriters_findVerity_le (k : Nat) (l : List VerityInode) (e : VerityInode) (h : findVerity k l = some e) : (e.openWriters) ≤ sumWriters l := by
  induction l <;> first | grind [findVerity, sumWriters] | grind (splits := 20) [findVerity, sumWriters, Option.isSome]
theorem updVerity_length (k : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) : (updVerity k fn l).length = l.length := by
  induction l <;> first | grind [updVerity] | grind (splits := 20) [updVerity, Option.isSome]
theorem NoDupVerity_updVerity (k : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (hf : ∀ e, (fn e).ino = e.ino) (h : NoDupVerity l) : NoDupVerity (updVerity k fn l) := by
  induction l <;> first | grind [updVerity, NoDupVerity, findVerity_mem, updVerity_mem] | grind (splits := 20) [updVerity, NoDupVerity, findVerity_mem, updVerity_mem, Option.isSome]
theorem sumWriters_append (l m : List VerityInode) : sumWriters (l ++ m) = sumWriters l + sumWriters m := by
  induction l <;> first | grind [sumWriters] | grind (splits := 20) [sumWriters, Option.isSome]
theorem NoDupVerity_append (l : List VerityInode) (a : VerityInode) (h : NoDupVerity l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupVerity (l ++ [a]) := by
  induction l <;> first | grind [NoDupVerity] | grind (splits := 20) [NoDupVerity, Option.isSome]
theorem NoDupVerity_cat_ino (l m : List VerityInode) : NoDupVerity (l ++ m) ↔ NoDupVerity l ∧ NoDupVerity m ∧ ∀ x ∈ l, ∀ y ∈ m, x.ino ≠ y.ino := by
  induction l <;> first | grind [NoDupVerity] | grind (splits := 20) [NoDupVerity, Option.isSome]
theorem findVerity_gs (ino : Nat) (l : List VerityInode) (x : VerityInode) (h : findVerity ino l = some x) : x ∈ l ∧ (x.ino == ino) := by
  induction l <;> first | grind [findVerity] | grind (splits := 20) [findVerity, Option.isSome]
theorem findVerity_gn (ino : Nat) (l : List VerityInode) (h : findVerity ino l = none) : ∀ x ∈ l, ¬(x.ino == ino) := by
  induction l <;> first | grind [findVerity] | grind (splits := 20) [findVerity, Option.isSome]
theorem countVerity_app_add (pred : VerityInode → Bool) (l m : List VerityInode) : countVerity pred (l ++ m) = countVerity pred l + countVerity pred m := by
  induction l <;> first | grind [countVerity] | grind (splits := 20) [countVerity, Option.isSome]
theorem sumWriters_app_add  (l m : List VerityInode) : sumWriters  (l ++ m) = sumWriters  l + sumWriters  m := by
  induction l <;> first | grind [sumWriters] | grind (splits := 20) [sumWriters, Option.isSome]
theorem NoDupVerity_n_hh (l : List VerityInode) : (NoDupVerity l) ↔ (l.map (·.ino)).Nodup := by
  induction l with
  | nil => simp [NoDupVerity]
  | cons a0 t ih => simp only [NoDupVerity, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupVerity_ap_id (a : VerityInode) (l : List VerityInode) (h : NoDupVerity l) (h2 : ∀ x ∈ l, x.ino ≠ a.ino) : NoDupVerity (l ++ [a]) := by
  rw [NoDupVerity_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updVerity_ino_s_hh (ino : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (hf_fn : ∀ x, (fn x).ino = x.ino) : ((updVerity ino fn l).map (·.ino)).Sublist (l.map (·.ino)) := by
  induction l with
  | nil => simp [updVerity]
  | cons a0 t ih =>
    simp only [updVerity, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupVerity_updVerity_id (ino : Nat) (fn : VerityInode → VerityInode) (l : List VerityInode) (hf_fn : ∀ x, (fn x).ino = x.ino) (h : NoDupVerity l) : NoDupVerity (updVerity ino fn l) := by
  rw [NoDupVerity_n_hh] at h ⊢; exact h.sublist (updVerity_ino_s_hh ino fn l hf_fn)
theorem countVerity_findVerity_fle (pred : VerityInode → Bool) (k0 : Nat) (l0 : List VerityInode) (e0 : VerityInode) (h : findVerity k0 l0 = some e0) : (if pred e0 then 1 else 0) ≤ countVerity pred l0 := by
  induction l0 with
  | nil => simp [findVerity] at h
  | cons a0 t0 ih =>
    simp only [findVerity] at h; split at h
    · cases h; simp only [countVerity]; omega
    · have := ih h; simp only [countVerity]; omega
theorem sumWriters_findVerity_fle  (k0 : Nat) (l0 : List VerityInode) (e0 : VerityInode) (h : findVerity k0 l0 = some e0) : e0.openWriters ≤ sumWriters l0 := by
  induction l0 with
  | nil => simp [findVerity] at h
  | cons a0 t0 ih =>
    simp only [findVerity] at h; split at h
    · cases h; simp only [sumWriters]; omega
    · have := ih h; simp only [sumWriters]; omega
theorem cv (k : Nat) (f : VerityInode → VerityInode) (l : List VerityInode) (hf : ∀ x, (f x).verityEnabled = x.verityEnabled) : countVerity (fun x => x.verityEnabled) (updVerity k f l) = countVerity (fun x => x.verityEnabled) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updVerity]; split <;> simp only [countVerity, hf, ih]
theorem ce (k r m : Nat) (l : List VerityInode) (e : VerityInode) (h : findVerity k l = some e) (he : ¬ e.verityEnabled = true) : countVerity (fun x => x.verityEnabled) (updVerity k (fun x => { x with verityEnabled := true, merkleRootHash := r, merkleBlocks := m }) l) = countVerity (fun x => x.verityEnabled) l + 1 := by
  induction l with
  | nil => simp [findVerity] at h
  | cons a t ih =>
    simp only [findVerity] at h; simp only [updVerity]; split at h
    · rename_i c; cases h; simp only [c, if_true, countVerity]; simp at he; simp [he]; omega
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false, countVerity]; omega
theorem c1 (k : Nat) (l : List VerityInode) : countVerity (fun x => x.verityEnabled) (updVerity k (fun x => { x with openReaders := x.openReaders + 1 }) l) = countVerity (fun x => x.verityEnabled) l := cv _ _ _ (fun _ => rfl)
theorem c2 (k : Nat) (l : List VerityInode) : countVerity (fun x => x.verityEnabled) (updVerity k (fun x => { x with openReaders := x.openReaders - 1 }) l) = countVerity (fun x => x.verityEnabled) l := cv _ _ _ (fun _ => rfl)
theorem c3 (k : Nat) (l : List VerityInode) : countVerity (fun x => x.verityEnabled) (updVerity k (fun x => { x with openWriters := x.openWriters + 1 }) l) = countVerity (fun x => x.verityEnabled) l := cv _ _ _ (fun _ => rfl)
theorem c4 (k : Nat) (l : List VerityInode) : countVerity (fun x => x.verityEnabled) (updVerity k (fun x => { x with openWriters := x.openWriters - 1 }) l) = countVerity (fun x => x.verityEnabled) l := cv _ _ _ (fun _ => rfl)
theorem c5 (k n : Nat) (l : List VerityInode) : countVerity (fun x => x.verityEnabled) (updVerity k (fun x => { x with fileSize := n, contentVersion := x.contentVersion + 1 }) l) = countVerity (fun x => x.verityEnabled) l := cv _ _ _ (fun _ => rfl)
--nohint cv
--stepalt rw [h.2.2.1]; symm; apply cv; intro x; rfl
--stepalt rw [ce _ _ _ _ _ (by assumption) (by assumption)]; exact congrArg (· + 1) h.2.2.1

theorem step_ok (s : VerityState) (op : VerityOp) (h : ValidVerity s) : ValidVerity (stepVerity s op) := by
  simp only [ValidVerity] at h
  cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidVerity]); (repeat' apply And.intro) <;> first | omega | (rw [h.2.2.1]; symm; apply cv; intro x; rfl) | (rw [ce _ _ _ _ _ (by assumption) (by assumption)]; exact congrArg (· + 1) h.2.2.1) | grind [ValidVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4] | ((try have q0 := countVerity_findVerity_fle (h := by assumption) ..); (try have q1 := sumWriters_findVerity_fle (h := by assumption) ..); first | omega | grind [ValidVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]) | grind (splits := 20) [ValidVerity, Option.isSome, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]) | ((skip) <;> grind [ValidVerity, Option.isSome, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]) | (simp_all [Option.isSome]; grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]) | grind (splits := 25) (ematch := 10) [ValidVerity, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]))
theorem run_ok (ops : List VerityOp) : ∀ s, ValidVerity s → ValidVerity (runVerity s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidVerity (initVerity ) := by
  first | (simp [ValidVerity, initVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; done) | grind [ValidVerity, initVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4] | (simp [ValidVerity, initVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; omega)
theorem reach_ok  (ops : List VerityOp) : ValidVerity (runVerity (initVerity ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runVerity (initVerity ) ops

def VK (f e : VerityInode) : Prop := e.verityEnabled = true ∧ e.openWriters = 0 ∧ e.fileSize = f.fileSize ∧ e.contentVersion = f.contentVersion ∧ e.merkleRootHash = f.merkleRootHash
theorem vfu (i j : Nat) (g : VerityInode → VerityInode) (hg : ∀ x, (g x).ino = x.ino) (l : List VerityInode) (e : VerityInode) (h : findVerity i l = some e) : findVerity i (updVerity j g l) = some (if i = j then g e else e) := by
  induction l with
  | nil => simp [findVerity] at h
  | cons a t ih =>
    simp only [findVerity] at h; simp only [updVerity]; split at h
    · rename_i c; cases h; simp at c
      by_cases q : i = j
      · first | (simp [c, q, findVerity, hg]; done) | (simp [c, q, findVerity, hg]; intro x; exact absurd (c.trans q) x)
      · simp [c, q, findVerity]
    · rename_i c; split
      · rename_i d; simp at c d; have q : ¬ i = j := by omega
        simp only [findVerity, hg]; rw [if_neg (by simpa using c)]; simp [q, h]
      · simp only [findVerity, c, Bool.false_eq_true, if_false]; exact ih h
theorem vfm (k : Nat) (l : List VerityInode) (e : VerityInode) (h : findVerity k l = some e) : e ∈ l ∧ e.ino = k := by
  induction l with
  | nil => simp [findVerity] at h
  | cons a t ih => simp only [findVerity] at h; split at h <;> grind
theorem vup (i j : Nat) (g : VerityInode → VerityInode) (hg : ∀ x, (g x).ino = x.ino) (l : List VerityInode) (f e : VerityInode) (h : findVerity i l = some e) (hk : VK f e) (hc : i = j → VK f (g e)) : ∃ e', findVerity i (updVerity j g l) = some e' ∧ VK f e' := by
  refine ⟨_, vfu i j g hg l e h, ?_⟩; split
  · rename_i q; exact hc q
  · exact hk
theorem vst (s : VerityState) (op : VerityOp) (k : Nat) (f : VerityInode) (hv : ValidVerity s) (h : ∃ e, findVerity k s.inodes = some e ∧ VK f e) : ∃ e, findVerity k (stepVerity s op).inodes = some e ∧ VK f e := by
  have h0 := h; obtain ⟨e, h, hk⟩ := h
  cases op with
  | createInode z =>
    have m := vfm _ _ _ h; have := (hv.2.1 e m.1).1
    refine ⟨e, ?_, hk⟩; simp only [stepVerity, findVerity]; rw [if_neg (by simp; omega)]; exact h
  | openRead j =>
    simp only [stepVerity]; split
    · exact h0
    · exact vup k j (fun x => { x with openReaders := x.openReaders + 1 }) (fun _ => rfl) _ _ _ h hk (fun _ => hk)
  | closeRead j =>
    simp only [stepVerity]; split
    · exact h0
    · split
      · exact h0
      · exact vup k j (fun x => { x with openReaders := x.openReaders - 1 }) (fun _ => rfl) _ _ _ h hk (fun _ => hk)
  | openWrite j =>
    simp only [stepVerity]; split
    · exact h0
    · rename_i y hy; split
      · exact h0
      · rename_i c; refine vup k j (fun x => { x with openWriters := x.openWriters + 1 }) (fun _ => rfl) _ _ _ h hk (fun q => ?_)
        subst q; rw [h] at hy; cases hy; exact absurd hk.1 c
  | closeWrite j =>
    simp only [stepVerity]; split
    · exact h0
    · rename_i y hy; split
      · exact h0
      · rename_i c; refine vup k j (fun x => { x with openWriters := x.openWriters - 1 }) (fun _ => rfl) _ _ _ h hk (fun q => ?_)
        subst q; rw [h] at hy; cases hy; simp [hk.2.1] at c
  | writeData j n =>
    simp only [stepVerity]; split
    · exact h0
    · rename_i y hy; split
      · exact h0
      · rename_i c; split
        · exact h0
        · refine vup k j (fun x => { x with fileSize := n, contentVersion := x.contentVersion + 1 }) (fun _ => rfl) _ _ _ h hk (fun q => ?_)
          subst q; rw [h] at hy; cases hy; exact absurd hk.1 c
  | enableVerity j r m =>
    simp only [stepVerity]; split
    · exact h0
    · rename_i y hy; split
      · exact h0
      · rename_i c; split
        · exact h0
        · split
          · exact h0
          · refine vup k j (fun x => { x with verityEnabled := true, merkleRootHash := r, merkleBlocks := m }) (fun _ => rfl) _ _ _ h hk (fun q => ?_)
            subst q; rw [h] at hy; cases hy; exact absurd hk.1 c
theorem vrn (ops : List VerityOp) (k : Nat) (f : VerityInode) : ∀ s, ValidVerity s → (∃ e, findVerity k s.inodes = some e ∧ VK f e) → ∃ e, findVerity k (runVerity s ops).inodes = some e ∧ VK f e := by
  induction ops with
  | nil => intro s _ h; exact h
  | cons o t ih => intro s hv h; exact ih _ (step_ok _ _ hv) (vst _ _ _ _ hv h)
--nohint vfu
--nohint vfm
--nohint vup
--nohint vst
--nohint vrn

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVerity, initVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; done) | grind [ValidVerity, initVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4] | (simp [ValidVerity, initVerity, findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; omega))
  · (simp_all [findVerity, updVerity, countVerity, sumWriters, initVerity, stepVerity, runVerity, NoDupVerity, ValidVerity, verityWitnessTrace, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; done)
  · (simp_all [findVerity, updVerity, countVerity, sumWriters, initVerity, stepVerity, runVerity, NoDupVerity, ValidVerity, verityWitnessTrace, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; done)
  · (simp_all [findVerity, updVerity, countVerity, sumWriters, initVerity, stepVerity, runVerity, NoDupVerity, ValidVerity, verityWitnessTrace, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; done)
  · (simp_all [findVerity, updVerity, countVerity, sumWriters, initVerity, stepVerity, runVerity, NoDupVerity, ValidVerity, verityWitnessTrace, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]; done)
  · rename_i s k f ops hv h he
    exact vrn ops k f s hv ⟨f, h, he, ((hv.2.1 f (vfm _ _ _ h).1).2.1 he).1, rfl, rfl, rfl⟩
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepVerity]) <;> (repeat' split) <;> first | rfl | grind [findVerity, updVerity, countVerity, sumWriters, NoDupVerity, findVerity_mem, findVerity_none, findVerity_isNone, findVerity_uniq, updVerity_mem, updVerity_same, updVerity_other, updVerity_memk, sumWriters_updVerity, sumWriters_findVerity_le, updVerity_length, NoDupVerity_updVerity, sumWriters_append, NoDupVerity_append, NoDupVerity_cat_ino, findVerity_gs, findVerity_gn, countVerity_app_add, sumWriters_app_add, NoDupVerity_ap_id, NoDupVerity_updVerity_id, countVerity_findVerity_fle, sumWriters_findVerity_fle, c1, c2, c3, c4]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
