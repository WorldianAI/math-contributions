/-
  AutoPrize (autoprize.org), problem linux-fs-ubifs-journal-bud-ec-sqnum-commit-checkpoint
  Accepted 2026-12-31, proof id 59754, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findLeb_mem (k : Nat) (l : List FlashLeb) (e : FlashLeb) (h : findLeb k l = some e) : e ∈ l ∧ e.lebId = k := by
  induction l <;> first | grind [findLeb] | grind (splits := 20) [findLeb, Option.isSome]
theorem findLeb_none (k : Nat) (l : List FlashLeb) (h : findLeb k l = none) : ∀ e ∈ l, e.lebId ≠ k := by
  induction l <;> first | grind [findLeb] | grind (splits := 20) [findLeb, Option.isSome]
theorem findLeb_isNone (k : Nat) (l : List FlashLeb) (h : (findLeb k l).isSome = false) : findLeb k l = none := by
  induction l <;> first | grind [findLeb, Option.isSome] | grind (splits := 20) [findLeb, Option.isSome, Option.isSome]
theorem findLeb_uniq (l : List FlashLeb) (e : FlashLeb) (hn : NoDupLebs l) (h : e ∈ l) : findLeb e.lebId l = some e := by
  induction l <;> first | grind [findLeb, NoDupLebs] | grind (splits := 20) [findLeb, NoDupLebs, Option.isSome]
theorem updLeb_mem (k : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (x : FlashLeb) (h : x ∈ updLeb k fn l) : x ∈ l ∨ ∃ e, findLeb k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLeb, updLeb] | grind (splits := 20) [findLeb, updLeb, Option.isSome]
theorem updLeb_same (k : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (hf : ∀ e, (fn e).lebId = e.lebId) : findLeb k (updLeb k fn l) = (findLeb k l).map fn := by
  induction l <;> first | grind [findLeb, updLeb] | grind (splits := 20) [findLeb, updLeb, Option.isSome]
theorem updLeb_other (k j : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (hf : ∀ e, (fn e).lebId = e.lebId) (h : j ≠ k) : findLeb j (updLeb k fn l) = findLeb j l := by
  induction l <;> first | grind [findLeb, updLeb] | grind (splits := 20) [findLeb, updLeb, Option.isSome]
theorem updLeb_memk (k : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (x : FlashLeb) (hf : ∀ e, (fn e).lebId = e.lebId) (hn : NoDupLebs l) (h : x ∈ updLeb k fn l) : (x ∈ l ∧ x.lebId ≠ k) ∨ ∃ e, findLeb k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findLeb, updLeb, NoDupLebs, updLeb_mem, findLeb_mem] | grind (splits := 20) [findLeb, updLeb, NoDupLebs, updLeb_mem, findLeb_mem, Option.isSome]
theorem sumEraseCounts_updLeb (k : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (e : FlashLeb) (h : findLeb k l = some e) : sumEraseCounts (updLeb k fn l) + (e.eraseCount) = sumEraseCounts l + ((fn e).eraseCount) := by
  induction l <;> first | grind [findLeb, updLeb, sumEraseCounts] | grind (splits := 20) [findLeb, updLeb, sumEraseCounts, Option.isSome]
theorem sumEraseCounts_findLeb_le (k : Nat) (l : List FlashLeb) (e : FlashLeb) (h : findLeb k l = some e) : (e.eraseCount) ≤ sumEraseCounts l := by
  induction l <;> first | grind [findLeb, sumEraseCounts] | grind (splits := 20) [findLeb, sumEraseCounts, Option.isSome]
theorem updLeb_length (k : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) : (updLeb k fn l).length = l.length := by
  induction l <;> first | grind [updLeb] | grind (splits := 20) [updLeb, Option.isSome]
theorem NoDupLebs_updLeb (k : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (hf : ∀ e, (fn e).lebId = e.lebId) (h : NoDupLebs l) : NoDupLebs (updLeb k fn l) := by
  induction l <;> first | grind [updLeb, NoDupLebs, findLeb_mem, updLeb_mem] | grind (splits := 20) [updLeb, NoDupLebs, findLeb_mem, updLeb_mem, Option.isSome]
theorem sumEraseCounts_append (l m : List FlashLeb) : sumEraseCounts (l ++ m) = sumEraseCounts l + sumEraseCounts m := by
  induction l <;> first | grind [sumEraseCounts] | grind (splits := 20) [sumEraseCounts, Option.isSome]
theorem NoDupLebs_append (l : List FlashLeb) (a : FlashLeb) (h : NoDupLebs l) (h2 : ∀ x ∈ l, x.lebId ≠ a.lebId) : NoDupLebs (l ++ [a]) := by
  induction l <;> first | grind [NoDupLebs] | grind (splits := 20) [NoDupLebs, Option.isSome]
theorem clearBudFlags_len_le  (l : List FlashLeb) : (clearBudFlags  l).length ≤ l.length := by
  induction l <;> first | grind [clearBudFlags] | grind (splits := 20) [clearBudFlags, Option.isSome]
theorem clearBudFlags_len_eq  (l : List FlashLeb) : (clearBudFlags  l).length = l.length := by
  induction l <;> first | grind [clearBudFlags] | grind (splits := 20) [clearBudFlags, Option.isSome]
theorem sumEraseCounts_clearBudFlags_eq  (l : List FlashLeb) : sumEraseCounts (clearBudFlags  l) = sumEraseCounts l := by
  induction l <;> first | grind [clearBudFlags, sumEraseCounts] | grind (splits := 20) [clearBudFlags, sumEraseCounts, Option.isSome]
theorem sumEraseCounts_clearBudFlags_le  (l : List FlashLeb) : sumEraseCounts (clearBudFlags  l) ≤ sumEraseCounts l := by
  induction l <;> first | grind [clearBudFlags, sumEraseCounts] | grind (splits := 20) [clearBudFlags, sumEraseCounts, Option.isSome]
theorem clearBudFlags_key  (l : List FlashLeb) (x : FlashLeb) (h : x ∈ clearBudFlags  l) : ∃ y ∈ l, y.lebId = x.lebId := by
  induction l <;> first | grind [clearBudFlags] | grind (splits := 20) [clearBudFlags, Option.isSome]
theorem NoDupLebs_clearBudFlags_p  (l : List FlashLeb) (h : NoDupLebs l) : NoDupLebs (clearBudFlags  l) := by
  induction l <;> first | grind [clearBudFlags, NoDupLebs, clearBudFlags_key] | grind (splits := 20) [clearBudFlags, NoDupLebs, clearBudFlags_key, Option.isSome]
theorem markCommitted_len_le  (l : List JnlEntry) : (markCommitted  l).length ≤ l.length := by
  induction l <;> first | grind [markCommitted] | grind (splits := 20) [markCommitted, Option.isSome]
theorem markCommitted_len_eq  (l : List JnlEntry) : (markCommitted  l).length = l.length := by
  induction l <;> first | grind [markCommitted] | grind (splits := 20) [markCommitted, Option.isSome]
theorem NoDupLebs_cat_lebId (l m : List FlashLeb) : NoDupLebs (l ++ m) ↔ NoDupLebs l ∧ NoDupLebs m ∧ ∀ x ∈ l, ∀ y ∈ m, x.lebId ≠ y.lebId := by
  induction l <;> first | grind [NoDupLebs] | grind (splits := 20) [NoDupLebs, Option.isSome]
theorem findLeb_gs (id : Nat) (l : List FlashLeb) (x : FlashLeb) (h : findLeb id l = some x) : x ∈ l ∧ (x.lebId == id) := by
  induction l <;> first | grind [findLeb] | grind (splits := 20) [findLeb, Option.isSome]
theorem findLeb_gn (id : Nat) (l : List FlashLeb) (h : findLeb id l = none) : ∀ x ∈ l, ¬(x.lebId == id) := by
  induction l <;> first | grind [findLeb] | grind (splits := 20) [findLeb, Option.isSome]
theorem SortedSqnum_so (a : JnlEntry) (l : List JnlEntry) : SortedSqnum (a :: l) ↔ (∀ x ∈ l, a.sqnum < x.sqnum) ∧ SortedSqnum l := by
  induction l generalizing a <;> first | grind [SortedSqnum] | grind (splits := 20) [SortedSqnum, Option.isSome]
theorem SortedSqnum_st (a : JnlEntry) (l : List JnlEntry) (h : SortedSqnum (a :: l)) : SortedSqnum l := by
  induction l <;> first | grind [SortedSqnum] | grind (splits := 20) [SortedSqnum, Option.isSome]
theorem SortedSqnum_sa (b : JnlEntry) (l : List JnlEntry) (h : SortedSqnum l) (h2 : ∀ x ∈ l, x.sqnum < b.sqnum) : SortedSqnum (l ++ [b]) := by
  induction l <;> first | grind [SortedSqnum, SortedSqnum_so] | grind (splits := 20) [SortedSqnum, SortedSqnum_so, Option.isSome]
theorem sumEraseCounts_app_add  (l m : List FlashLeb) : sumEraseCounts  (l ++ m) = sumEraseCounts  l + sumEraseCounts  m := by
  induction l <;> first | grind [sumEraseCounts] | grind (splits := 20) [sumEraseCounts, Option.isSome]
theorem NoDupLebs_n_hh (l : List FlashLeb) : (NoDupLebs l) ↔ (l.map (·.lebId)).Nodup := by
  induction l with
  | nil => simp [NoDupLebs]
  | cons a0 t ih => simp only [NoDupLebs, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupLebs_ap_id (a : FlashLeb) (l : List FlashLeb) (h : NoDupLebs l) (h2 : ∀ x ∈ l, x.lebId ≠ a.lebId) : NoDupLebs (l ++ [a]) := by
  rw [NoDupLebs_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updLeb_lebId_s_hh (id : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (hf_fn : ∀ x, (fn x).lebId = x.lebId) : ((updLeb id fn l).map (·.lebId)).Sublist (l.map (·.lebId)) := by
  induction l with
  | nil => simp [updLeb]
  | cons a0 t ih =>
    simp only [updLeb, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLebs_updLeb_id (id : Nat) (fn : FlashLeb → FlashLeb) (l : List FlashLeb) (hf_fn : ∀ x, (fn x).lebId = x.lebId) (h : NoDupLebs l) : NoDupLebs (updLeb id fn l) := by
  rw [NoDupLebs_n_hh] at h ⊢; exact h.sublist (updLeb_lebId_s_hh id fn l hf_fn)
theorem clearBudFlags_lebId_s_hh  (l : List FlashLeb) : ((clearBudFlags l).map (·.lebId)).Sublist (l.map (·.lebId)) := by
  induction l with
  | nil => simp [clearBudFlags]
  | cons a0 t ih =>
    simp only [clearBudFlags, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupLebs_clearBudFlags_id  (l : List FlashLeb) (h : NoDupLebs l) : NoDupLebs (clearBudFlags l) := by
  rw [NoDupLebs_n_hh] at h ⊢; exact h.sublist (clearBudFlags_lebId_s_hh  l)
theorem sumEraseCounts_findLeb_fle  (k0 : Nat) (l0 : List FlashLeb) (e0 : FlashLeb) (h : findLeb k0 l0 = some e0) : e0.eraseCount ≤ sumEraseCounts l0 := by
  induction l0 with
  | nil => simp [findLeb] at h
  | cons a0 t0 ih =>
    simp only [findLeb] at h; split at h
    · cases h; simp only [sumEraseCounts]; omega
    · have := ih h; simp only [sumEraseCounts]; omega
--w90
theorem sa (l : List JnlEntry) (e : JnlEntry) (h : SortedSqnum l) (h2 : ∀ x ∈ l, x.sqnum < e.sqnum) : SortedSqnum (l ++ [e]) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => exact ⟨h2 a (by simp), trivial⟩
    | cons b r => exact ⟨h.1, ih h.2 (fun x hx => h2 x (by simp [hx]))⟩
theorem sb (l m : List JnlEntry) (e : JnlEntry) (h : SortedSqnum (l ++ m)) (h2 : ∀ x ∈ l, x.sqnum < e.sqnum) (h3 : ∀ x ∈ m, x.sqnum < e.sqnum) : SortedSqnum (l ++ (m ++ [e])) := by
  rw [← List.append_assoc]; exact sa _ _ h (fun x hx => (List.mem_append.1 hx).elim (h2 x) (h3 x))
theorem mh (l : List JnlEntry) (h : SortedSqnum l) : SortedSqnum (markCommitted l) := by
  induction l with
  | nil => trivial
  | cons a t ih => cases t with
    | nil => trivial
    | cons b r => exact ⟨h.1, ih h.2⟩
theorem mj (l m : List JnlEntry) (h : SortedSqnum (l ++ m)) : SortedSqnum (l ++ markCommitted m) := by
  induction l with
  | nil => exact mh _ h
  | cons a t ih => cases t with
    | nil => cases m with
      | nil => exact h
      | cons b r => exact ⟨h.1, mh _ h.2⟩
    | cons b r => exact ⟨h.1, ih h.2⟩
theorem mm (l : List JnlEntry) (x : JnlEntry) (h : x ∈ markCommitted l) : x.committed = true ∧ ∃ y ∈ l, x.sqnum = y.sqnum := by
  induction l with
  | nil => simp [markCommitted] at h
  | cons a t ih => simp only [markCommitted] at h; rcases List.mem_cons.1 h with q | q
                   · rw [q]; exact ⟨rfl, a, by simp, rfl⟩
                   · obtain ⟨p, y, h1, h2⟩ := ih q; exact ⟨p, y, by simp [h1], h2⟩
--nohint sa
--nohint mh

theorem step_ok (s : UbifsState) (op : UbifsOp) (h : ValidUbifs s) : ValidUbifs (stepUbifs s op) := by
  simp only [ValidUbifs] at h
  cases op <;> (try simp only [stepUbifs]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidUbifs]); (repeat' apply And.intro) <;> first | omega | grind [ValidUbifs, mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm] | ((try have q0 := sumEraseCounts_findLeb_fle (h := by assumption) ..); first | omega | grind [ValidUbifs, mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]) | grind (splits := 20) [ValidUbifs, Option.isSome, mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidUbifs, mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]) | ((skip) <;> grind [ValidUbifs, Option.isSome, mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]) | (simp_all [Option.isSome]; grind [mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]) | grind (splits := 25) (ematch := 10) [ValidUbifs, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]))
theorem run_ok (ops : List UbifsOp) : ∀ s, ValidUbifs s → ValidUbifs (runUbifs s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem ini (n : Nat) : ∀ a, (mkInitLebs a n).length = n ∧ NoDupLebs (mkInitLebs a n) ∧ sumEraseCounts (mkInitLebs a n) = 0 ∧ ∀ x ∈ mkInitLebs a n, a ≤ x.lebId := by
  induction n with
  | zero => intro a; simp [mkInitLebs, NoDupLebs, sumEraseCounts]
  | succ n ih =>
    intro a; obtain ⟨p, q, r, t⟩ := ih (a + 1)
    refine ⟨by simp [mkInitLebs, p], ⟨fun x hx => ?_, q⟩, by simp [mkInitLebs, sumEraseCounts, r], fun x hx => ?_⟩
    · have := t x hx; simp only [ne_eq]; omega
    · simp only [mkInitLebs] at hx; rcases List.mem_cons.1 hx with e | e
      · rw [e]; exact Nat.le_refl _
      · have := t x e; omega
theorem inv (n : Nat) : ValidUbifs (initUbifs n) := by
  have q := ini n 0; refine ⟨q.1, q.2.1, q.2.2.1, Nat.le_refl _, trivial, ?_, ?_⟩ <;> simp [initUbifs]
theorem st1 (s : UbifsState) (o : UbifsOp) (h : ValidUbifs s) : s.commitSqnum ≤ (stepUbifs s o).commitSqnum ∧ s.nextSqnum ≤ (stepUbifs s o).nextSqnum ∧ ∀ e ∈ s.durableLog, e ∈ (stepUbifs s o).durableLog := by
  have a := h.2.2.2.1
  cases o <;> simp only [stepUbifs] <;> (repeat' split) <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact Nat.le_refl _ | exact a | exact Nat.le_succ _ | exact fun e he => he | exact fun e he => List.mem_append_left _ he
theorem rn1 (ops : List UbifsOp) : ∀ s, ValidUbifs s → s.commitSqnum ≤ (runUbifs s ops).commitSqnum ∧ s.nextSqnum ≤ (runUbifs s ops).nextSqnum ∧ ∀ e ∈ s.durableLog, e ∈ (runUbifs s ops).durableLog := by
  induction ops with
  | nil => intro s _; exact ⟨Nat.le_refl _, Nat.le_refl _, fun e he => he⟩
  | cons o t ih => intro s h; have a := st1 s o h; have b := ih _ (step_ok s o h); exact ⟨Nat.le_trans a.1 b.1, Nat.le_trans a.2.1 b.2.1, fun e he => b.2.2 e (a.2.2 e he)⟩
theorem cb (l : List FlashLeb) : ∀ x ∈ clearBudFlags l, x.isBud = false := by
  induction l with
  | nil => simp [clearBudFlags]
  | cons a t ih => intro x hx; simp only [clearBudFlags] at hx; rcases List.mem_cons.1 hx with q | q
                   · rw [q]
                   · exact ih x q
--nohint ini
--nohint inv
--nohint st1
--nohint rn1
--nohint cb

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · rename_i n ops
    exact run_ok ops _ (inv n)
  · (simp_all [mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, initUbifs, stepUbifs, runUbifs, NoDupLebs, SortedSqnum, ValidUbifs, ubifsWitnessTrace, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]; done)
  · grind [ValidUbifs, stepUbifs, mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, NoDupLebs, SortedSqnum, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]
  · (simp_all [mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, initUbifs, stepUbifs, runUbifs, NoDupLebs, SortedSqnum, ValidUbifs, ubifsWitnessTrace, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]; done)
  · rename_i s ops h
    exact (rn1 ops s h).1
  · rename_i s ops h
    exact (rn1 ops s h).2.1
  · rename_i s ops h e he
    exact (rn1 ops s h).2.2 e he
  · (simp_all [mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, initUbifs, stepUbifs, runUbifs, NoDupLebs, SortedSqnum, ValidUbifs, ubifsWitnessTrace, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]; done)
  · (simp_all [mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, initUbifs, stepUbifs, runUbifs, NoDupLebs, SortedSqnum, ValidUbifs, ubifsWitnessTrace, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]; done)
  · (simp_all [mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, initUbifs, stepUbifs, runUbifs, NoDupLebs, SortedSqnum, ValidUbifs, ubifsWitnessTrace, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]; done)
  · (simp_all [mkInitLebs, findLeb, updLeb, clearBudFlags, markCommitted, sumEraseCounts, initUbifs, stepUbifs, runUbifs, NoDupLebs, SortedSqnum, ValidUbifs, ubifsWitnessTrace, findLeb_mem, findLeb_none, findLeb_isNone, findLeb_uniq, updLeb_mem, updLeb_same, updLeb_other, updLeb_memk, sumEraseCounts_updLeb, sumEraseCounts_findLeb_le, updLeb_length, NoDupLebs_updLeb, sumEraseCounts_append, NoDupLebs_append, clearBudFlags_len_le, clearBudFlags_len_eq, sumEraseCounts_clearBudFlags_eq, sumEraseCounts_clearBudFlags_le, clearBudFlags_key, NoDupLebs_clearBudFlags_p, markCommitted_len_le, markCommitted_len_eq, NoDupLebs_cat_lebId, findLeb_gs, findLeb_gn, SortedSqnum_so, SortedSqnum_st, SortedSqnum_sa, sumEraseCounts_app_add, NoDupLebs_ap_id, NoDupLebs_updLeb_id, NoDupLebs_clearBudFlags_id, sumEraseCounts_findLeb_fle, sb, mj, mm]; done)
  · rename_i s h hc l hl
    simp [stepUbifs, hc] at hl
    exact cb _ l hl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
