/-
  AutoPrize (autoprize.org), problem linux-bpf-arena-vmstart-guard-bounds-fsm
  Accepted 2026-12-31, proof id 59774, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem hasNat_iff (k : Nat) (l : List Nat) : hasNat k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_f (k : Nat) (l : List Nat) (h : hasNat k l = false) : k ∉ l := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem hasNat_app (k : Nat) (l m : List Nat) : hasNat k (l ++ m) = (hasNat k l || hasNat k m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
theorem removeNat_hasNat_len (k : Nat) (l : List Nat) (h : hasNat k l = true) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [hasNat, removeNat] | grind (splits := 20) [hasNat, removeNat, Option.isSome]
theorem removeNat_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeNat k l).length + 1 = l.length := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeNat k l = l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem removeNat_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeNat k l := by
  induction l <;> first | grind [removeNat] | grind (splits := 20) [removeNat, Option.isSome]
theorem allLt_cat (k : Nat) (l m : List Nat) : allLt k (l ++ m) ↔ allLt k l ∧ allLt k m := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_removeNat_p (k : Nat) (q : Nat) (l : List Nat) (h : allLt k l) : allLt k (removeNat q l) := by
  induction l <;> first | grind [allLt, removeNat] | grind (splits := 20) [allLt, removeNat, Option.isSome]
theorem allLt_mono (k j : Nat) (l : List Nat) (h : allLt k l) (hj : k ≤ j) : allLt j l := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem allLt_gp (bound : Nat) (l : List Nat) : allLt bound l ↔ ∀ x ∈ l, (x < bound) := by
  induction l <;> first | grind [allLt] | grind (splits := 20) [allLt, Option.isSome]
theorem strictlySorted_so (a : Nat) (l : List Nat) : strictlySorted (a :: l) ↔ (∀ x ∈ l, a < x) ∧ strictlySorted l := by
  induction l generalizing a <;> first | grind [strictlySorted] | grind (splits := 20) [strictlySorted, Option.isSome]
theorem strictlySorted_st (a : Nat) (l : List Nat) (h : strictlySorted (a :: l)) : strictlySorted l := by
  induction l <;> first | grind [strictlySorted] | grind (splits := 20) [strictlySorted, Option.isSome]
theorem strictlySorted_sa (b : Nat) (l : List Nat) (h : strictlySorted l) (h2 : ∀ x ∈ l, x < b) : strictlySorted (l ++ [b]) := by
  induction l <;> first | grind [strictlySorted, strictlySorted_so] | grind (splits := 20) [strictlySorted, strictlySorted_so, Option.isSome]
theorem insertSorted_mem (r x : Nat) (l : List Nat) (h : x ∈ insertSorted r l) : x = r ∨ x ∈ l := by
  induction l <;> first | grind [insertSorted] | grind (splits := 20) [insertSorted, Option.isSome]
theorem hasNat_app_or (x : Nat) (l m : List Nat) : hasNat x (l ++ m) = (hasNat x l || hasNat x m) := by
  induction l <;> first | grind [hasNat] | grind (splits := 20) [hasNat, Option.isSome]
--w93
theorem im (k x : Nat) (l : List Nat) (h : x ∈ insertSorted k l) : x = k ∨ x ∈ l := by
  induction l with
  | nil => simpa [insertSorted] using h
  | cons a t ih => simp only [insertSorted] at h; (repeat' split at h) <;> grind
theorem sd (a : Nat) (l : List Nat) (h : strictlySorted (a :: l)) : (∀ x ∈ l, a < x) ∧ strictlySorted l := by
  induction l generalizing a with
  | nil => exact ⟨by simp, trivial⟩
  | cons b t ih => refine ⟨fun x hx => ?_, h.2⟩; have q := (ih b h.2).1; have p := h.1; rcases List.mem_cons.1 hx with e | e
                   · rw [e]; exact p
                   · exact Nat.lt_trans p (q x e)
theorem sc (a : Nat) (l : List Nat) (h : ∀ x ∈ l, a < x) (h2 : strictlySorted l) : strictlySorted (a :: l) := by
  cases l with
  | nil => trivial
  | cons b t => exact ⟨h b (by simp), h2⟩
theorem si (k : Nat) (l : List Nat) (h : strictlySorted l) (hk : hasNat k l = false) : strictlySorted (insertSorted k l) ∧ (insertSorted k l).length = l.length + 1 := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons a t ih =>
    simp only [hasNat] at hk; split at hk
    · cases hk
    · rename_i c; simp at c; obtain ⟨p, q⟩ := sd _ _ h; have r := ih q hk
      simp only [insertSorted]; split
      · rename_i d; exact ⟨⟨d, h⟩, rfl⟩
      · rename_i d; split
        · rename_i e; simp at e; omega
        · refine ⟨sc _ _ (fun x hx => ?_) r.1, by simp only [List.length_cons, r.2]⟩
          rcases im _ _ _ hx with e | e
          · omega
          · exact p x e
--nohint im
--nohint sd
--nohint sc
theorem al (b k : Nat) (l : List Nat) (h : allLt b l) (hk : k < b) : allLt b (insertSorted k l) := by
  induction l with
  | nil => exact ⟨hk, trivial⟩
  | cons a t ih => simp only [insertSorted]; (repeat' split)
                   · exact ⟨hk, h⟩
                   · exact h
                   · exact ⟨h.1, ih h.2⟩
theorem rk (k x : Nat) (l : List Nat) (h : x ∈ removeNat k l) : x ∈ l := by
  induction l with
  | nil => simp [removeNat] at h
  | cons a t ih => simp only [removeNat] at h; split at h <;> grind
theorem rd1 (k : Nat) (l : List Nat) (h : strictlySorted l) : strictlySorted (removeNat k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => obtain ⟨p, q⟩ := sd _ _ h; simp only [removeNat]; split
                   · exact q
                   · exact sc _ _ (fun x hx => p x (rk _ _ _ hx)) (ih q)
theorem ra (b k : Nat) (l : List Nat) (h : allLt b l) : allLt b (removeNat k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeNat]; split
                   · exact h.2
                   · exact ⟨h.1, ih h.2⟩
theorem rl (k : Nat) (l : List Nat) (h : hasNat k l = true) : (removeNat k l).length + 1 = l.length := by
  induction l with
  | nil => simp [hasNat] at h
  | cons a t ih => simp only [hasNat] at h; simp only [removeNat]; split at h
                   · rename_i c; simp only [c, if_true, List.length_cons]
                   · rename_i c; simp only [c, Bool.false_eq_true, if_false, List.length_cons, ih h]
--nohint rk

theorem step_ok (s : ArenaState) (op : ArenaOp) (h : ValidArena s) : ValidArena (stepArena s op) := by
  simp only [ValidArena] at h
  cases op <;> (try simp only [stepArena]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidArena]); (repeat' apply And.intro) <;> first | omega | grind [ValidArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl] | grind (splits := 20) [ValidArena, Option.isSome, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]) | ((skip) <;> grind [ValidArena, Option.isSome, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]) | (simp_all [Option.isSome]; grind [PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]) | grind (splits := 25) (ematch := 10) [ValidArena, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]))
theorem run_ok (ops : List ArenaOp) : ∀ s, ValidArena s → ValidArena (runArena s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (maxPages uPage kPage : Nat) : ValidArena (initArena maxPages uPage kPage) := by
  first | (simp [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]; done) | grind [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl] | (simp [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]; omega)
theorem reach_ok (maxPages uPage kPage : Nat) (ops : List ArenaOp) : ValidArena (runArena (initArena maxPages uPage kPage) ops) := run_ok ops _ (init_ok maxPages uPage kPage)
grind_pattern reach_ok => runArena (initArena maxPages uPage kPage) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]; done) | grind [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl] | (simp [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]; omega))
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · grind [ValidArena, stepArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]
  · (with_reducible apply run_ok; first | (simp [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]; done) | grind [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl] | (simp [ValidArena, initArena, PAGE_SIZE, GUARD_PAGES, hasNat, insertSorted, removeNat, strictlySorted, allLt, inArenaRange, inLowerGuard, inUpperGuard, userToKern, kernToUser, arenaBase, hasNat_iff, hasNat_f, hasNat_app, removeNat_hasNat_len, removeNat_mem, removeNat_len, removeNat_len0, removeNat_memne, allLt_cat, allLt_removeNat_p, allLt_mono, allLt_lt, allLt_gp, strictlySorted_so, strictlySorted_st, strictlySorted_sa, insertSorted_mem, hasNat_app_or, si, al, rd1, ra, rl]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
