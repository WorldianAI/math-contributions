/-
  AutoPrize (autoprize.org), problem linux-bpf-verifier-refstate-leak-fsm
  Accepted 2026-12-31, proof id 60126, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem removeRef_mem (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeRef k l) : x ∈ l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_len (k : Nat) (l : List Nat) (h : k ∈ l) : (removeRef k l).length + 1 = l.length := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_len0 (k : Nat) (l : List Nat) (h : k ∉ l) : removeRef k l = l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_memne (k : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hx : x ≠ k) : x ∈ removeRef k l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem allRefLt_cat (k : Nat) (l m : List Nat) : allRefLt k (l ++ m) ↔ allRefLt k l ∧ allRefLt k m := by
  induction l <;> first | grind [allRefLt] | grind (splits := 20) [allRefLt, Option.isSome]
theorem allRefLt_removeRef_p (k : Nat) (q : Nat) (l : List Nat) (h : allRefLt k l) : allRefLt k (removeRef q l) := by
  induction l <;> first | grind [allRefLt, removeRef] | grind (splits := 20) [allRefLt, removeRef, Option.isSome]
theorem allRefLt_mono (k j : Nat) (l : List Nat) (h : allRefLt k l) (hj : k ≤ j) : allRefLt j l := by
  induction l <;> first | grind [allRefLt] | grind (splits := 20) [allRefLt, Option.isSome]
theorem allRefLt_lt (k : Nat) (l : List Nat) (e : Nat) (h : allRefLt k l) (hm : e ∈ l) : e < k := by
  induction l <;> first | grind [allRefLt] | grind (splits := 20) [allRefLt, Option.isSome]
theorem removeRef_gm (id : Nat) (l : List Nat) (x : Nat) (h : x ∈ removeRef id l) : x ∈ l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_gk (id : Nat) (l : List Nat) (x : Nat) (h : x ∈ l) (hc : ¬(x == id)) : x ∈ removeRef id l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem allRefLt_gp (bound : Nat) (l : List Nat) : allRefLt bound l ↔ ∀ x ∈ l, (1 ≤ x ∧ x < bound) := by
  induction l <;> first | grind [allRefLt] | grind (splits := 20) [allRefLt, Option.isSome]
theorem hasRef_mt (k : Nat) (l : List Nat) : hasRef k l = true ↔ k ∈ l := by
  induction l <;> first | grind [hasRef] | grind (splits := 20) [hasRef, Option.isSome]
theorem refsDistinct_ha (k : Nat) (l : List Nat) (h : refsDistinct l) (h2 : hasRef k l = false) : refsDistinct (l ++ [k]) := by
  induction l <;> first | grind [hasRef, refsDistinct, hasRef_mt] | grind (splits := 20) [hasRef, refsDistinct, hasRef_mt, Option.isSome]
theorem removeRef_sub (k x : Nat) (l : List Nat) (h : x ∈ removeRef k l) : x ∈ l := by
  induction l <;> first | grind [removeRef] | grind (splits := 20) [removeRef, Option.isSome]
theorem removeRef_refsDistinct_hr (k : Nat) (l : List Nat) (h : refsDistinct l) : refsDistinct (removeRef k l) := by
  induction l <;> first | grind [removeRef, refsDistinct, hasRef_mt, removeRef_sub] | grind (splits := 20) [removeRef, refsDistinct, hasRef_mt, removeRef_sub, Option.isSome]
theorem removeRef_hasRef_z (k : Nat) (l : List Nat) (h : hasRef k l = false) : removeRef k l = l := by
  induction l <;> first | grind [removeRef, hasRef] | grind (splits := 20) [removeRef, hasRef, Option.isSome]
theorem removeRef_hasRef_r (k x : Nat) (l : List Nat) (h : hasRef x l = false) : hasRef x (removeRef k l) = false := by
  induction l <;> first | grind [removeRef, hasRef] | grind (splits := 20) [removeRef, hasRef, Option.isSome]
theorem refsDistinct_removeRef_u (k : Nat) (l : List Nat) (h : refsDistinct l) : refsDistinct (removeRef k l) := by
  induction l <;> first | grind [refsDistinct, removeRef, removeRef_hasRef_r] | grind (splits := 20) [refsDistinct, removeRef, removeRef_hasRef_r, Option.isSome]
theorem removeRef_hasRef_l (k : Nat) (l : List Nat) (h : refsDistinct l) (h2 : hasRef k l = true) : (removeRef k l).length + 1 = l.length := by
  induction l <;> first | grind [refsDistinct, removeRef, hasRef, removeRef_hasRef_z] | grind (splits := 20) [refsDistinct, removeRef, hasRef, removeRef_hasRef_z, Option.isSome]
theorem njx_hh {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) (x y : α) (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with g | g <;> rcases List.mem_cons.1 hy with k | k
    · rw [g, k]
    · exact absurd (by rw [← g, e]; exact List.mem_map_of_mem k) h.1
    · exact absurd (by rw [← k, ← e]; exact List.mem_map_of_mem g) h.1
    · exact ih h.2 g k
--w103
theorem al (l : List RegVal) (v : RegVal) : ∀ n, (setAt l n v).length = l.length ∧ (∀ m, n ≠ m → getReg (setAt l n v) m = getReg l m) ∧ ∀ x ∈ setAt l n v, x = v ∨ x ∈ l := by
  induction l with
  | nil => intro n; simp [setAt, getReg]
  | cons a t ih =>
    intro n; cases n with
    | zero => refine ⟨rfl, fun m hm => ?_, fun x hx => ?_⟩
              · cases m with
                | zero => exact absurd rfl hm
                | succ m => rfl
              · simp [setAt] at hx; rcases hx with e | e <;> simp [e]
    | succ n => obtain ⟨p, q, r⟩ := ih n; refine ⟨by simp [setAt, p], fun m hm => ?_, fun x hx => ?_⟩
                · cases m with
                  | zero => rfl
                  | succ m => have := q m (by omega); simpa [getReg, setAt] using this
                · simp only [setAt] at hx; rcases List.mem_cons.1 hx with e | e
                  · simp [e]
                  · rcases r x e with f | f <;> simp [f]
theorem a1 (l : List RegVal) (v : RegVal) (n : Nat) : (setAt l n v).length = l.length := (al l v n).1
theorem a2 (l : List RegVal) (v : RegVal) (n : Nat) (h : ¬ 10 ≤ n) (hs : getReg l 10 = .scalar) : getReg (setAt l n v) 10 = .scalar := by rw [(al l v n).2.1 10 (by omega), hs]
theorem gm (l : List RegVal) (n : Nat) : getReg l n = .scalar ∨ getReg l n ∈ l := by
  unfold getReg; by_cases h : n < l.length
  · right; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; simp
  · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
theorem gp (f : RegVal → RegVal) (l : List RegVal) (hf : f .scalar = .scalar) (h : getReg l 10 = .scalar) : getReg (l.map f) 10 = .scalar := by
  unfold getReg at *; rw [List.getD_eq_getElem?_getD] at *; rw [List.getElem?_map]; cases e : l[10]? <;> simp_all
theorem p1 (k : Nat) (l : List RegVal) (h : getReg l 10 = .scalar) : getReg (promoteNull k l) 10 = .scalar ∧ getReg (clearRefToNull k l) 10 = .scalar ∧ getReg (poisonRef k l) 10 = .scalar := ⟨gp _ _ rfl h, gp _ _ rfl h, gp _ _ rfl h⟩
theorem p2 (k : Nat) (l : List RegVal) : (promoteNull k l).length = l.length ∧ (clearRefToNull k l).length = l.length ∧ (poisonRef k l).length = l.length := by simp [promoteNull, clearRefToNull, poisonRef]
theorem hr (k : Nat) (l : List Nat) : hasRef k l = true ↔ k ∈ l := by simp [hasRef]
theorem hf (k : Nat) (l : List Nat) : hasRef k l = false ↔ k ∉ l := by rw [← hr]; simp
def OK (l : List Nat) (v : RegVal) : Prop := match v with
    | .ptrOrNull id | .ptrNonNull id => hasRef id l = true | _ => True
theorem nd (l : List Nat) (r : List RegVal) : noDanglingRegs l r ↔ ∀ v ∈ r, OK l v := Iff.rfl
theorem om (l m : List Nat) (v : RegVal) (h : ∀ x ∈ l, x ∈ m) (hv : OK l v) : OK m v := by
  cases v <;> simp only [OK, hr] at * <;> exact h _ hv
theorem n1 (s : VerifState) (n : Nat) (h : noDanglingRegs s.refs s.regs) : noDanglingRegs (s.refs ++ [s.nextRefId]) (setAt s.regs n (.ptrOrNull s.nextRefId)) := by
  rw [nd] at *; intro v hv; rcases (al _ _ _).2.2 v hv with e | e
  · rw [e]; simp [OK, hr]
  · exact om _ _ _ (fun x hx => by simp [hx]) (h v e)
theorem n2 (l : List Nat) (r : List RegVal) (a b : Nat) (h : noDanglingRegs l r) : noDanglingRegs l (setAt r a (getReg r b)) := by
  rw [nd] at *; intro v hv; rcases (al _ _ _).2.2 v hv with e | e
  · rcases gm r b with q | q
    · rw [e, q]; trivial
    · rw [e]; exact h _ q
  · exact h v e
theorem n3 (l : List Nat) (r : List RegVal) (k : Nat) (h : noDanglingRegs l r) : noDanglingRegs l (promoteNull k r) := by
  rw [nd] at *; intro v hv; obtain ⟨x, hx, e⟩ := List.mem_map.1 hv; have q := h x hx; rw [← e]
  cases x <;> dsimp only <;> (try exact q); split <;> exact q
theorem rm (k j : Nat) (l : List Nat) (h : j ∈ l) (hj : j ≠ k) : j ∈ removeRef k l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [removeRef]; split <;> rcases List.mem_cons.1 h with e | e
                   · rename_i c; simp at c; omega
                   · exact e
                   · simp [e]
                   · simp [ih e]
theorem rs (k : Nat) (l : List Nat) : ∀ x ∈ removeRef k l, x ∈ l := by
  induction l with
  | nil => simp [removeRef]
  | cons a t ih => intro x hx; simp only [removeRef] at hx; split at hx <;> grind
theorem n4 (l : List Nat) (r : List RegVal) (k : Nat) (h : noDanglingRegs l r) : noDanglingRegs (removeRef k l) (clearRefToNull k r) := by
  rw [nd] at *; intro v hv; obtain ⟨x, hx, e⟩ := List.mem_map.1 hv; have q := h x hx; rw [← e]
  cases x <;> dsimp only <;> (try trivial) <;> split <;> first | trivial | (rename_i c; simp only [OK, hr] at *; exact rm _ _ _ q (by simpa using c))
theorem n5 (l : List Nat) (r : List RegVal) (k : Nat) (h : noDanglingRegs l r) : noDanglingRegs (removeRef k l) (poisonRef k r) := by
  rw [nd] at *; intro v hv; obtain ⟨x, hx, e⟩ := List.mem_map.1 hv; have q := h x hx; rw [← e]
  cases x <;> dsimp only <;> (try trivial) <;> split <;> first | trivial | (rename_i c; simp only [OK, hr] at *; exact rm _ _ _ q (by simpa using c))
theorem lb (n : Nat) (l : List Nat) (h : allRefLt n l) : ∀ x ∈ l, 1 ≤ x ∧ x < n := by
  induction l with
  | nil => simp
  | cons a t ih => intro x hx; rcases List.mem_cons.1 hx with e | e
                   · rw [e]; exact ⟨h.1, h.2.1⟩
                   · exact ih h.2.2 x e
theorem lc (n : Nat) (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x ∧ x < n) : allRefLt n l := by
  induction l with
  | nil => trivial
  | cons a t ih => have := h a (by simp); exact ⟨this.1, this.2, ih (fun x hx => h x (by simp [hx]))⟩
theorem l1 (n : Nat) (l : List Nat) (h : allRefLt n l) (hn : 1 ≤ n) : allRefLt (n + 1) (l ++ [n]) := by
  refine lc _ _ (fun x hx => ?_); rcases List.mem_append.1 hx with e | e
  · have := lb _ _ h x e; omega
  · simp at e; omega
theorem l2 (n k : Nat) (l : List Nat) (h : allRefLt n l) : allRefLt n (removeRef k l) := lc _ _ (fun x hx => lb _ _ h x (rs _ _ x hx))
theorem da (l : List Nat) (n : Nat) (h : refsDistinct l) (hn : n ∉ l) : refsDistinct (l ++ [n]) := by
  induction l with
  | nil => exact ⟨rfl, trivial⟩
  | cons a t ih => have q := h.1; simp only [hf, List.mem_cons, not_or] at q hn; refine ⟨(hf _ _).2 ?_, ih h.2 hn.2⟩; intro e; rcases List.mem_append.1 e with r | r
                   · exact q r
                   · simp at r; omega
theorem d1 (l : List Nat) (n : Nat) (h : refsDistinct l) (hn : allRefLt n l) : refsDistinct (l ++ [n]) := da _ _ h (fun e => by have := lb _ _ hn n e; omega)
theorem d2 (l : List Nat) (k : Nat) (h : refsDistinct l) : refsDistinct (removeRef k l) := by
  induction l with
  | nil => exact h
  | cons a t ih => simp only [removeRef]; split
                   · exact h.2
                   · refine ⟨(hf _ _).2 (fun e => (hf _ _).1 h.1 (rs _ _ _ e)), ih h.2⟩
theorem ln (k : Nat) (l : List Nat) (h : hasRef k l = true) : (removeRef k l).length + 1 = l.length := by
  rw [hr] at h; induction l with
  | nil => simp at h
  | cons a t ih => simp only [removeRef]; split
                   · rfl
                   · rename_i c; simp at c; simp [ih ((List.mem_cons.1 h).resolve_left (fun e => c e.symm))]
--nohint al
--nohint gm
--nohint gp
--nohint hr
--nohint hf
--nohint OK
--nohint nd
--nohint om
--nohint rm
--nohint rs
--nohint lb
--nohint lc
--nohint da



set_option maxHeartbeats 0 in
theorem step_ok (s : VerifState) (op : VerifOp) (h : ValidVerif s) : ValidVerif (stepVerif s op) := by
  simp only [ValidVerif] at h
  cases op <;> (try simp only [stepVerif]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidVerif]); (repeat' apply And.intro)))
  · grind [setAt, noDanglingRegs, a1]
  · grind [getReg, setAt, noDanglingRegs, a1, a2]
  · omega
  · grind [refsDistinct, noDanglingRegs, refsDistinct_ha, removeRef_refsDistinct_hr, refsDistinct_removeRef_u, removeRef_hasRef_l, d1, d2]
  · grind [allRefLt, noDanglingRegs, allRefLt_cat, allRefLt_mono, allRefLt_lt, allRefLt_gp, l1]
  · grind [setAt, hasRef, noDanglingRegs, hasRef_mt, a1, n1]
  · grind [noDanglingRegs]
  · grind [noDanglingRegs]
  · grind [getReg, setAt, noDanglingRegs, a1, a2]
  · grind [getReg, setAt, noDanglingRegs, a1, a2]
  · omega
  · grind [refsDistinct, noDanglingRegs]
  · grind [allRefLt, noDanglingRegs, allRefLt_cat, allRefLt_mono, allRefLt_lt, allRefLt_gp, l1]
  · grind [getReg, setAt, hasRef, noDanglingRegs, hasRef_mt, a1, a2, n1, n2]
  · grind [noDanglingRegs]
  · omega
  · grind [getReg, promoteNull, noDanglingRegs]
  · grind [getReg, promoteNull, noDanglingRegs]
  · omega
  · grind [getReg, refsDistinct, noDanglingRegs]
  · grind [getReg, allRefLt, noDanglingRegs, allRefLt_cat, allRefLt_mono, allRefLt_lt, allRefLt_gp, l1]
  · grind [getReg, promoteNull, hasRef, noDanglingRegs, hasRef_mt, n3]
  · grind [getReg, noDanglingRegs]
  · omega
  · grind [getReg, clearRefToNull, hasRef, noDanglingRegs, hasRef_mt]
  · grind [getReg, clearRefToNull, hasRef, noDanglingRegs, hasRef_mt]
  · omega
  · grind [getReg, hasRef, removeRef, refsDistinct, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, d2, ln]
  · grind [getReg, hasRef, removeRef, allRefLt, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, l1, l2, ln]
  · grind [getReg, clearRefToNull, hasRef, removeRef, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, n4, ln]
  · grind [getReg, hasRef, removeRef, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, ln]
  · grind [getReg, hasRef, removeRef, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, ln]
  · grind [getReg, poisonRef, hasRef, noDanglingRegs, hasRef_mt]
  · grind [getReg, poisonRef, hasRef, noDanglingRegs, hasRef_mt]
  · omega
  · grind [getReg, hasRef, removeRef, refsDistinct, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, d2, ln]
  · grind [getReg, hasRef, removeRef, allRefLt, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, l1, l2, ln]
  · grind [getReg, poisonRef, hasRef, removeRef, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, n5, ln]
  · grind [getReg, hasRef, removeRef, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, ln]
  · grind [getReg, hasRef, removeRef, noDanglingRegs, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, removeRef_gm, removeRef_gk, hasRef_mt, removeRef_sub, removeRef_hasRef_z, removeRef_hasRef_r, ln]
  · omega
  · grind [getReg, noDanglingRegs]
  · omega
  · grind [refsDistinct, noDanglingRegs]
  · grind [allRefLt, noDanglingRegs, allRefLt_cat, allRefLt_mono, allRefLt_lt, allRefLt_gp, l1]
  · grind [hasRef, noDanglingRegs, hasRef_mt]
  · grind [noDanglingRegs]
  · omega
theorem run_ok (ops : List VerifOp) : ∀ s, ValidVerif s → ValidVerif (runVerif s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidVerif (initVerif ) := by
  first | (simp [ValidVerif, initVerif, getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; done) | grind [ValidVerif, initVerif, getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln] | (simp [ValidVerif, initVerif, getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; omega)
theorem reach_ok  (ops : List VerifOp) : ValidVerif (runVerif (initVerif ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runVerif (initVerif ) ops

theorem rx (k : Nat) (l : List Nat) (h : refsDistinct l) : hasRef k (removeRef k l) = false := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [removeRef]; split
                   · rename_i c; simp at c; subst c; exact h.1
                   · rename_i c; simp at c; rw [hf]; intro q; rcases List.mem_cons.1 q with g | g
                     · exact c g.symm
                     · exact (hf _ _).1 (ih h.2) g
theorem np (k : Nat) (r : List RegVal) : (∀ v ∈ poisonRef k r, v ≠ .ptrOrNull k ∧ v ≠ .ptrNonNull k) ∧ (∀ v ∈ clearRefToNull k r, v ≠ .ptrOrNull k ∧ v ≠ .ptrNonNull k) := by
  constructor <;> intro v hv <;> obtain ⟨x, hx, e⟩ := List.mem_map.1 hv <;> cases x <;> dsimp only at e <;> (try split at e) <;> subst e <;> simp_all
theorem rl (s : VerifState) (r k : Nat) (h : s.exited = false) (h1 : getReg s.regs r = .ptrNonNull k) (h2 : hasRef k s.refs = true) : (stepVerif s (.release r)).refs = removeRef k s.refs ∧ (stepVerif s (.release r)).regs = poisonRef k s.regs := by simp [stepVerif, h, h1, h2]
theorem nl (s : VerifState) (r k : Nat) (h : s.exited = false) (h1 : getReg s.regs r = .ptrOrNull k) (h2 : hasRef k s.refs = true) : (stepVerif s (.nullCheckNull r)).refs = removeRef k s.refs ∧ (stepVerif s (.nullCheckNull r)).regs = clearRefToNull k s.regs := by simp [stepVerif, h, h1, h2]
--nohint rx
--nohint np
--nohint rl
--nohint nl
theorem fz (ops : List VerifOp) : ∀ s : VerifState, s.exited = true → runVerif s ops = s := by
  induction ops with
  | nil => intro s _; rfl
  | cons a t ih => intro s h; have e : stepVerif s a = s := by cases a <;> simp [stepVerif, h]
                   simp only [runVerif, e]; exact ih s h
--nohint fz

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidVerif, initVerif, getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; done) | grind [ValidVerif, initVerif, getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln] | (simp [ValidVerif, initVerif, getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; omega))
  · rename_i s r k hv h h1 h2
    rw [(rl s r k h h1 h2).1]; exact rx _ _ hv.2.2.2.1
  · rename_i s r k hv h h1 h2 v h3 h4
    rw [(rl s r k h h1 h2).2] at h3; exact ((np _ _).1 v h3).1 h4
  · rename_i s r k hv h h1 h2 v h3 h4
    rw [(rl s r k h h1 h2).2] at h3; exact ((np _ _).1 v h3).2 h4
  · (simp_all [getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, initVerif, stepVerif, runVerif, ValidVerif, verifWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; done)
  · rename_i s r k hv h h1 h2
    rw [(nl s r k h h1 h2).1]; exact rx _ _ hv.2.2.2.1
  · rename_i s r k hv h h1 h2 v h3 h4
    rw [(nl s r k h h1 h2).2] at h3; exact ((np _ _).2 v h3).1 h4
  · rename_i s r k hv h h1 h2 v h3 h4
    rw [(nl s r k h h1 h2).2] at h3; exact ((np _ _).2 v h3).2 h4
  · (simp_all [getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, initVerif, stepVerif, runVerif, ValidVerif, verifWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; done)
  · grind [ValidVerif, stepVerif, getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]
  · (simp_all [getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, initVerif, stepVerif, runVerif, ValidVerif, verifWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; done)
  · (simp_all [getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, initVerif, stepVerif, runVerif, ValidVerif, verifWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; done)
  · (simp_all [getReg, setAt, promoteNull, clearRefToNull, poisonRef, hasRef, removeRef, refsDistinct, allRefLt, noDanglingRegs, noRegHoldsRef, initVerif, stepVerif, runVerif, ValidVerif, verifWitnessOps, removeRef_mem, removeRef_len, removeRef_len0, removeRef_memne, allRefLt_cat, allRefLt_removeRef_p, allRefLt_mono, allRefLt_lt, removeRef_gm, removeRef_gk, allRefLt_gp, hasRef_mt, refsDistinct_ha, removeRef_sub, removeRef_refsDistinct_hr, removeRef_hasRef_z, removeRef_hasRef_r, refsDistinct_removeRef_u, removeRef_hasRef_l, a1, a2, p1, p2, n1, n2, n3, n4, n5, l1, l2, d1, d2, ln]; done)
  · exact fz _ _ (by assumption)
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
  · decide +kernel
  · decide +kernel
