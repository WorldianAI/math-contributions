/-
  AutoPrize (autoprize.org), problem linux-bpf-queue-stack-ring-exist-cons-law
  Accepted 2026-12-31, proof id 60220, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
--auto
def C (h t n : Nat) : Nat := (t + n - h) % n
theorem ct (h t n : Nat) (a : h < n) (b : t < n) : (h ≤ t ∧ C h t n = t - h) ∨ (t < h ∧ C h t n = t + n - h) := by
  unfold C; by_cases c : h ≤ t
  · left; refine ⟨c, ?_⟩; rw [show t + n - h = (t - h) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · right; exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
theorem su (x n : Nat) (a : x < n) : (x + 1 = n ∧ (x + 1) % n = 0) ∨ (x + 1 < n ∧ (x + 1) % n = x + 1) := by
  by_cases c : x + 1 = n
  · left; refine ⟨c, ?_⟩; rw [c, Nat.mod_self]
  · right; exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
theorem pr (x n : Nat) (a : x < n) : (x = 0 ∧ (x + n - 1) % n = n - 1) ∨ (0 < x ∧ (x + n - 1) % n = x - 1) := by
  by_cases c : x = 0
  · left; refine ⟨c, ?_⟩; rw [c, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · right; refine ⟨by omega, ?_⟩; rw [show x + n - 1 = (x - 1) + n by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
theorem c1 (h t n : Nat) (a : h < n) (b : t < n) (p : 0 < C h t n) : C ((h + 1) % n) t n + 1 = C h t n := by
  have q := ct h t n a b; have r := su h n a; have m : (h + 1) % n < n := Nat.mod_lt _ (by omega); have z := ct _ t n m b; omega
theorem c2 (h t n : Nat) (a : h < n) (b : t < n) (p : C h t n < n - 1) : C h ((t + 1) % n) n = C h t n + 1 := by
  have q := ct h t n a b; have r := su t n b; have m : (t + 1) % n < n := Nat.mod_lt _ (by omega); have z := ct h _ n a m; omega
theorem c3 (h t n : Nat) (a : h < n) (b : t < n) (p : 0 < C h t n) : C ((h + 1) % n) ((t + 1) % n) n = C h t n := by
  have m : (h + 1) % n < n := Nat.mod_lt _ (by omega); have q := c1 h t n a b p; have l : C h t n < n := Nat.mod_lt _ (by omega)
  have := c2 _ t n m b (by omega); omega
theorem c4 (h t n : Nat) (a : h < n) (b : t < n) (p : 0 < C h t n) : C h ((t + n - 1) % n) n + 1 = C h t n ∧ (h + (C h t n - 1)) % n = (t + n - 1) % n := by
  have q := ct h t n a b; have r := pr t n b; have m : (t + n - 1) % n < n := Nat.mod_lt _ (by omega); have z := ct h _ n a m
  refine ⟨by omega, ?_⟩; rcases q with q | q
  · rw [show h + (C h t n - 1) = t - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show h + (C h t n - 1) = t + n - 1 by omega]
def E (l : List Nat) (h n c : Nat) : List Nat := (List.range c).map (fun i => l.getD ((h + i) % n) 0)
theorem e1 (l : List Nat) (h n c : Nat) : E l h n (c + 1) = l.getD (h % n) 0 :: E l ((h + 1) % n) n c := by
  unfold E; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
  refine List.map_congr_left (fun i _ => ?_); show l.getD ((h + (i + 1)) % n) 0 = _
  rw [Nat.mod_add_mod, show h + (i + 1) = h + 1 + i by omega]
theorem e2 (l : List Nat) (h n c : Nat) : E l h n (c + 1) = E l h n c ++ [l.getD ((h + c) % n) 0] := by
  unfold E; rw [List.range_succ, List.map_append]; rfl
theorem e3 (l : List Nat) (h n : Nat) (t v : Nat) (a : h < n) (b : l.length = n) (e : (h + (n - 1)) % n = t) : E (l.set t v) h n (n - 1) = E l h n (n - 1) := by
  unfold E; refine List.map_congr_left (fun i m => ?_); have m := List.mem_range.1 m
  have z : t ≠ (h + i) % n := by
    subst e; have p1 : ∀ x, x < n → (h + x) % n = if h + x < n then h + x else h + x - n := by
      intro x hx; split
      · exact Nat.mod_eq_of_lt (by assumption)
      · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [p1 _ (by omega), p1 i (by omega)]; repeat' split
    all_goals omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne z]
theorem e4 (l : List Nat) (h n t v : Nat) (a : h < n) (n2 : 2 ≤ n) (b : l.length = n) (e : (h + (n - 1)) % n = t) : E (l.set t v) ((h + 1) % n) n (n - 1) = (E l h n (n - 1)).drop 1 ++ [v] := by
  have p := e1 (l.set t v) h n (n - 1); rw [e2, e3 l h n t v a b e, e] at p
  have q : (l.set t v).getD t 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [b, ← e]; exact Nat.mod_lt _ (by omega))]; rfl
  rw [q, show n - 1 = (n - 2) + 1 by omega, e1, List.cons_append] at p
  rw [show n - 1 = (n - 2) + 1 by omega, e1 l]; exact (List.cons.inj p).2.symm
theorem rc (s : RingMap) : ringCount s = C s.head s.tail (s.maxEntries + 1) := rfl
theorem re (s : RingMap) : ringElements s = E s.slots s.head (s.maxEntries + 1) (C s.head s.tail (s.maxEntries + 1)) := rfl
theorem pq (s : RingMap) (h : ValidRing s) (k : s.kind = .queue) (p : 0 < ringCount s) : peekRing s = (ringElements s).head? ∧ (popRing s).2 = (ringElements s).head? ∧ ringElements (popRing s).1 = (ringElements s).drop 1 := by
  have h3 : s.head < s.maxEntries + 1 := h.2.2.1
  have q := c1 _ _ _ h3 h.2.2.2.1 p
  have x : ringElements s = s.slots.getD s.head 0 :: E s.slots ((s.head + 1) % (s.maxEntries + 1)) (s.maxEntries + 1) (C ((s.head + 1) % (s.maxEntries + 1)) s.tail (s.maxEntries + 1)) := by
    rw [re, ← q, e1, Nat.mod_eq_of_lt h3]
  have z : ¬ (ringCount s == 0) = true := by simp only [beq_iff_eq]; omega
  simp only [peekRing, popRing, if_neg z, k]; rw [x]; exact ⟨rfl, rfl, rfl⟩
theorem pz (s : RingMap) (h : ValidRing s) (k : s.kind = .stack) (p : 0 < ringCount s) : peekRing s = (ringElements s).getLast? ∧ (popRing s).2 = (ringElements s).getLast? ∧ ringElements (popRing s).1 = (ringElements s).dropLast := by
  have h3 : s.head < s.maxEntries + 1 := h.2.2.1
  obtain ⟨q, r⟩ := c4 _ _ _ h3 h.2.2.2.1 p; rw [← q, Nat.add_sub_cancel] at r
  have x : ringElements s = E s.slots s.head (s.maxEntries + 1) (C s.head ((s.tail + (s.maxEntries + 1) - 1) % (s.maxEntries + 1)) (s.maxEntries + 1)) ++ [s.slots.getD ((s.tail + (s.maxEntries + 1) - 1) % (s.maxEntries + 1)) 0] := by
    rw [re, ← q, e2, r]
  have z : ¬ (ringCount s == 0) = true := by simp only [beq_iff_eq]; omega
  simp only [peekRing, popRing, if_neg z, k]; rw [x, List.getLast?_concat, List.dropLast_concat]; exact ⟨rfl, rfl, rfl⟩
theorem px (s : RingMap) (v : Nat) (h : ValidRing s) (p : ringCount s = s.maxEntries) : pushRing s v false = (s, false) ∧ (pushRing s v true).2 = true ∧ ringCount (pushRing s v true).1 = s.maxEntries ∧ (pushRing s v true).1.overwritten = s.overwritten + 1 ∧ (pushRing s v true).1.totalPushed = s.totalPushed + 1 ∧ ringElements (pushRing s v true).1 = (ringElements s).drop 1 ++ [v] := by
  have h1 := h.1; have h3 : s.head < s.maxEntries + 1 := h.2.2.1; have h4 : s.tail < s.maxEntries + 1 := h.2.2.2.1
  have p' : C s.head s.tail (s.maxEntries + 1) = s.maxEntries := p
  have q := c3 _ _ _ h3 h4 (by omega); have z : ¬ ringCount s < s.maxEntries := by omega
  have e : (s.head + (s.maxEntries + 1 - 1)) % (s.maxEntries + 1) = s.tail := by
    rcases ct _ _ _ h3 h4 with g | g
    · rw [show s.head + (s.maxEntries + 1 - 1) = s.tail by omega]; exact Nat.mod_eq_of_lt h4
    · rw [show s.head + (s.maxEntries + 1 - 1) = s.tail + (s.maxEntries + 1) by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt h4
  have w := e4 s.slots s.head (s.maxEntries + 1) s.tail v h3 (by omega) h.2.1 e
  simp only [pushRing, if_neg z]; refine ⟨rfl, rfl, q.trans p', rfl, rfl, ?_⟩
  show E (s.slots.set s.tail v) ((s.head + 1) % (s.maxEntries + 1)) (s.maxEntries + 1) (C ((s.head + 1) % (s.maxEntries + 1)) ((s.tail + 1) % (s.maxEntries + 1)) (s.maxEntries + 1)) = _
  rw [re, q, p']; exact w
theorem step_ok (s : RingMap) (op : RingOp) (h : ValidRing s) : ValidRing (stepRing s op) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h3' : s.head < s.maxEntries + 1 := h3; have h4' : s.tail < s.maxEntries + 1 := h4
  have ml : ∀ x, x % (s.maxEntries + 1) < s.maxEntries + 1 := fun x => Nat.mod_lt _ (Nat.succ_pos _)
  have h5' : C s.head s.tail (s.maxEntries + 1) + s.popped + s.overwritten = s.totalPushed := h5
  cases op with
  | push v e =>
    simp only [stepRing, pushRing]; split
    · rename_i c; refine ⟨h1, List.length_set.trans h2, h3, ml _, ?_⟩
      have q := c2 _ _ _ h3' h4' (show C s.head s.tail (s.maxEntries + 1) < s.maxEntries + 1 - 1 from c)
      show C s.head ((s.tail + 1) % (s.maxEntries + 1)) (s.maxEntries + 1) + s.popped + s.overwritten = s.totalPushed + 1; omega
    · rename_i c; have c : ¬ C s.head s.tail (s.maxEntries + 1) < s.maxEntries := c
      split
      · refine ⟨h1, List.length_set.trans h2, ml _, ml _, ?_⟩; have q := c3 _ _ _ h3' h4' (by omega)
        show C ((s.head + 1) % (s.maxEntries + 1)) ((s.tail + 1) % (s.maxEntries + 1)) (s.maxEntries + 1) + s.popped + (s.overwritten + 1) = s.totalPushed + 1; omega
      · exact ⟨h1, h2, h3, h4, h5⟩
  | pop =>
    simp only [stepRing, popRing]; split
    · exact ⟨h1, h2, h3, h4, h5⟩
    · rename_i c; have c : ¬ C s.head s.tail (s.maxEntries + 1) = 0 := fun e => c (by rw [rc, e]; rfl)
      split
      · refine ⟨h1, h2, ml _, h4, ?_⟩; have q := c1 _ _ _ h3' h4' (by omega)
        show C ((s.head + 1) % (s.maxEntries + 1)) s.tail (s.maxEntries + 1) + (s.popped + 1) + s.overwritten = s.totalPushed; omega
      · refine ⟨h1, h2, h3, ml _, ?_⟩; have q := (c4 _ _ _ h3' h4' (by omega)).1
        show C s.head ((s.tail + (s.maxEntries + 1) - 1) % (s.maxEntries + 1)) (s.maxEntries + 1) + (s.popped + 1) + s.overwritten = s.totalPushed; omega
--nohint C
--nohint ct
--nohint su
--nohint pr
--nohint c1
--nohint c2
--nohint c3
--nohint c4
--nohint E
--nohint e1
--nohint e2
--nohint e3
--nohint e4
--nohint rc
--nohint re
--nohint pq
--nohint pz
--nohint px
--nohint



theorem run_ok (ops : List RingOp) : ∀ s, ValidRing s → ValidRing (runRing s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (kind : MapKind) (maxEntries : Nat) : ValidRing (initRing kind maxEntries) := by
  first | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; done) | grind [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing] | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; omega)
theorem reach_ok (kind : MapKind) (maxEntries : Nat) (ops : List RingOp) : ValidRing (runRing (initRing kind maxEntries) ops) := run_ok ops _ (init_ok kind maxEntries)
grind_pattern reach_ok => runRing (initRing kind maxEntries) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; done) | grind [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing] | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; omega))
  · rename_i s h k p; exact (pq s h k p).1
  · rename_i s h k p; exact (pq s h k p).2.1
  · rename_i s h k p; exact (pq s h k p).2.2
  · rename_i s h k p; exact (pz s h k p).1
  · rename_i s h k p; exact (pz s h k p).2.1
  · rename_i s h k p; exact (pz s h k p).2.2
  · rename_i s v h p; exact (px s v h p).1
  · rename_i s v h p; exact (px s v h p).2.1
  · rename_i s v h p; exact (px s v h p).2.2.1
  · rename_i s v h p; exact (px s v h p).2.2.2.1
  · rename_i s v h p; exact (px s v h p).2.2.2.2.1
  · rename_i s v h p; exact (px s v h p).2.2.2.2.2
  · (with_reducible apply run_ok; first | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; done) | grind [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing] | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; done) | grind [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing] | (simp [ValidRing, initRing, ringSize, ringCount, ringElements, peekRing, pushRing, popRing]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
