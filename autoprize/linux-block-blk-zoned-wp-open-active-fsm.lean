/-
  AutoPrize (autoprize.org), problem linux-block-blk-zoned-wp-open-active-fsm
  Accepted 2026-12-31, proof id 59736, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findZone_mem (k : Nat) (l : List Zone) (e : Zone) (h : findZone k l = some e) : e ∈ l ∧ e.id = k := by
  induction l <;> first | grind [findZone] | grind (splits := 20) [findZone, Option.isSome]
theorem findZone_none (k : Nat) (l : List Zone) (h : findZone k l = none) : ∀ e ∈ l, e.id ≠ k := by
  induction l <;> first | grind [findZone] | grind (splits := 20) [findZone, Option.isSome]
theorem findZone_isNone (k : Nat) (l : List Zone) (h : (findZone k l).isSome = false) : findZone k l = none := by
  induction l <;> first | grind [findZone, Option.isSome] | grind (splits := 20) [findZone, Option.isSome, Option.isSome]
theorem replaceZone_len_le (zid : Nat) (nz : Zone) (l : List Zone) : (replaceZone zid nz l).length ≤ l.length := by
  induction l <;> first | grind [replaceZone] | grind (splits := 20) [replaceZone, Option.isSome]
theorem replaceZone_len_eq (zid : Nat) (nz : Zone) (l : List Zone) : (replaceZone zid nz l).length = l.length := by
  induction l <;> first | grind [replaceZone] | grind (splits := 20) [replaceZone, Option.isSome]
theorem findZone_gs (zid : Nat) (l : List Zone) (x : Zone) (h : findZone zid l = some x) : x ∈ l ∧ (x.id == zid) := by
  induction l <;> first | grind [findZone] | grind (splits := 20) [findZone, Option.isSome]
theorem findZone_gn (zid : Nat) (l : List Zone) (h : findZone zid l = none) : ∀ x ∈ l, ¬(x.id == zid) := by
  induction l <;> first | grind [findZone] | grind (splits := 20) [findZone, Option.isSome]
theorem fm (k : Nat) (l : List Zone) (e : Zone) (h : findZone k l = some e) : e ∈ l ∧ e.id = k := by
  induction l with
  | nil => simp [findZone] at h
  | cons a t ih => simp only [findZone] at h; split at h
                   · rename_i c; cases h; simp at c; exact ⟨by simp, c⟩
                   · obtain ⟨p, q⟩ := ih h; exact ⟨by simp [p], q⟩
theorem rm (k : Nat) (n x : Zone) (l : List Zone) (h : x ∈ replaceZone k n l) : x = n ∨ x ∈ l := by
  induction l with
  | nil => simp [replaceZone] at h
  | cons a t ih => simp only [replaceZone] at h; split at h <;> grind
theorem ct (k : Nat) (n e : Zone) (l : List Zone) (h : findZone k l = some e) : countOpen (replaceZone k n l) + (if isOpen e.cond then 1 else 0) = countOpen l + (if isOpen n.cond then 1 else 0) ∧ countActive (replaceZone k n l) + (if isActive e.cond then 1 else 0) = countActive l + (if isActive n.cond then 1 else 0) := by
  induction l with
  | nil => simp [findZone] at h
  | cons a t ih =>
    simp only [findZone] at h; simp only [replaceZone]; split at h
    · rename_i c; cases h; simp only [c, if_true, countOpen, countActive, List.filter_cons]
      constructor <;> (split <;> split <;> simp)
    · rename_i c; have := ih h; simp only [c, Bool.false_eq_true, if_false]; simp only [countOpen, countActive, List.filter_cons] at this ⊢
      constructor <;> (split <;> (try simp only [List.length_cons]) <;> omega)
theorem key (s : ZonedState) (k w : Nat) (z : Zone) (nc : ZoneCond) (hv : ValidZoned s) (hf : findZone k s.zones = some z) (hn : ValidZone s.zoneSize { z with wp := w, cond := nc }) (ho : isOpen nc = true → isOpen z.cond = true ∨ countOpen s.zones < s.maxOpen) (ha : isActive nc = true → isActive z.cond = true ∨ countActive s.zones < s.maxActive) : countOpen (replaceZone k { z with wp := w, cond := nc } s.zones) ≤ s.maxOpen ∧ countActive (replaceZone k { z with wp := w, cond := nc } s.zones) ≤ s.maxActive ∧ ∀ x ∈ replaceZone k { z with wp := w, cond := nc } s.zones, ValidZone s.zoneSize x := by
  have c := ct k { z with wp := w, cond := nc } z _ hf; have h1 := hv.2.2.2.1; have h2 := hv.2.2.2.2.1; dsimp only at c
  refine ⟨?_, ?_, ?_⟩
  · by_cases a : isOpen nc = true
    · rcases ho a with b | b <;> simp only [a, b, if_true] at c <;> (try split at c) <;> omega
    · simp only [a, Bool.false_eq_true, if_false] at c; omega
  · by_cases a : isActive nc = true
    · rcases ha a with b | b <;> simp only [a, b, if_true] at c <;> (try split at c) <;> omega
    · simp only [a, Bool.false_eq_true, if_false] at c; omega
  · intro x hx; rcases rm _ _ _ _ hx with q | q
    · rw [q]; exact hn
    · exact hv.2.2.2.2.2 x q
theorem step_ok (s : ZonedState) (op : ZonedOp) (h : ValidZoned s) : ValidZoned (stepZoned s op) := by
  cases op with
  | explicitOpen k =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact h
    | some z =>
      have g := h.2.2.2.2.2 z (fm _ _ _ hf).1; have K := key s k z.wp z .expOpen h hf
      have h0 := h
      cases hc : z.cond <;> simp only [stepZoned, hf, hc] <;> (try split) <;> grind [ValidZoned, ValidZone, isOpen, isActive]
  | writeSeq k n =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact h
    | some z =>
      have g := h.2.2.2.2.2 z (fm _ _ _ hf).1; have K := key s k (z.start + s.zoneSize) z .full h hf
      have K1 := key s k (z.wp + n) z .expOpen h hf; have K2 := key s k (z.wp + n) z .impOpen h hf
      cases hc : z.cond <;> simp only [stepZoned, hf, hc] <;> (repeat' split) <;> grind [ValidZoned, ValidZone, isOpen, isActive]
  | closeZone k =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact h
    | some z =>
      have g := h.2.2.2.2.2 z (fm _ _ _ hf).1; have K := key s k z.wp z .empty h hf; have K1 := key s k z.wp z .closed h hf
      cases hc : z.cond <;> simp only [stepZoned, hf, hc] <;> (repeat' split) <;> grind [ValidZoned, ValidZone, isOpen, isActive]
  | finishZone k =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact h
    | some z =>
      have g := h.2.2.2.2.2 z (fm _ _ _ hf).1; have K := key s k (z.start + s.zoneSize) z .full h hf
      cases hc : z.cond <;> simp only [stepZoned, hf, hc] <;> (repeat' split) <;> grind [ValidZoned, ValidZone, isOpen, isActive]
  | resetZone k =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact h
    | some z =>
      have g := h.2.2.2.2.2 z (fm _ _ _ hf).1; have K := key s k z.start z .empty h hf
      cases hc : z.cond <;> simp only [stepZoned, hf, hc] <;> (repeat' split) <;> grind [ValidZoned, ValidZone, isOpen, isActive]
theorem fz (k j : Nat) (n e : Zone) (l : List Zone) (h : findZone k l = some e) (hn : n.id = k) : findZone j (replaceZone k n l) = if j = k then some n else findZone j l := by
  induction l with
  | nil => simp [findZone] at h
  | cons a t ih =>
    simp only [findZone] at h; simp only [replaceZone]; split at h
    · rename_i c; simp only [c, if_true, findZone]; simp at c; rw [hn, c]
      by_cases q : j = k
      · simp [q]
      · simp [q, Ne.symm q]
    · rename_i c; simp only [c, Bool.false_eq_true, if_false, findZone, ih h]; simp at c
      by_cases q : j = k
      · simp [q, c]
      · simp [q]
theorem wz (j k : Nat) (l : List Zone) (z e n : Zone) (hj : findZone j l = some z) (hf : findZone k l = some e) (hn : n.id = e.id) (hw : e.wp ≤ n.wp) : ∃ z1, findZone j (replaceZone k n l) = some z1 ∧ z.wp ≤ z1.wp := by
  rw [fz k j n e l hf (hn.trans (fm _ _ _ hf).2)]; split
  · rename_i q; rw [q, hf] at hj; cases hj; exact ⟨n, rfl, hw⟩
  · exact ⟨z, hj, Nat.le_refl _⟩
theorem wst (s : ZonedState) (o : ZonedOp) (j : Nat) (z : Zone) (h : ValidZoned s) (ho : ∀ k, o ≠ .resetZone k) (hj : findZone j s.zones = some z) : ∃ z1, findZone j (stepZoned s o).zones = some z1 ∧ z.wp ≤ z1.wp := by
  have g := h.2.2.2.2.2 z (fm _ _ _ hj).1
  cases o with
  | resetZone k => exact absurd rfl (ho k)
  | explicitOpen k =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact ⟨z, hj, Nat.le_refl _⟩
    | some e =>
      have ge := h.2.2.2.2.2 e (fm _ _ _ hf).1; have g2 := ge.2.1
      simp only [stepZoned, hf]; (repeat' split) <;> first | exact ⟨z, hj, Nat.le_refl _⟩ | exact wz _ _ _ _ _ _ hj hf rfl (by dsimp only; omega)
  | writeSeq k n =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact ⟨z, hj, Nat.le_refl _⟩
    | some e =>
      have ge := h.2.2.2.2.2 e (fm _ _ _ hf).1; have g2 := ge.2.1
      simp only [stepZoned, hf]; (repeat' split) <;> first | exact ⟨z, hj, Nat.le_refl _⟩ | exact wz _ _ _ _ _ _ hj hf rfl (by dsimp only; omega)
  | closeZone k =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact ⟨z, hj, Nat.le_refl _⟩
    | some e =>
      have ge := h.2.2.2.2.2 e (fm _ _ _ hf).1; have g2 := ge.2.1
      simp only [stepZoned, hf]; (repeat' split) <;> first | exact ⟨z, hj, Nat.le_refl _⟩ | exact wz _ _ _ _ _ _ hj hf rfl (by dsimp only; omega)
  | finishZone k =>
    cases hf : findZone k s.zones with
    | none => simp only [stepZoned, hf]; exact ⟨z, hj, Nat.le_refl _⟩
    | some e =>
      have ge := h.2.2.2.2.2 e (fm _ _ _ hf).1; have g2 := ge.2.1
      simp only [stepZoned, hf]; (repeat' split) <;> first | exact ⟨z, hj, Nat.le_refl _⟩ | exact wz _ _ _ _ _ _ hj hf rfl (by dsimp only; omega)
theorem wrn (ops : List ZonedOp) (j : Nat) : ∀ (s : ZonedState) (z z1 : Zone), ValidZoned s → noResets ops → findZone j s.zones = some z → findZone j (runZoned s ops).zones = some z1 → z.wp ≤ z1.wp := by
  induction ops with
  | nil => intro s z z1 _ _ h1 h2; simp only [runZoned] at h2; rw [h1] at h2; cases h2; exact Nat.le_refl _
  | cons o t ih =>
    intro s z z1 hv hn h1 h2
    have q : (∀ k, o ≠ .resetZone k) ∧ noResets t := by cases o <;> simp_all [noResets]
    obtain ⟨y, a, b⟩ := wst s o j z hv q.1 h1; exact Nat.le_trans b (ih _ y z1 (step_ok _ _ hv) q.2 a h2)
--nohint key
--nohint wst
--nohint rm
--nohint ct


theorem run_ok (ops : List ZonedOp) : ∀ s, ValidZoned s → ValidZoned (runZoned s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)

theorem mkz (z n : Nat) (hz : 0 < z) : ∀ i, countOpen (mkZonesAux i n z) = 0 ∧ countActive (mkZonesAux i n z) = 0 ∧ ∀ x ∈ mkZonesAux i n z, ValidZone z x := by
  induction n with
  | zero => intro i; simp [mkZonesAux, countOpen, countActive]
  | succ n ih =>
    intro i; obtain ⟨a, b, c⟩ := ih (i + 1); simp only [countOpen, countActive] at a b
    refine ⟨by simp only [mkZonesAux, countOpen, List.filter_cons]; simpa [isOpen] using a, by simp only [mkZonesAux, countActive, List.filter_cons]; simpa [isActive] using b, ?_⟩
    intro x hx; simp only [mkZonesAux] at hx; rcases List.mem_cons.1 hx with q | q
    · rw [q]; simp [ValidZone, hz]
    · exact c x q
theorem izz (a b c d : Nat) : ValidZoned (initZoned a b c d) := by
  have h : 0 < max 1 b := by omega
  have q := mkz (max 1 b) (max 1 a) h 0
  refine ⟨h, ?_, ?_, ?_, ?_, q.2.2⟩
  · show 0 < max 1 c; omega
  · show max 1 c ≤ max (max 1 c) d; omega
  · show countOpen (mkZonesAux 0 _ _) ≤ _; rw [q.1]; exact Nat.zero_le _
  · show countActive (mkZonesAux 0 _ _) ≤ _; rw [q.2.1]; exact Nat.zero_le _

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (izz _ _ _ _)
  · rename_i hv hn h1 h2
    exact wrn _ _ _ _ _ hv hn h1 h2
  · grind [ValidZoned, stepZoned, isOpen, isActive, countOpen, countActive, findZone, replaceZone, mkZonesAux, noResets, ValidZone, findZone_mem, findZone_none, findZone_isNone, replaceZone_len_le, replaceZone_len_eq, findZone_gs, findZone_gn, fm, fz, wz, wrn]
  · (simp_all [isOpen, isActive, countOpen, countActive, findZone, replaceZone, mkZonesAux, initZoned, stepZoned, runZoned, noResets, ValidZone, ValidZoned, zonedWitnessTrace, findZone_mem, findZone_none, findZone_isNone, replaceZone_len_le, replaceZone_len_eq, findZone_gs, findZone_gn, fm, fz, wz, wrn]; done)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
