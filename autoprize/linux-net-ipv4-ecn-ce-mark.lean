/-
  AutoPrize (autoprize.org), problem linux-net-ipv4-ecn-ce-mark
  Accepted 2026-12-31, proof id 61349, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem f1 : ∀ t : BitVec 8, (inetEcnSetCeOk t = true ↔ inetEcnField t ≠ inetEcnNotEct) ∧ inetDscpField (inetEcnSetCeTos t) = inetDscpField t := by decide +kernel
theorem f2 : ∀ t : BitVec 8, inetEcnField t = inetEcnNotEct → inetEcnSetCeOk t = false ∧ inetEcnSetCeTos t = t := by decide +kernel
theorem f3 : ∀ t : BitVec 8, inetIsEct t = true → inetEcnSetCeOk t = true ∧ inetEcnField (inetEcnSetCeTos t) = inetEcnCe ∧ inetEcnSetCeTos t ≠ t := by decide +kernel
theorem f4 : ∀ t : BitVec 8, inetEcnField t = inetEcnCe → inetEcnSetCeOk t = true ∧ inetEcnSetCeTos t = t := by decide +kernel
theorem f5 : ∀ t : BitVec 8, inetEcnSetCeTos (inetEcnSetCeTos t) = inetEcnSetCeTos t := by decide +kernel
theorem f6 : ∀ t : BitVec 8, inetIsEct t = true → inetEcnField t ≠ inetEcnCe := by decide +kernel
theorem g1 : ∀ d : BitVec 6, (d.zeroExtend 8 <<< 2) &&& inetEcnMask = 0#8 := by decide
theorem g2 (x t m : BitVec 8) (h : x &&& m = 0#8) : (x ||| (t &&& m)) &&& m = t &&& m := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; have g : (x &&& m).getLsbD i = (0#8).getLsbD i := by rw [h]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at g ⊢
  revert g; cases x.getLsbD i <;> cases t.getLsbD i <;> cases m.getLsbD i <;> decide
theorem g3 (x t m : BitVec 8) : (x ||| (t &&& m)) ||| m = x ||| ((t ||| m) &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases t.getLsbD i <;> cases m.getLsbD i <;> rfl
theorem f7 (t : BitVec 8) (d : BitVec 6) : inetEcnField (inetSetDscp t d) = inetEcnField t ∧ inetEcnSetCeTos (inetSetDscp t d) = inetSetDscp (inetEcnSetCeTos t) d := by
  have e : inetEcnField (inetSetDscp t d) = inetEcnField t := g2 _ t inetEcnMask (g1 d)
  refine ⟨e, ?_⟩
  by_cases z : inetEcnField t = inetEcnNotEct
  · rw [(f2 _ (e.trans z)).2, (f2 _ z).2]
  · have o1 := (f1 t).1.2 z; have o2 := (f1 (inetSetDscp t d)).1.2 (by rw [e]; exact z)
    unfold inetEcnSetCeTos; rw [if_pos o1, if_pos o2]
    exact g3 _ t inetEcnMask
theorem nn (l : List AqmHopEvent) : ∀ p : Ipv4EcnPkt, inetEcnField p.tos = inetEcnNotEct → aqmNoDscpReclass l →
    (l.foldl aqmHopStep p).tos = p.tos ∧ (l.foldl aqmHopStep p).ceMarks = p.ceMarks ∧ (p.dropped = true → (l.foldl aqmHopStep p).dropped = true) ∧ (.congestMark ∈ l → (l.foldl aqmHopStep p).dropped = true) := by
  induction l with
  | nil => exact fun p _ _ => ⟨rfl, rfl, id, fun h => nomatch h⟩
  | cons e r ih =>
    intro p h n
    have nr : aqmNoDscpReclass r := fun x m => n x (List.mem_cons_of_mem _ m)
    have k : (aqmHopStep p e).tos = p.tos ∧ (aqmHopStep p e).ceMarks = p.ceMarks ∧ (p.dropped = true → (aqmHopStep p e).dropped = true) ∧ (e = .congestMark → (aqmHopStep p e).dropped = true) := by
      unfold aqmHopStep; by_cases d : p.dropped = true
      · rw [if_pos d]; exact ⟨rfl, rfl, id, fun _ => d⟩
      · rw [if_neg d]; cases e with
        | congestMark => simp only [(f2 _ h).1]; exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
        | noCongestion => exact ⟨rfl, rfl, id, fun h => nomatch h⟩
        | reclassifyDscp x => exact (n _ List.mem_cons_self).elim
    obtain ⟨a, b, c, d⟩ := ih (aqmHopStep p e) (k.1 ▸ h) nr
    refine ⟨a.trans k.1, b.trans k.2.1, fun z => c (k.2.2.1 z), fun m => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · exact c (k.2.2.2 m.symm)
    · exact d m
def Q (D : BitVec 8) (p : Ipv4EcnPkt) : Prop := p.dropped = false ∧ inetDscpField p.tos = D ∧ ((p.ceMarks = 0 ∧ inetIsEct p.tos = true) ∨ (p.ceMarks = 1 ∧ inetEcnField p.tos = inetEcnCe))
theorem qs (D : BitVec 8) (p : Ipv4EcnPkt) (e : AqmHopEvent) (h : Q D p) (n : ∀ d, e ≠ .reclassifyDscp d) : Q D (aqmHopStep p e) ∧ ((e = .congestMark ∨ inetEcnField p.tos = inetEcnCe) → inetEcnField (aqmHopStep p e).tos = inetEcnCe) := by
  obtain ⟨a, b, c⟩ := h
  unfold aqmHopStep; rw [if_neg (by rw [a]; decide)]
  cases e with
  | noCongestion => exact ⟨⟨a, b, c⟩, fun z => z.elim (fun z => nomatch z) id⟩
  | reclassifyDscp x => exact absurd rfl (n x)
  | congestMark =>
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have k := f3 _ c2; have k6 := f6 _ c2
      simp only [k.1, if_true]
      exact ⟨⟨a, (f1 _).2.trans b, .inr ⟨by simp [k6, c1], k.2.1⟩⟩, fun _ => k.2.1⟩
    · have k := f4 _ c2
      simp only [k.1, if_true]
      exact ⟨⟨a, (f1 _).2.trans b, .inr ⟨by simp [c2, c1], k.2.symm ▸ c2⟩⟩, fun _ => k.2.symm ▸ c2⟩
theorem ql (D : BitVec 8) (l : List AqmHopEvent) : ∀ p, Q D p → aqmNoDscpReclass l → Q D (l.foldl aqmHopStep p) ∧ ((.congestMark ∈ l ∨ inetEcnField p.tos = inetEcnCe) → inetEcnField (l.foldl aqmHopStep p).tos = inetEcnCe) := by
  induction l with
  | nil => exact fun p h _ => ⟨h, fun z => z.elim (fun z => nomatch z) id⟩
  | cons e r ih =>
    intro p h n
    have nr : aqmNoDscpReclass r := fun x m => n x (List.mem_cons_of_mem _ m)
    have k := qs D p e h (fun d z => by subst z; exact n _ List.mem_cons_self)
    have j := ih _ k.1 nr
    refine ⟨j.1, fun z => j.2 ?_⟩
    rcases z with z | z
    · rcases List.mem_cons.1 z with z | z
      · exact .inr (k.2 (.inl z.symm))
      · exact .inl z
    · exact .inr (k.2 (.inr z))
theorem main : Statement := by
  refine ⟨f1, f2, f3, f4, f5, f7, fun t l h n => ?_, fun t l h n => ?_, ?_⟩
  · obtain ⟨a, b, c, d⟩ := nn l (aqmPktInit t) h n
    have a : (aqmRunTrace (aqmPktInit t) l).tos = t := a
    exact ⟨a.symm ▸ h, congrArg _ a, b, d⟩
  · obtain ⟨⟨a, b, c⟩, d⟩ := ql (inetDscpField t) l (aqmPktInit t) ⟨rfl, rfl, .inl ⟨rfl, h⟩⟩ n
    refine ⟨a, b, ?_, ?_, fun m => d (.inl m)⟩
    · have b1 := b; rcases c with c | c <;> (have c1 := c.1; show (l.foldl aqmHopStep (aqmPktInit t)).ceMarks ≤ 1; omega)
    · rcases c with c | c
      · exact ⟨fun z => (by have w := c.1.symm.trans z; exact absurd w (by decide)), fun z => absurd z (f6 _ c.2)⟩
      · exact ⟨fun _ => c.2, fun _ => c.1⟩
  · decide +kernel

end Autoprize
theorem solution : Autoprize.Statement := Autoprize.main
