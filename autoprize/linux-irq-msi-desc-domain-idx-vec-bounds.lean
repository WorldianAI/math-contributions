/-
  AutoPrize (autoprize.org), problem linux-irq-msi-desc-domain-idx-vec-bounds
  Accepted 2026-12-31, proof id 61260, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getDev_mem (k : Nat) (l : List MsiDevice) (e : MsiDevice) (h : getDev k l = some e) : e ∈ l ∧ e.devId = k := by
  induction l <;> first | grind [getDev] | grind (splits := 20) [getDev, Option.isSome]
theorem getDev_none (k : Nat) (l : List MsiDevice) (h : getDev k l = none) : ∀ e ∈ l, e.devId ≠ k := by
  induction l <;> first | grind [getDev] | grind (splits := 20) [getDev, Option.isSome]
theorem getDev_isNone (k : Nat) (l : List MsiDevice) (h : (getDev k l).isSome = false) : getDev k l = none := by
  induction l <;> first | grind [getDev, Option.isSome] | grind (splits := 20) [getDev, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getDev_gs (did : Nat) (l : List MsiDevice) (x : MsiDevice) (h : getDev did l = some x) : x ∈ l ∧ (x.devId == did) := by
  induction l <;> first | grind [getDev] | grind (splits := 20) [getDev, Option.isSome]
theorem getDev_gn (did : Nat) (l : List MsiDevice) (h : getDev did l = none) : ∀ x ∈ l, ¬(x.devId == did) := by
  induction l <;> first | grind [getDev] | grind (splits := 20) [getDev, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_devId_ap_id (a : MsiDevice) (l : List MsiDevice) (h : NoDupNat (l.map (·.devId))) (h2 : ∀ x ∈ l, x.devId ≠ a.devId) : NoDupNat ((l ++ [a]).map (·.devId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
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
theorem NoDupNat_MsiDevice_devId_uq_hh (l : List MsiDevice) (hn : NoDupNat (l.map (·.devId))) (x y : MsiDevice) (hx : x ∈ l) (hy : y ∈ l) (e : x.devId = y.devId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_MsiDevice_devId_ax_hh (l : List MsiDevice) (a : MsiDevice) (hn : NoDupNat (l.map (·.devId))) (h : ∀ y ∈ l, y.devId ≠ a.devId) : NoDupNat ((l ++ [a]).map (·.devId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getDev_pk_hh (did0 : Nat) (l : List MsiDevice) (e : MsiDevice) (h : getDev did0 l = some e) : e ∈ l ∧ (e.devId == did0) := by
  induction l generalizing e with
  | nil => simp [getDev] at h
  | cons a0 t ih => first | grind [getDev] | (simp only [getDev] at h; (repeat' split at h) <;> grind)
grind_pattern getDev_pk_hh => getDev did0 l, some e
theorem getDev_pk (did0 : Nat) (l : List MsiDevice) (e : MsiDevice) (h : getDev did0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getDev] at h
  | cons a0 t ih => first | grind [getDev] | (simp only [getDev] at h; (repeat' split at h) <;> grind)
--auto
theorem nd (l : List Nat) : NoDupNat l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => trivial⟩
  | cons a r ih => exact ⟨fun h => List.Pairwise.cons (fun x m e => h.1 (by rw [e]; exact m)) (ih.1 h.2), fun h => by cases h with | cons a b => exact ⟨fun m => a _ m rfl, ih.2 b⟩⟩
theorem na (l : List Nat) (k : Nat) (h : NoDupNat l) (g : k ∉ l) : NoDupNat (l ++ [k]) :=
  (nd _).2 (List.pairwise_append.2 ⟨(nd _).1 h, List.pairwise_singleton _ _, fun a m b n e => g (by rw [← List.mem_singleton.1 n, ← e]; exact m)⟩)
theorem ns (l r : List Nat) (h : NoDupNat l) (g : r.Sublist l) : NoDupNat r := (nd _).2 (((nd _).1 h).sublist g)
theorem oi {α : Type} (o : Option α) (h : o.isSome = false) : o = none := by
  cases o with
  | none => rfl
  | some x => cases h
theorem gn (i : Nat) (l : List MsiDevice) (h : getDev i l = none) : ∀ r ∈ l, r.devId ≠ i := by
  induction l with
  | nil => intro r m; cases m
  | cons a t ih => simp only [getDev] at h; split at h
                   · cases h
                   · rename_i z; intro r m; rcases List.mem_cons.1 m with m | m
                     · rw [m]; simpa using z
                     · exact ih h r m
theorem gk (i : Nat) (l : List MsiDevice) (h : getDev i l = none) : i ∉ l.map (·.devId) := fun m => by
  obtain ⟨x, m, q⟩ := List.mem_map.1 m; exact gn i l h x m q
abbrev DD := Nat × MsiDesc
def ky (p : DD) : Nat × Nat := (p.1, p.2.msiIndex)
def cn : List DD → Nat | [] => 0 | b :: r => b.2.nvec + cn r
theorem fo (l : List DD) (a : Nat) : l.foldl (fun c p => c + p.2.nvec) a = a + cn l := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, cn, ih]; omega
theorem s1 (l : List DD) : sumNvec l = cn l := (fo l 0).trans (Nat.zero_add _)
theorem ca (l : List DD) (x : DD) : cn (l ++ [x]) = cn l + x.2.nvec := by
  induction l with
  | nil => simp [cn]
  | cons a t ih => simp only [List.cons_append, cn, ih]; omega
theorem cf (f : DD → Bool) (l : List DD) : cn (l.filter f) + cn (l.filter (fun p => !f p)) = cn l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons]; cases f a <;> simp [cn] <;> omega
theorem pp (l : List (Nat × Nat)) : NoDupPair l ↔ l.Pairwise (· ≠ ·) := by
  induction l with
  | nil => simp [NoDupPair]
  | cons a t ih => simp only [NoDupPair, List.pairwise_cons, ih]; exact ⟨fun h => ⟨fun b m e => h.1 (by rw [e]; exact m), h.2⟩, fun h => ⟨fun m => h.1 _ m rfl, h.2⟩⟩
theorem hk (p : DD) (l : List DD) (m : p ∈ l) : hasDescKey p.1 p.2.msiIndex l = true := by
  induction l with
  | nil => cases m
  | cons a t ih => simp only [hasDescKey]; rcases List.mem_cons.1 m with m | m
                   · rw [m]; simp
                   · rw [ih m, Bool.or_true]
theorem kn (d i : Nat) (l : List DD) (h : ¬ hasDescKey d i l = true) : (d, i) ∉ l.map ky := fun m => by
  obtain ⟨p, mp, e⟩ := List.mem_map.1 m; have e1 : p.1 = d := congrArg Prod.fst e; have e2 : p.2.msiIndex = i := congrArg Prod.snd e; have k := hk p l mp; rw [e1, e2] at k; exact h k
def R (b z : Nat) (p : DD) : Prop := b ≤ p.2.baseIrq ∧ p.2.baseIrq + p.2.nvec ≤ b + z
theorem pg (n : Nat) : ∀ (l : List DD) (b z : Nat), l.length ≤ n → (∀ p ∈ l, R b z p) → l.Pairwise (fun p q => DisjointVec p.2 q.2) → cn l ≤ z := by
  induction n with
  | zero => intro l b z h _ _; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; exact Nat.zero_le _
  | succ n ih =>
    intro l b z h r d; cases l with
    | nil => exact Nat.zero_le _
    | cons a t =>
      have ra := r a List.mem_cons_self; have rt := fun p m => r p (List.mem_cons_of_mem a m); obtain ⟨d1, d2⟩ := List.pairwise_cons.1 d
      rw [List.length_cons] at h; unfold R at ra
      have A := ih (t.filter fun p => decide (p.2.baseIrq + p.2.nvec ≤ a.2.baseIrq)) b (a.2.baseIrq - b) (Nat.le_trans (List.length_filter_le _ _) (by omega)) (fun p m => by
        obtain ⟨m, k⟩ := List.mem_filter.1 m; have k : p.2.baseIrq + p.2.nvec ≤ a.2.baseIrq := by simpa using k
        have := rt p m; unfold R at *; omega) (d2.sublist List.filter_sublist)
      have B := ih (t.filter fun p => !decide (p.2.baseIrq + p.2.nvec ≤ a.2.baseIrq)) (a.2.baseIrq + a.2.nvec) (b + z - (a.2.baseIrq + a.2.nvec)) (Nat.le_trans (List.length_filter_le _ _) (by omega)) (fun p m => by
        obtain ⟨m, k⟩ := List.mem_filter.1 m; have k : ¬ p.2.baseIrq + p.2.nvec ≤ a.2.baseIrq := by simpa using k
        have := rt p m; have := d1 p m; unfold R DisjointVec at *; omega) (d2.sublist List.filter_sublist)
      have C := cf (fun p => decide (p.2.baseIrq + p.2.nvec ≤ a.2.baseIrq)) t; simp only [cn]; omega
def G (s : MsiDomainState) (l : List DD) : Prop := NoDupPair (l.map ky) ∧ (∀ p ∈ l, (∃ dev ∈ s.devices, dev.devId = p.1 ∧ p.2.msiIndex < dev.maxDescs) ∧ p.2.nvec > 0 ∧ s.domainBase ≤ p.2.baseIrq ∧ p.2.baseIrq + p.2.nvec ≤ s.domainBase + s.domainSize) ∧ ∀ p ∈ l, ∀ q ∈ l, (p.1 ≠ q.1 ∨ p.2.msiIndex ≠ q.2.msiIndex) → DisjointVec p.2 q.2
theorem fin (s : MsiDomainState) (h : NoDupNat (s.devices.map (·.devId))) (l : List DD) (g : G s l) (a b c d : Nat) (e : a = cn l) : ValidMsiDomain ⟨s.domainBase, s.domainSize, s.devices, l, a, b, c, d⟩ := by
  obtain ⟨g1, g2, g3⟩ := g; refine ⟨h, g1, e.trans (s1 l).symm, ?_, g2, g3⟩
  (try dsimp only); rw [e]; refine pg _ l s.domainBase _ (Nat.le_refl _) (fun p m => (g2 p m).2.2) ?_
  have := List.pairwise_map.1 ((pp _).1 g1); refine List.Pairwise.imp_of_mem (fun {p q} mp mq k => g3 p mp q mq ?_) this
  by_cases u : p.1 = q.1
  · exact Or.inr fun v => k (by simp only [ky, u, v])
  · exact Or.inl u
theorem gs (s : MsiDomainState) (l r : List DD) (g : G s l) (h : r.Sublist l) : G s r := ⟨(pp _).2 (((pp _).1 g.1).sublist (h.map _)), fun p m => g.2.1 p (h.subset m), fun p mp q mq => g.2.2 p (h.subset mp) q (h.subset mq)⟩
theorem rk (d i : Nat) (l : List DD) : ∀ x r, removeDescKey d i l = some (x, r) → r.Sublist l ∧ cn l = x.nvec + cn r := by
  induction l with
  | nil => intro x r h; cases h
  | cons a t ih =>
    intro x r h; simp only [removeDescKey] at h; split at h
    · cases h; exact ⟨List.sublist_cons_self _ _, rfl⟩
    · split at h
      · cases h
      · rename_i y q e; cases h; obtain ⟨i1, i2⟩ := ih _ _ e; exact ⟨i1.cons_cons a, by simp only [cn]; omega⟩
theorem ini (a b : Nat) : ValidMsiDomain (initMsi a b) := ⟨trivial, trivial, rfl, Nat.zero_le _, fun p m => (by cases m), fun p m => (by cases m)⟩
theorem step_ok (s : MsiDomainState) (o : MsiOp) (h : ValidMsiDomain s) : ValidMsiDomain (stepMsi s o) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := h; have g : G s s.descs := ⟨h2, h5, h6⟩; rw [s1] at h3
  cases o with
  | registerDev d m =>
    simp only [stepMsi]; split
    · exact h
    · rename_i z; simp only [Bool.or_eq_true, not_or] at z
      exact ⟨by (try dsimp only); rw [List.map_append]; exact na _ _ h1 (gk _ _ (oi _ (Bool.eq_false_iff.2 z.2))), h2, by (try dsimp only); rw [s1]; exact h3, h4, fun p m => ⟨(by obtain ⟨x, m, q⟩ := (h5 p m).1; exact ⟨x, List.mem_append_left _ m, q⟩), (h5 p m).2⟩, h6⟩
  | allocDesc d i b n =>
    simp only [stepMsi]; split
    · exact h
    · rename_i v e; split
      · exact h
      · rename_i z; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, beq_iff_eq] at z; obtain ⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, z4⟩, z5⟩, z6⟩ := z
        have D : ∀ p ∈ s.descs, DisjointVec ⟨i, b, n⟩ p.2 := fun p m => by
          have : ¬ vecOverlaps b n p.2.baseIrq p.2.nvec = true := fun k => z6 (List.any_eq_true.2 ⟨p, m, k⟩)
          simp only [vecOverlaps, decide_eq_true_eq] at this; unfold DisjointVec; (try dsimp only); omega
        have V : v ∈ s.devices ∧ v.devId = d := by
          clear z1; revert e; generalize s.devices = l; intro e; induction l with
          | nil => cases e
          | cons a t ih => simp only [getDev] at e; split at e
                           · rename_i y; cases e; exact ⟨List.mem_cons_self, by simpa using y⟩
                           · exact ⟨List.mem_cons_of_mem _ (ih e).1, (ih e).2⟩
        refine fin s h1 _ ⟨?_, fun p m => ?_, fun p mp q mq k => ?_⟩ _ _ _ _ (by rw [ca, h3])
        · rw [List.map_append, pp, List.pairwise_append]
          refine ⟨(pp _).1 h2, by simp, fun x m y my => ?_⟩
          rw [List.mem_singleton.1 my]; intro k; rw [k] at m; exact kn _ _ _ z2 m
        · rcases List.mem_append.1 m with m | m
          · exact h5 p m
          · rw [List.mem_singleton.1 m]; exact ⟨⟨v, V.1, V.2, Nat.lt_of_not_le z1⟩, Nat.pos_of_ne_zero z3, Nat.le_of_not_lt z4, Nat.le_of_not_lt z5⟩
        · rcases List.mem_append.1 mp with mp | mp <;> rcases List.mem_append.1 mq with mq | mq
          · exact h6 p mp q mq k
          · rw [List.mem_singleton.1 mq]; exact Or.symm (D p mp)
          · rw [List.mem_singleton.1 mp]; exact D q mq
          · rw [List.mem_singleton.1 mp, List.mem_singleton.1 mq] at k; exact (k.elim (fun q => q rfl) (fun q => q rfl)).elim
  | freeDesc d i =>
    simp only [stepMsi]; split
    · exact h
    · rename_i x r e; obtain ⟨r1, r2⟩ := rk _ _ _ _ _ e; exact fin s h1 _ (gs s _ _ g r1) _ _ _ _ (by omega)
  | freeDevRange d a b =>
    simp only [stepMsi]; refine fin s h1 _ (gs s _ _ g List.filter_sublist) _ _ _ _ ?_
    rw [s1]; exact Nat.sub_eq_of_eq_add ((h3.trans (cf _ _).symm).trans (Nat.add_comm _ _))
theorem cj (s : MsiDomainState) (d i b n : Nat) (p : DD) (m : p ∈ s.descs) (e1 : p.1 = d) (e2 : p.2.msiIndex = i) : stepMsi s (.allocDesc d i b n) = rejMsi s := by
  have k := hk p _ m; rw [e1, e2] at k; simp only [stepMsi]; split
  · rfl
  · rw [if_pos (by simp [k])]
--nohint nd
--nohint na
--nohint ns
--nohint oi
--nohint gn
--nohint gk
--nohint ky
--nohint cn
--nohint fo
--nohint s1
--nohint ca
--nohint cf
--nohint pp
--nohint hk
--nohint kn
--nohint R
--nohint pg
--nohint G
--nohint fin
--nohint gs
--nohint rk
--nohint ini
--nohint cj



theorem run_ok (ops : List MsiOp) : ∀ s, ValidMsiDomain s → ValidMsiDomain (runMsi s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (domainBase domainSize : Nat) : ValidMsiDomain (initMsi domainBase domainSize) := by
  first | (simp [ValidMsiDomain, initMsi, NoDupNat, NoDupPair, getDev, hasDescKey, removeDescKey, vecOverlaps, overlapsAnyVec, sumNvec, rejMsi, DisjointVec, getDev_mem, getDev_none, getDev_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getDev_gs, getDev_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_devId_ap_id, getDev_pk]; done) | grind [ValidMsiDomain, initMsi, NoDupNat, NoDupPair, getDev, hasDescKey, removeDescKey, vecOverlaps, overlapsAnyVec, sumNvec, rejMsi, DisjointVec, getDev_mem, getDev_none, getDev_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getDev_gs, getDev_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_devId_ap_id, getDev_pk] | (simp [ValidMsiDomain, initMsi, NoDupNat, NoDupPair, getDev, hasDescKey, removeDescKey, vecOverlaps, overlapsAnyVec, sumNvec, rejMsi, DisjointVec, getDev_mem, getDev_none, getDev_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getDev_gs, getDev_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_devId_ap_id, getDev_pk]; omega)
theorem reach_ok (domainBase domainSize : Nat) (ops : List MsiOp) : ValidMsiDomain (runMsi (initMsi domainBase domainSize) ops) := run_ok ops _ (init_ok domainBase domainSize)
grind_pattern reach_ok => runMsi (initMsi domainBase domainSize) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · exact run_ok _ _ (ini _ _)
  · rename_i h m a b; rw [cj _ _ _ _ _ _ m a b]; rfl
  · rename_i h m a b; rw [cj _ _ _ _ _ _ m a b]; rfl
  · rename_i h m a b; rw [cj _ _ _ _ _ _ m a b]; rfl
  · grind [ValidMsiDomain, stepMsi, NoDupNat, NoDupPair, getDev, hasDescKey, removeDescKey, vecOverlaps, overlapsAnyVec, sumNvec, rejMsi, DisjointVec, getDev_mem, getDev_none, getDev_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getDev_gs, getDev_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_devId_ap_id, getDev_pk]
  · grind [ValidMsiDomain, stepMsi, NoDupNat, NoDupPair, getDev, hasDescKey, removeDescKey, vecOverlaps, overlapsAnyVec, sumNvec, rejMsi, DisjointVec, getDev_mem, getDev_none, getDev_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getDev_gs, getDev_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_devId_ap_id, getDev_pk]
  · grind [ValidMsiDomain, stepMsi, NoDupNat, NoDupPair, getDev, hasDescKey, removeDescKey, vecOverlaps, overlapsAnyVec, sumNvec, rejMsi, DisjointVec, getDev_mem, getDev_none, getDev_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getDev_gs, getDev_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_devId_ap_id, getDev_pk]
  · (simp_all [NoDupNat, NoDupPair, getDev, hasDescKey, removeDescKey, vecOverlaps, overlapsAnyVec, sumNvec, initMsi, rejMsi, stepMsi, runMsi, DisjointVec, ValidMsiDomain, msiWitness, getDev_mem, getDev_none, getDev_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getDev_gs, getDev_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_devId_ap_id, getDev_pk]; done)
  · rename_i h; exact (step_ok _ _ h).2.2.1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
