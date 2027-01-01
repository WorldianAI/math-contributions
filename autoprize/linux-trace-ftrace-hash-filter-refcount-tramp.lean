/-
  AutoPrize (autoprize.org), problem linux-trace-ftrace-hash-filter-refcount-tramp
  Accepted 2026-12-31, proof id 60258, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getSite_mem (k : Nat) (l : List Callsite) (e : Callsite) (h : getSite k l = some e) : e ∈ l ∧ e.ip = k := by
  induction l <;> first | grind [getSite] | grind (splits := 20) [getSite, Option.isSome]
theorem getSite_none (k : Nat) (l : List Callsite) (h : getSite k l = none) : ∀ e ∈ l, e.ip ≠ k := by
  induction l <;> first | grind [getSite] | grind (splits := 20) [getSite, Option.isSome]
theorem getSite_isNone (k : Nat) (l : List Callsite) (h : (getSite k l).isSome = false) : getSite k l = none := by
  induction l <;> first | grind [getSite, Option.isSome] | grind (splits := 20) [getSite, Option.isSome, Option.isSome]
theorem getOps_mem (k : Nat) (l : List FtraceOps) (e : FtraceOps) (h : getOps k l = some e) : e ∈ l ∧ e.opsId = k := by
  induction l <;> first | grind [getOps] | grind (splits := 20) [getOps, Option.isSome]
theorem getOps_none (k : Nat) (l : List FtraceOps) (h : getOps k l = none) : ∀ e ∈ l, e.opsId ≠ k := by
  induction l <;> first | grind [getOps] | grind (splits := 20) [getOps, Option.isSome]
theorem getOps_isNone (k : Nat) (l : List FtraceOps) (h : (getOps k l).isSome = false) : getOps k l = none := by
  induction l <;> first | grind [getOps, Option.isSome] | grind (splits := 20) [getOps, Option.isSome, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getSite_gs (ip : Nat) (l : List Callsite) (x : Callsite) (h : getSite ip l = some x) : x ∈ l ∧ (x.ip == ip) := by
  induction l <;> first | grind [getSite] | grind (splits := 20) [getSite, Option.isSome]
theorem getSite_gn (ip : Nat) (l : List Callsite) (h : getSite ip l = none) : ∀ x ∈ l, ¬(x.ip == ip) := by
  induction l <;> first | grind [getSite] | grind (splits := 20) [getSite, Option.isSome]
theorem getOps_gs (oid : Nat) (l : List FtraceOps) (x : FtraceOps) (h : getOps oid l = some x) : x ∈ l ∧ (x.opsId == oid) := by
  induction l <;> first | grind [getOps] | grind (splits := 20) [getOps, Option.isSome]
theorem getOps_gn (oid : Nat) (l : List FtraceOps) (h : getOps oid l = none) : ∀ x ∈ l, ¬(x.opsId == oid) := by
  induction l <;> first | grind [getOps] | grind (splits := 20) [getOps, Option.isSome]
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
theorem NoDupNat_ip_ap_id (a : Callsite) (l : List Callsite) (h : NoDupNat (l.map (·.ip))) (h2 : ∀ x ∈ l, x.ip ≠ a.ip) : NoDupNat ((l ++ [a]).map (·.ip)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem NoDupNat_opsId_ap_id (a : FtraceOps) (l : List FtraceOps) (h : NoDupNat (l.map (·.opsId))) (h2 : ∀ x ∈ l, x.opsId ≠ a.opsId) : NoDupNat ((l ++ [a]).map (·.opsId)) := by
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
theorem NoDupNat_Callsite_ip_uq_hh (l : List Callsite) (hn : NoDupNat (l.map (·.ip))) (x y : Callsite) (hx : x ∈ l) (hy : y ∈ l) (e : x.ip = y.ip) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Callsite_ip_ax_hh (l : List Callsite) (a : Callsite) (hn : NoDupNat (l.map (·.ip))) (h : ∀ y ∈ l, y.ip ≠ a.ip) : NoDupNat ((l ++ [a]).map (·.ip)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_FtraceOps_opsId_uq_hh (l : List FtraceOps) (hn : NoDupNat (l.map (·.opsId))) (x y : FtraceOps) (hx : x ∈ l) (hy : y ∈ l) (e : x.opsId = y.opsId) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_FtraceOps_opsId_ax_hh (l : List FtraceOps) (a : FtraceOps) (hn : NoDupNat (l.map (·.opsId))) (h : ∀ y ∈ l, y.opsId ≠ a.opsId) : NoDupNat ((l ++ [a]).map (·.opsId)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem getSite_pk_hh (ip0 : Nat) (l : List Callsite) (e : Callsite) (h : getSite ip0 l = some e) : e ∈ l ∧ (e.ip == ip0) := by
  induction l generalizing e with
  | nil => simp [getSite] at h
  | cons a0 t ih => first | grind [getSite] | (simp only [getSite] at h; (repeat' split at h) <;> grind)
grind_pattern getSite_pk_hh => getSite ip0 l, some e
theorem getSite_pk (ip0 : Nat) (l : List Callsite) (e : Callsite) (h : getSite ip0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getSite] at h
  | cons a0 t ih => first | grind [getSite] | (simp only [getSite] at h; (repeat' split at h) <;> grind)
theorem getOps_pk_hh (oid0 : Nat) (l : List FtraceOps) (e : FtraceOps) (h : getOps oid0 l = some e) : e ∈ l ∧ (e.opsId == oid0) := by
  induction l generalizing e with
  | nil => simp [getOps] at h
  | cons a0 t ih => first | grind [getOps] | (simp only [getOps] at h; (repeat' split at h) <;> grind)
grind_pattern getOps_pk_hh => getOps oid0 l, some e
theorem getOps_pk (oid0 : Nat) (l : List FtraceOps) (e : FtraceOps) (h : getOps oid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getOps] at h
  | cons a0 t ih => first | grind [getOps] | (simp only [getOps] at h; (repeat' split at h) <;> grind)
--auto
theorem nn (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp only [NoDupNat, List.nodup_cons, ih]
def fi (o : FtraceOps) (c : Callsite) : Callsite := if opsMatches o c.ip then { c with refCount := c.refCount + 1, patched := true, trampolineActive := true } else c
def fd (o : FtraceOps) (c : Callsite) : Callsite := if opsMatches o c.ip then { c with refCount := c.refCount - 1, patched := decide (0 < c.refCount - 1), trampolineActive := decide (0 < c.refCount - 1) } else c
def bb (o : FtraceOps) (i : Nat) : Nat := if (o.enabled && opsMatches o i) = true then 1 else 0
def mm (o : FtraceOps) (i : Nat) : Nat := if opsMatches o i = true then 1 else 0
def ok (A : Nat → Nat) (c : Callsite) : Prop := c.refCount = A c.ip ∧ (c.patched = true ↔ 0 < c.refCount) ∧ (c.trampolineActive = true ↔ 0 < c.refCount)
theorem i1 (o : FtraceOps) (l : List Callsite) : (applyInc o l).1 = l.map (fi o) := by
  induction l with
  | nil => rfl
  | cons a t ih => unfold applyInc at ih ⊢; simp only [List.foldr_cons, List.map_cons, ← ih, fi]; split <;> rfl
theorem d1 (o : FtraceOps) (l : List Callsite) : (applyDec o l).1 = l.map (fd o) := by
  induction l with
  | nil => rfl
  | cons a t ih => unfold applyDec at ih ⊢; simp only [List.foldr_cons, List.map_cons, ← ih, fd]; split <;> rfl
theorem pc (a : Callsite) (t : List Callsite) : patchedSiteCount (a :: t) = (if a.patched = true then 1 else 0) + patchedSiteCount t := by
  unfold patchedSiteCount; rw [List.filter_cons]; split <;> simp <;> omega
theorem i2 (o : FtraceOps) (l : List Callsite) (h : ∀ c ∈ l, c.patched = true ↔ 0 < c.refCount) : patchedSiteCount (l.map (fi o)) = patchedSiteCount l + (applyInc o l).2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have i := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)); have j := h a (by simp); unfold applyInc at i ⊢
    simp only [List.foldr_cons, List.map_cons, pc, i, fi]; by_cases c : opsMatches o a.ip = true
    · simp only [c, if_true]; by_cases z : a.refCount = 0
      · have p : ¬ a.patched = true := fun e => by have := j.1 e; omega
        rw [if_neg p]; simp [z]; omega
      · have p : a.patched = true := j.2 (by omega)
        rw [if_pos p]; simp [z]; omega
    · simp only [c]; simp; omega
theorem d2 (o : FtraceOps) (l : List Callsite) (h : ∀ c ∈ l, c.patched = true ↔ 0 < c.refCount) : patchedSiteCount l = patchedSiteCount (l.map (fd o)) + (applyDec o l).2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have i := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)); have j := h a (by simp); unfold applyDec at i ⊢
    simp only [List.foldr_cons, List.map_cons, pc, fd]; rw [i]; by_cases c : opsMatches o a.ip = true
    · simp only [c, if_true]; by_cases z : a.refCount = 0
      · have p : ¬ a.patched = true := fun e => by have := j.1 e; omega
        rw [if_neg p]; simp [z]
      · have p : a.patched = true := j.2 (by omega)
        rw [if_pos p]; by_cases y : a.refCount - 1 = 0
        · have y' : 0 < a.refCount := by omega
          simp [y, y']; omega
        · have y' : 0 < a.refCount - 1 := by omega
          simp [y, y']; omega
    · simp only [c]; simp; omega
theorem oi (o : FtraceOps) (A B : Nat → Nat) (e : ∀ i, B i = A i + mm o i) (l : List Callsite) (h : ∀ c ∈ l, ok A c) : ∀ c ∈ l.map (fi o), ok B c := by
  intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; have g := h x hx; have q := e x.ip; unfold mm at q; unfold fi; split
  · rename_i m; rw [if_pos m] at q; exact ⟨by dsimp only; rw [q, g.1], by simp, by simp⟩
  · rename_i m; rw [if_neg m] at q; exact ⟨by rw [q, g.1]; rfl, g.2⟩
theorem od (o : FtraceOps) (A B : Nat → Nat) (e : ∀ i, B i + mm o i = A i) (l : List Callsite) (h : ∀ c ∈ l, ok A c) : ∀ c ∈ l.map (fd o), ok B c := by
  intro c hc; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; have g := h x hx; have q := e x.ip; have g1 := g.1; unfold mm at q; unfold fd; split
  · rename_i m; rw [if_pos m] at q; exact ⟨by dsimp only; omega, by simp, by simp⟩
  · rename_i m; rw [if_neg m] at q; exact ⟨by omega, g.2⟩
theorem ac (i : Nat) (a : FtraceOps) (t : List FtraceOps) : activeMatchers i (a :: t) = bb a i + activeMatchers i t := by
  unfold activeMatchers bb; rw [List.filter_cons]; split <;> simp <;> omega
theorem mp (k : Nat) (g : FtraceOps → FtraceOps) (l : List FtraceOps) (h : k ∉ l.map (fun x => x.opsId)) : l.map (fun x => if (x.opsId == k) = true then g x else x) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.mem_cons, not_or] at h ⊢; rw [ih h.2, if_neg (by simpa using fun e : a.opsId = k => h.1 e.symm)]
theorem am (i k : Nat) (g : FtraceOps → FtraceOps) (l : List FtraceOps) (o : FtraceOps) (d : (l.map (fun x => x.opsId)).Nodup) (h : getOps k l = some o) : activeMatchers i (l.map (fun x => if (x.opsId == k) = true then g x else x)) + bb o i = activeMatchers i l + bb (g o) i := by
  induction l with
  | nil => simp [getOps] at h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at d; simp only [getOps] at h; split at h
    · rename_i c; cases h; rw [List.map_cons, if_pos c, mp k g t (by simp at c; rw [← c]; exact d.1), ac, ac]; omega
    · rename_i c; have := ih d.2 h; rw [List.map_cons, if_neg c, ac, ac]; omega
theorem idm (k : Nat) (g : FtraceOps → FtraceOps) (hg : ∀ x, x.opsId = k → (g x).opsId = k) (l : List FtraceOps) : (l.map (fun x => if (x.opsId == k) = true then g x else x)).map (fun x => x.opsId) = l.map (fun x => x.opsId) := by
  rw [List.map_map]; apply List.map_congr_left; intro x _; simp only [Function.comp]; split
  · rename_i c; simp at c; rw [hg x c, c]
  · rfl
theorem goi (k : Nat) (l : List FtraceOps) (o : FtraceOps) (h : getOps k l = some o) : o.opsId = k := by
  induction l with
  | nil => simp [getOps] at h
  | cons a t ih => simp only [getOps] at h; split at h
                   · rename_i c; cases h; simpa using c
                   · exact ih h
theorem ipi (o : FtraceOps) (l : List Callsite) : (l.map (fi o)).map (fun x => x.ip) = l.map (fun x => x.ip) := by
  rw [List.map_map]; apply List.map_congr_left; intro x _; simp only [Function.comp, fi]; split <;> rfl
theorem ipd (o : FtraceOps) (l : List Callsite) : (l.map (fd o)).map (fun x => x.ip) = l.map (fun x => x.ip) := by
  rw [List.map_map]; apply List.map_congr_left; intro x _; simp only [Function.comp, fd]; split <;> rfl
theorem go (o : FtraceOps) (l : List FtraceOps) (d : (l.map (fun x => x.opsId)).Nodup) (h : o ∈ l) : getOps o.opsId l = some o := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at d; simp only [getOps]; rcases List.mem_cons.1 h with g | g
    · rw [← g]; simp
    · rw [if_neg (by simp; exact fun e => d.1 (by rw [e]; exact List.mem_map.2 ⟨o, g, rfl⟩))]; exact ih d.2 g
theorem gs (o : FtraceOps) (c : Callsite) (l : List Callsite) (d : (l.map (fun x => x.ip)).Nodup) (h : c ∈ l) : getSite c.ip (l.map (fd o)) = some (fd o c) := by
  have fp : ∀ x, (fd o x).ip = x.ip := by intro x; unfold fd; split <;> rfl
  induction l with
  | nil => cases h
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at d; simp only [List.map_cons, getSite, fp]; rcases List.mem_cons.1 h with g | g
    · rw [← g]; simp
    · rw [if_neg (by simp; exact fun e => d.1 (by rw [e]; exact List.mem_map.2 ⟨c, g, rfl⟩))]; exact ih d.2 g
theorem l2 (l : List FtraceOps) (a b : FtraceOps) (n : a.opsId ≠ b.opsId) (ha : a ∈ l) (hb : b ∈ l) : 2 ≤ l.length := by
  match l, ha, hb with
  | [x], ha, hb => rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb] at n; exact absurd rfl n
  | x :: y :: t, _, _ => simp
theorem dis (s : FtraceState) (h : ValidFtrace s) (o : FtraceOps) (ho : o ∈ s.opsList) (c : Callsite) (hc : c ∈ s.sites) (e : o.enabled = true) : getSite c.ip (stepFtrace s (.disableOps o.opsId)).sites = some (fd o c) := by
  have d1' := h.1; have d2' := h.2.1; rw [nn] at d1' d2'
  simp only [stepFtrace, go o _ d2' ho]; rw [if_neg (by simp [e])]; dsimp only; rw [d1]; exact gs o c _ d1' hc
def mAll (s : FtraceState) (h : ValidFtrace s) : ∀ c ∈ s.sites, ok (fun i => activeMatchers i s.opsList) c := h.2.2.1
--nohint nn
--nohint fi
--nohint fd
--nohint bb
--nohint mm
--nohint ok
--nohint i1
--nohint d1
--nohint pc
--nohint i2
--nohint d2
--nohint oi
--nohint od
--nohint ac
--nohint mp
--nohint am
--nohint idm
--nohint goi
--nohint ipi
--nohint ipd
--nohint go
--nohint gs
--nohint l2
--nohint dis
--nohint mAll

set_option maxHeartbeats 0 in
theorem step_ok (s : FtraceState) (op : FtraceOp) (h : ValidFtrace s) : ValidFtrace (stepFtrace s op) := by
  have hv0 := h
  simp only [ValidFtrace] at h
  cases op <;> (try simp only [stepFtrace]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFtrace]); (repeat' apply And.intro)))
  · grind [NoDupNat, inFilter, inNotrace, opsMatches, getSite, activeMatchers, getSite_mem, getSite_none, getSite_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk]
  · grind [NoDupNat, inFilter, inNotrace, opsMatches, getSite, activeMatchers, getSite_mem, getSite_none, getSite_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk]
  · grind [inFilter, inNotrace, opsMatches, getSite, activeMatchers, getSite_mem, getSite_none, getSite_isNone, getSite_gs, getSite_gn, getSite_pk]
  · grind [inFilter, inNotrace, opsMatches, getSite, activeMatchers, patchedSiteCount, getSite_mem, getSite_none, getSite_isNone, getSite_gs, getSite_gn, getSite_pk]
  · grind [NoDupNat, inFilter, inNotrace, opsMatches, getSite, activeMatchers, getSite_mem, getSite_none, getSite_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk]
  · grind [NoDupNat, inFilter, inNotrace, opsMatches, getSite, activeMatchers, getSite_mem, getSite_none, getSite_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk]
  · grind [inFilter, inNotrace, opsMatches, getSite, activeMatchers, getSite_mem, getSite_none, getSite_isNone, getSite_gs, getSite_gn, getSite_pk]
  · grind [inFilter, inNotrace, opsMatches, getSite, activeMatchers, patchedSiteCount, getSite_mem, getSite_none, getSite_isNone, getSite_gs, getSite_gn, getSite_pk]
  · grind [NoDupNat, getOps, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getOps_pk]
  · grind [NoDupNat, getOps, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getOps_pk]
  · grind [inFilter, inNotrace, opsMatches, getOps, activeMatchers, getOps_mem, getOps_none, getOps_isNone, getOps_gs, getOps_gn, getOps_pk]
  · omega
  · have q := h.1; rw [nn] at q ⊢; rw [i1, ipi]; exact q
  · have q := h.2.1; rw [nn] at q ⊢; rw [idm _ _ (by intro x hx; exact hx)]; exact q
  · rename_i k _ o e n; have q := h.2.1; rw [nn] at q; rw [i1]; refine oi o _ (fun i => activeMatchers i _) (fun i => ?_) _ (mAll s h)
    have z := am i k (fun x => { x with enabled := true }) _ _ q e; have b1 : bb o i = 0 := by simp [bb, n]
    have b2 : bb { o with enabled := true } i = mm o i := by simp [bb, mm, opsMatches, inFilter, inNotrace]
    rw [b1] at z; (try dsimp only at z); rw [b2] at z; exact z
  · rename_i k _ o e n; have z := i2 o s.sites (fun c hc => (h.2.2.1 c hc).2.1); rw [i1, z]; have := h.2.2.2; omega
  · have q := h.1; rw [nn] at q ⊢; rw [d1, ipd]; exact q
  · have q := h.2.1; rw [nn] at q ⊢; rw [idm _ _ (by intro x hx; exact hx)]; exact q
  · rename_i k _ o e n; have q := h.2.1; rw [nn] at q; rw [d1]; refine od o _ (fun i => activeMatchers i _) (fun i => ?_) _ (mAll s h)
    have z := am i k (fun x => { x with enabled := false }) _ _ q e; have b1 : bb o i = mm o i := by simp at n; simp [bb, mm, n]
    have b2 : bb { o with enabled := false } i = 0 := by simp [bb]
    rw [b1] at z; (try dsimp only at z); rw [b2] at z; exact z
  · rename_i k _ o e n; have z := d2 o s.sites (fun c hc => (h.2.2.1 c hc).2.1); rw [← d1] at z; have := h.2.2.2; omega
  · grind [NoDupNat, getOps, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getOps_pk]
  · rename_i k fa fh nh _ o e n; have q := h.2.1; rw [nn] at q ⊢; have w := idm k (fun _ => { o with filterAll := fa, filterHash := fh, notraceHash := nh }) (by intro x hx; show o.opsId = k; exact goi _ _ _ e) s.opsList; rw [← w] at q; exact q
  · rename_i k fa fh nh _ o e n; have q := h.2.1; rw [nn] at q
    have z := fun i => am i k (fun _ => { o with filterAll := fa, filterHash := fh, notraceHash := nh }) _ _ q e
    have w : ∀ i, bb o i = 0 ∧ bb { o with filterAll := fa, filterHash := fh, notraceHash := nh } i = 0 := fun i => by simp at n; simp [bb, n]
    intro c hc; have y := z c.ip; rw [(w _).1] at y; (try dsimp only at y); rw [(w _).2] at y; have g := h.2.2.1 c hc; exact ⟨g.1.trans y.symm, g.2⟩
  · omega
  · have q := h.1; rw [nn] at q ⊢; rw [i1, ipi, d1, ipd]; exact q
  · rename_i k fa fh nh _ o e n; have q := h.2.1; rw [nn] at q ⊢; have w := idm k (fun _ => { o with filterAll := fa, filterHash := fh, notraceHash := nh }) (by intro x hx; show o.opsId = k; exact goi _ _ _ e) s.opsList; rw [← w] at q; exact q
  · rename_i k fa fh nh _ o e n; have q := h.2.1; rw [nn] at q; have n' : o.enabled = true := by simpa using n
    have z := fun i => am i k (fun _ => { o with filterAll := fa, filterHash := fh, notraceHash := nh }) _ _ q e
    have w : ∀ i, bb o i = mm o i ∧ bb { o with filterAll := fa, filterHash := fh, notraceHash := nh } i = mm { o with filterAll := fa, filterHash := fh, notraceHash := nh } i := fun i => by simp [bb, mm, n']
    have le : ∀ i, mm o i ≤ activeMatchers i s.opsList := fun i => by
      have z' := am i k (fun x => { x with enabled := false }) _ _ q e; rw [(w i).1] at z'; have b2 : bb { o with enabled := false } i = 0 := by simp [bb]
      (try dsimp only at z'); rw [b2] at z'; omega
    rw [i1, d1]; refine oi _ (fun i => activeMatchers i s.opsList - mm o i) (fun i => activeMatchers i _) (fun i => ?_) _ (od o _ _ (fun i => Nat.sub_add_cancel (le i)) _ (mAll s h))
    have y := z i; rw [(w i).1] at y; (try dsimp only at y); rw [(w i).2] at y; have := le i; omega
  · rename_i k fa fh nh _ o e n; have z := d2 o s.sites (fun c hc => (h.2.2.1 c hc).2.1); have v := h.2.2.2
    have y := i2 { o with filterAll := fa, filterHash := fh, notraceHash := nh } (s.sites.map (fd o)) (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; unfold fd; split
      · simp
      · exact (h.2.2.1 x hx).2.1)
    rw [← i1, ← d1] at y; rw [← d1] at z; omega
theorem run_ok (ops : List FtraceOp) : ∀ s, ValidFtrace s → ValidFtrace (runFtrace s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFtrace (initFtrace ) := by
  first | (simp [ValidFtrace, initFtrace, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk]; done) | grind [ValidFtrace, initFtrace, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk] | (simp [ValidFtrace, initFtrace, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk]; omega)
theorem reach_ok  (ops : List FtraceOp) : ValidFtrace (runFtrace (initFtrace ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFtrace (initFtrace ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFtrace, initFtrace, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk]; done) | grind [ValidFtrace, initFtrace, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk] | (simp [ValidFtrace, initFtrace, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk]; omega))
  · (simp_all [NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, initFtrace, stepFtrace, runFtrace, ValidFtrace, ftraceWitnessTrace, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidFtrace, stepFtrace, Option.isSome, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk] <;> grind [NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk])
  · (rename_i s h; (skip) <;> simp_all [ValidFtrace, stepFtrace, Option.isSome, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk] <;> grind [NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk])
  · (rename_i s h; (skip) <;> simp_all [ValidFtrace, stepFtrace, Option.isSome, NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk] <;> grind [NoDupNat, inFilter, inNotrace, opsMatches, getSite, getOps, activeMatchers, patchedSiteCount, applyInc, applyDec, getSite_mem, getSite_none, getSite_isNone, getOps_mem, getOps_none, getOps_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getSite_gs, getSite_gn, getOps_gs, getOps_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_ip_ap_id, NoDupNat_opsId_ap_id, getSite_pk, getOps_pk])
  · rename_i s o1 o2 c v h1 h2 n e1 e2 m1 m2 hc _; have g := v.2.2.1 c hc
    have t : 2 ≤ c.refCount := by rw [g.1]; exact l2 _ o1 o2 n (List.mem_filter.2 ⟨h1, by simp [e1, m1]⟩) (List.mem_filter.2 ⟨h2, by simp [e2, m2]⟩)
    refine ⟨_, dis s v o1 h1 c hc e1, ?_⟩; unfold fd; rw [if_pos m1]; simp; omega
  · rename_i s o c v h1 hc e1 m1 t _; refine ⟨_, dis s v o h1 c hc e1, ?_⟩; unfold fd; rw [if_pos m1]; simp [t]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
