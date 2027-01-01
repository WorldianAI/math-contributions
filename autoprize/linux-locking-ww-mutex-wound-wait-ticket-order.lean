/-
  AutoPrize (autoprize.org), problem linux-locking-ww-mutex-wound-wait-ticket-order
  Accepted 2026-12-31, proof id 60037, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findCtx_mem (k : Nat) (l : List WwCtx) (e : WwCtx) (h : findCtx k l = some e) : e ∈ l ∧ e.tid = k := by
  induction l <;> first | grind [findCtx] | grind (splits := 20) [findCtx, Option.isSome]
theorem findCtx_none (k : Nat) (l : List WwCtx) (h : findCtx k l = none) : ∀ e ∈ l, e.tid ≠ k := by
  induction l <;> first | grind [findCtx] | grind (splits := 20) [findCtx, Option.isSome]
theorem findCtx_isNone (k : Nat) (l : List WwCtx) (h : (findCtx k l).isSome = false) : findCtx k l = none := by
  induction l <;> first | grind [findCtx, Option.isSome] | grind (splits := 20) [findCtx, Option.isSome, Option.isSome]
theorem findLock_mem (k : Nat) (l : List WwLock) (e : WwLock) (h : findLock k l = some e) : e ∈ l ∧ e.lockId = k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_none (k : Nat) (l : List WwLock) (h : findLock k l = none) : ∀ e ∈ l, e.lockId ≠ k := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_isNone (k : Nat) (l : List WwLock) (h : (findLock k l).isSome = false) : findLock k l = none := by
  induction l <;> first | grind [findLock, Option.isSome] | grind (splits := 20) [findLock, Option.isSome, Option.isSome]
theorem removeLock_len (k : Nat) (l : List WwLock) (e : WwLock) (h : findLock k l = some e) : (removeLock k l).length + 1 = l.length := by
  induction l <;> first | grind [findLock, removeLock] | grind (splits := 20) [findLock, removeLock, Option.isSome]
theorem removeLock_mem (k : Nat) (l : List WwLock) (x : WwLock) (h : x ∈ removeLock k l) : x ∈ l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem markWounded_len_le (tid : Nat) (l : List WwCtx) : (markWounded tid l).length ≤ l.length := by
  induction l <;> first | grind [markWounded] | grind (splits := 20) [markWounded, Option.isSome]
theorem markWounded_len_eq (tid : Nat) (l : List WwCtx) : (markWounded tid l).length = l.length := by
  induction l <;> first | grind [markWounded] | grind (splits := 20) [markWounded, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem holdsAnyLock_ex_owner (k : Nat) (l : List WwLock) : holdsAnyLock k l = true ↔ ∃ e ∈ l, e.owner = k := by
  induction l <;> first | grind [holdsAnyLock] | grind (splits := 20) [holdsAnyLock, Option.isSome]
theorem findCtx_gs (tid : Nat) (l : List WwCtx) (x : WwCtx) (h : findCtx tid l = some x) : x ∈ l ∧ (x.tid == tid) := by
  induction l <;> first | grind [findCtx] | grind (splits := 20) [findCtx, Option.isSome]
theorem findCtx_gn (tid : Nat) (l : List WwCtx) (h : findCtx tid l = none) : ∀ x ∈ l, ¬(x.tid == tid) := by
  induction l <;> first | grind [findCtx] | grind (splits := 20) [findCtx, Option.isSome]
theorem findLock_gs (lid : Nat) (l : List WwLock) (x : WwLock) (h : findLock lid l = some x) : x ∈ l ∧ (x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem findLock_gn (lid : Nat) (l : List WwLock) (h : findLock lid l = none) : ∀ x ∈ l, ¬(x.lockId == lid) := by
  induction l <;> first | grind [findLock] | grind (splits := 20) [findLock, Option.isSome]
theorem removeLock_gm (lid : Nat) (l : List WwLock) (x : WwLock) (h : x ∈ removeLock lid l) : x ∈ l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_gk (lid : Nat) (l : List WwLock) (x : WwLock) (h : x ∈ l) (hc : ¬(x.lockId == lid)) : x ∈ removeLock lid l := by
  induction l <;> first | grind [removeLock] | grind (splits := 20) [removeLock, Option.isSome]
theorem removeLock_findLock_gl (lid : Nat) (l : List WwLock) (h : (findLock lid l).isSome = true) : (removeLock lid l).length + 1 = l.length := by
  induction l <;> first | grind [removeLock, findLock, Option.isSome] | grind (splits := 20) [removeLock, findLock, Option.isSome, Option.isSome]
theorem holdsAnyLock_gx (tid : Nat) (l : List WwLock) : holdsAnyLock tid l = true ↔ ∃ x ∈ l, ((x.owner == tid)) := by
  induction l <;> first | grind [holdsAnyLock] | grind (splits := 20) [holdsAnyLock, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem holdsAnyLock_app_or (tid : Nat) (l m : List WwLock) : holdsAnyLock tid (l ++ m) = (holdsAnyLock tid l || holdsAnyLock tid m) := by
  induction l <;> first | grind [holdsAnyLock] | grind (splits := 20) [holdsAnyLock, Option.isSome]
theorem removeCtx_pm (k : Nat) (l : List WwCtx) (x : WwCtx) (h : x ∈ (removeCtx k l).1) : x ∈ l := by
  induction l <;> first | grind [removeCtx] | grind (splits := 20) [removeCtx, Option.isSome]
theorem removeCtx_pl (k : Nat) (l : List WwCtx) (h : (removeCtx k l).2 = true) : (removeCtx k l).1.length + 1 = l.length := by
  induction l <;> first | grind [removeCtx] | grind (splits := 20) [removeCtx, Option.isSome]
theorem removeCtx_pf (k : Nat) (l : List WwCtx) (h : (removeCtx k l).2 = false) : (removeCtx k l).1 = l := by
  induction l <;> first | grind [removeCtx] | grind (splits := 20) [removeCtx, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_tid_ap_id (a : WwCtx) (l : List WwCtx) (h : NoDupNat (l.map (·.tid))) (h2 : ∀ x ∈ l, x.tid ≠ a.tid) : NoDupNat ((l ++ [a]).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem markWounded_tid_s_hh (tid : Nat) (l : List WwCtx) : ((markWounded tid l).map (·.tid)).Sublist (l.map (·.tid)) := by
  induction l with
  | nil => simp [markWounded]
  | cons a0 t ih =>
    simp only [markWounded, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_tid_markWounded_id (tid : Nat) (l : List WwCtx) (h : NoDupNat (l.map (·.tid))) : NoDupNat ((markWounded tid l).map (·.tid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (markWounded_tid_s_hh tid l)
theorem NoDupNat_stamp_ap_id (a : WwCtx) (l : List WwCtx) (h : NoDupNat (l.map (·.stamp))) (h2 : ∀ x ∈ l, x.stamp ≠ a.stamp) : NoDupNat ((l ++ [a]).map (·.stamp)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem markWounded_stamp_s_hh (tid : Nat) (l : List WwCtx) : ((markWounded tid l).map (·.stamp)).Sublist (l.map (·.stamp)) := by
  induction l with
  | nil => simp [markWounded]
  | cons a0 t ih =>
    simp only [markWounded, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_stamp_markWounded_id (tid : Nat) (l : List WwCtx) (h : NoDupNat (l.map (·.stamp))) : NoDupNat ((markWounded tid l).map (·.stamp)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (markWounded_stamp_s_hh tid l)
theorem NoDupNat_lockId_ap_id (a : WwLock) (l : List WwLock) (h : NoDupNat (l.map (·.lockId))) (h2 : ∀ x ∈ l, x.lockId ≠ a.lockId) : NoDupNat ((l ++ [a]).map (·.lockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem removeLock_lockId_s_hh (lid : Nat) (l : List WwLock) : ((removeLock lid l).map (·.lockId)).Sublist (l.map (·.lockId)) := by
  induction l with
  | nil => simp [removeLock]
  | cons a0 t ih =>
    simp only [removeLock, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_lockId_removeLock_id (lid : Nat) (l : List WwLock) (h : NoDupNat (l.map (·.lockId))) : NoDupNat ((removeLock lid l).map (·.lockId)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (removeLock_lockId_s_hh lid l)
--w152
theorem nd (l : List Nat) : NoDupNat l ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a t ih => simp [NoDupNat, ih]
theorem rc (k : Nat) (l : List WwCtx) : (removeCtx k l).1.Sublist l ∧ (((removeCtx k l).2 = true ∧ (removeCtx k l).1.length + 1 = l.length) ∨ ((removeCtx k l).2 = false ∧ (removeCtx k l).1 = l)) ∧ ∀ x ∈ l, x.tid ≠ k → x ∈ (removeCtx k l).1 := by
  induction l with
  | nil => simp [removeCtx]
  | cons a t ih => simp only [removeCtx]; split
                   · rename_i c; simp at c; refine ⟨List.sublist_cons_self _ _, Or.inl ⟨rfl, rfl⟩, fun x hx hn => ?_⟩
                     rcases List.mem_cons.1 hx with g | g
                     · rw [g] at hn; exact absurd c hn
                     · exact g
                   · obtain ⟨p, q, r⟩ := ih; refine ⟨p.cons_cons _, ?_, fun x hx hn => ?_⟩
                     · rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
                       · exact Or.inl ⟨q1, by simp only [List.length_cons]; omega⟩
                       · exact Or.inr ⟨q1, by simp only [q2]⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · rw [g]; exact List.mem_cons_self
                       · exact List.mem_cons_of_mem _ (r x g hn)
theorem mw (k : Nat) (l : List WwCtx) : (markWounded k l).map (fun c => c.tid) = l.map (fun c => c.tid) ∧ (markWounded k l).map (fun c => c.stamp) = l.map (fun c => c.stamp) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a t ih => simp only [markWounded]; split <;> simp [ih]
theorem rs (k : Nat) (l : List WwLock) : (removeLock k l).Sublist l ∧ ∀ e, findLock k l = some e → (removeLock k l).length + 1 = l.length := by
  induction l with
  | nil => simp [removeLock, findLock]
  | cons a t ih => simp only [removeLock, findLock]; split
                   · exact ⟨List.sublist_cons_self _ _, fun _ _ => rfl⟩
                   · exact ⟨ih.1.cons_cons _, fun e he => by simp only [List.length_cons]; rw [ih.2 e he]⟩
theorem fc (k : Nat) (l : List WwCtx) : (∀ c, findCtx k l = some c → c ∈ l ∧ c.tid = k) ∧ (findCtx k l = none → ∀ c ∈ l, c.tid ≠ k) := by
  induction l with
  | nil => simp [findCtx]
  | cons a t ih => simp only [findCtx]; split
                   · rename_i c; simp at c; exact ⟨fun x h => by cases h; exact ⟨by simp, c⟩, by simp⟩
                   · rename_i c; simp at c; exact ⟨fun x h => by have := ih.1 x h; exact ⟨by simp [this.1], this.2⟩, fun h x hx => by rcases List.mem_cons.1 hx with g | g; (· rw [g]; exact c); (· exact ih.2 h x g)⟩
theorem fl (k : Nat) (l : List WwLock) (h : findLock k l = none) : ∀ c ∈ l, c.lockId ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [findLock] at h; split at h
                   · cases h
                   · rename_i c; simp at c; intro x hx; rcases List.mem_cons.1 hx with g | g
                     · rw [g]; exact c
                     · exact ih h x g
theorem ha (k : Nat) (l : List WwLock) (h : ¬ holdsAnyLock k l = true) : ∀ c ∈ l, c.owner ≠ k := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [holdsAnyLock, Bool.or_eq_true, not_or, beq_iff_eq] at h; intro x hx; rcases List.mem_cons.1 hx with g | g
                   · rw [g]; exact h.1
                   · exact ih h.2 x g
theorem na (l : List Nat) (a : Nat) (h : NoDupNat l) (h1 : ∀ x ∈ l, x ≠ a) : NoDupNat (l ++ [a]) := by
  rw [nd] at h ⊢; rw [List.nodup_append]; exact ⟨h, by simp, fun x hx b hb e => by simp at hb; subst hb; exact h1 x hx e⟩
theorem step_ok (s : WwState) (op : WwOp) (h : ValidWw s) : ValidWw (stepWw s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases op with
  | acquireInit k =>
    simp only [stepWw]; split
    · exact h0
    · rename_i c; simp only [Option.not_isSome_iff_eq_none] at c; have q := (fc k s.ctxs).2 c
      refine ⟨?_, ?_, ?_, h4, ?_, h6, by simp only [List.length_append, List.length_singleton]; omega⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]; exact na _ _ h1 (fun x hx => by obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; rw [← y2]; exact q y y1)
      · simp only [List.map_append, List.map_cons, List.map_nil]; exact na _ _ h2 (fun x hx => by obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; have := h3 y y1; have y2 : y.stamp = x := y2; intro z; have z : x = s.nextStamp := z; omega)
      · intro x hx; rcases List.mem_append.1 hx with g | g
        · have := h3 x g; simp only; omega
        · simp at g; rw [g]; exact Nat.lt_succ_self _
      · intro l hl; obtain ⟨c, c1, c2⟩ := h5 l hl; exact ⟨c, List.mem_append_left _ c1, c2⟩
  | wwLock k i =>
    simp only [stepWw]; split
    · exact h0
    · rename_i rq e; split
      · rename_i f; refine ⟨h1, h2, h3, ?_, ?_, by simp only [List.length_append, List.length_singleton]; omega, h7⟩
        · simp only [List.map_append, List.map_cons, List.map_nil]; exact na _ _ h4 (fun x hx => by obtain ⟨y, y1, y2⟩ := List.mem_map.1 hx; rw [← y2]; exact fl _ _ f y y1)
        · intro l hl; rcases List.mem_append.1 hl with g | g
          · exact h5 l g
          · simp at g; rw [g]; have := (fc k s.ctxs).1 _ e; exact ⟨rq, this.1, this.2⟩
      · split
        · exact h0
        · split
          · exact h0
          · split
            · rename_i lk _ _ _ _ _ _; have m := mw lk.owner s.ctxs
              refine ⟨by simp only [m.1]; exact h1, by simp only [m.2]; exact h2, ?_, h4, ?_, h6, ?_⟩
              · intro x hx; have : x.stamp ∈ s.ctxs.map (fun c => c.stamp) := by rw [← m.2]; exact List.mem_map_of_mem hx
                obtain ⟨y, y1, y2⟩ := List.mem_map.1 this; have := h3 y y1; simp only at y2 ⊢; omega
              · intro l hl; obtain ⟨c, c1, c2⟩ := h5 l hl; have : c.tid ∈ (markWounded lk.owner s.ctxs).map (fun c => c.tid) := by rw [m.1]; exact List.mem_map_of_mem c1
                obtain ⟨y, y1, y2⟩ := List.mem_map.1 this; exact ⟨y, y1, y2.trans c2⟩
              · have := congrArg List.length m.1; simp only [List.length_map] at this; simp only; omega
            · exact h0
  | wwUnlock k i =>
    simp only [stepWw]; split
    · rename_i lk e; split
      · have r := rs i s.locks; have l := r.2 _ e
        exact ⟨h1, h2, h3, (nd _).2 (((nd _).1 h4).sublist (r.1.map _)), fun x hx => h5 x (r.1.subset hx), by simp only; omega, h7⟩
      · exact h0
    · exact h0
  | acquireFini k =>
    simp only [stepWw]; split
    · exact h0
    · rename_i c; have q := ha _ _ c; obtain ⟨r1, r2, r3⟩ := rc k s.ctxs; split
      · rename_i d; rcases r2 with ⟨_, l⟩ | ⟨l, _⟩
        · exact ⟨(nd _).2 (((nd _).1 h1).sublist (r1.map _)), (nd _).2 (((nd _).1 h2).sublist (r1.map _)), fun x hx => h3 x (r1.subset hx), h4, fun l hl => by obtain ⟨c, c1, c2⟩ := h5 l hl; exact ⟨c, r3 c c1 (by rw [c2]; exact q l hl), c2⟩, h6, by simp only; omega⟩
        · rw [l] at d; cases d
      · exact h0
--nohint nd
--nohint rc
--nohint mw
--nohint rs
--nohint fc
--nohint fl
--nohint ha
--nohint na
--nohint step_ok


theorem run_ok (ops : List WwOp) : ∀ s, ValidWw s → ValidWw (runWw s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidWw (initWw ) := by
  first | (simp [ValidWw, initWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; done) | grind [ValidWw, initWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id] | (simp [ValidWw, initWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; omega)
theorem reach_ok  (ops : List WwOp) : ValidWw (runWw (initWw ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runWw (initWw ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidWw, initWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; done) | grind [ValidWw, initWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id] | (simp [ValidWw, initWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; omega))
  · (simp_all [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, initWw, stepWw, runWw, ValidWw, wwWitnessTrace, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; done)
  · (simp_all [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, initWw, stepWw, runWw, ValidWw, wwWitnessTrace, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; done)
  · grind [ValidWw, stepWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]
  · grind [ValidWw, stepWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]
  · grind [ValidWw, stepWw, NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]
  · (simp_all [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, initWw, stepWw, runWw, ValidWw, wwWitnessTrace, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; done)
  · (simp_all [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, initWw, stepWw, runWw, ValidWw, wwWitnessTrace, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepWw]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, findCtx, findLock, removeCtx, removeLock, markWounded, holdsAnyLock, findCtx_mem, findCtx_none, findCtx_isNone, findLock_mem, findLock_none, findLock_isNone, removeLock_len, removeLock_mem, NoDupNat_append, markWounded_len_le, markWounded_len_eq, NoDupNat_app, NoDupNat_cat, holdsAnyLock_ex_owner, findCtx_gs, findCtx_gn, findLock_gs, findLock_gn, removeLock_gm, removeLock_gk, removeLock_findLock_gl, holdsAnyLock_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, holdsAnyLock_app_or, removeCtx_pm, removeCtx_pl, removeCtx_pf, NoDupNat_tid_ap_id, NoDupNat_tid_markWounded_id, NoDupNat_stamp_ap_id, NoDupNat_stamp_markWounded_id, NoDupNat_lockId_ap_id, NoDupNat_lockId_removeLock_id]))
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
