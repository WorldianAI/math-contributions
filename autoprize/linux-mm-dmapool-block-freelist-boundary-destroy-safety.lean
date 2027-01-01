/-
  AutoPrize (autoprize.org), problem linux-mm-dmapool-block-freelist-boundary-destroy-safety
  Accepted 2026-12-31, proof id 59800, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDmaPage_mem (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem findDmaPage_none (k : Nat) (l : List DmaPage) (h : findDmaPage k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem findDmaPage_isNone (k : Nat) (l : List DmaPage) (h : (findDmaPage k l).isSome = false) : findDmaPage k l = none := by
  induction l <;> first | grind [findDmaPage, Option.isSome] | grind (splits := 20) [findDmaPage, Option.isSome, Option.isSome]
theorem findDmaPage_uniq (l : List DmaPage) (e : DmaPage) (hn : NoDupDmaPids l) (h : e ∈ l) : findDmaPage e.pid l = some e := by
  induction l <;> first | grind [findDmaPage, NoDupDmaPids] | grind (splits := 20) [findDmaPage, NoDupDmaPids, Option.isSome]
theorem updDmaPage_mem (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (x : DmaPage) (h : x ∈ updDmaPage k fn l) : x ∈ l ∨ ∃ e, findDmaPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDmaPage, updDmaPage] | grind (splits := 20) [findDmaPage, updDmaPage, Option.isSome]
theorem updDmaPage_same (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ e, (fn e).pid = e.pid) : findDmaPage k (updDmaPage k fn l) = (findDmaPage k l).map fn := by
  induction l <;> first | grind [findDmaPage, updDmaPage] | grind (splits := 20) [findDmaPage, updDmaPage, Option.isSome]
theorem updDmaPage_other (k j : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ e, (fn e).pid = e.pid) (h : j ≠ k) : findDmaPage j (updDmaPage k fn l) = findDmaPage j l := by
  induction l <;> first | grind [findDmaPage, updDmaPage] | grind (splits := 20) [findDmaPage, updDmaPage, Option.isSome]
theorem updDmaPage_memk (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (x : DmaPage) (hf : ∀ e, (fn e).pid = e.pid) (hn : NoDupDmaPids l) (h : x ∈ updDmaPage k fn l) : (x ∈ l ∧ x.pid ≠ k) ∨ ∃ e, findDmaPage k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDmaPage, updDmaPage, NoDupDmaPids, updDmaPage_mem, findDmaPage_mem] | grind (splits := 20) [findDmaPage, updDmaPage, NoDupDmaPids, updDmaPage_mem, findDmaPage_mem, Option.isSome]
theorem sumDmaInUse_updDmaPage (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : sumDmaInUse (updDmaPage k fn l) + (e.inUse) = sumDmaInUse l + ((fn e).inUse) := by
  induction l <;> first | grind [findDmaPage, updDmaPage, sumDmaInUse] | grind (splits := 20) [findDmaPage, updDmaPage, sumDmaInUse, Option.isSome]
theorem countEmptyPages_updDmaPage (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : countEmptyPages (updDmaPage k fn l) + ((if e.inUse == 0 then 1 else 0)) = countEmptyPages l + ((if (fn e).inUse == 0 then 1 else 0)) := by
  induction l <;> first | grind [findDmaPage, updDmaPage, countEmptyPages] | grind (splits := 20) [findDmaPage, updDmaPage, countEmptyPages, Option.isSome]
theorem sumDmaInUse_findDmaPage_le (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : (e.inUse) ≤ sumDmaInUse l := by
  induction l <;> first | grind [findDmaPage, sumDmaInUse] | grind (splits := 20) [findDmaPage, sumDmaInUse, Option.isSome]
theorem countEmptyPages_findDmaPage_le (k : Nat) (l : List DmaPage) (e : DmaPage) (h : findDmaPage k l = some e) : ((if e.inUse == 0 then 1 else 0)) ≤ countEmptyPages l := by
  induction l <;> first | grind [findDmaPage, countEmptyPages] | grind (splits := 20) [findDmaPage, countEmptyPages, Option.isSome]
theorem updDmaPage_length (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) : (updDmaPage k fn l).length = l.length := by
  induction l <;> first | grind [updDmaPage] | grind (splits := 20) [updDmaPage, Option.isSome]
theorem NoDupDmaPids_updDmaPage (k : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ e, (fn e).pid = e.pid) (h : NoDupDmaPids l) : NoDupDmaPids (updDmaPage k fn l) := by
  induction l <;> first | grind [updDmaPage, NoDupDmaPids, findDmaPage_mem, updDmaPage_mem] | grind (splits := 20) [updDmaPage, NoDupDmaPids, findDmaPage_mem, updDmaPage_mem, Option.isSome]
theorem sumDmaInUse_append (l m : List DmaPage) : sumDmaInUse (l ++ m) = sumDmaInUse l + sumDmaInUse m := by
  induction l <;> first | grind [sumDmaInUse] | grind (splits := 20) [sumDmaInUse, Option.isSome]
theorem countEmptyPages_append (l m : List DmaPage) : countEmptyPages (l ++ m) = countEmptyPages l + countEmptyPages m := by
  induction l <;> first | grind [countEmptyPages] | grind (splits := 20) [countEmptyPages, Option.isSome]
theorem NoDupDmaPids_append (l : List DmaPage) (a : DmaPage) (h : NoDupDmaPids l) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupDmaPids (l ++ [a]) := by
  induction l <;> first | grind [NoDupDmaPids] | grind (splits := 20) [NoDupDmaPids, Option.isSome]
theorem filterNonEmptyPages_len_le  (l : List DmaPage) : (filterNonEmptyPages  l).length ≤ l.length := by
  induction l <;> first | grind [filterNonEmptyPages] | grind (splits := 20) [filterNonEmptyPages, Option.isSome]
theorem filterNonEmptyPages_sub  (l : List DmaPage) (x : DmaPage) (h : x ∈ filterNonEmptyPages  l) : x ∈ l := by
  induction l <;> first | grind [filterNonEmptyPages] | grind (splits := 20) [filterNonEmptyPages, Option.isSome]
theorem sumDmaInUse_filterNonEmptyPages_eq  (l : List DmaPage) : sumDmaInUse (filterNonEmptyPages  l) = sumDmaInUse l := by
  induction l <;> first | grind [filterNonEmptyPages, sumDmaInUse] | grind (splits := 20) [filterNonEmptyPages, sumDmaInUse, Option.isSome]
theorem sumDmaInUse_filterNonEmptyPages_le  (l : List DmaPage) : sumDmaInUse (filterNonEmptyPages  l) ≤ sumDmaInUse l := by
  induction l <;> first | grind [filterNonEmptyPages, sumDmaInUse] | grind (splits := 20) [filterNonEmptyPages, sumDmaInUse, Option.isSome]
theorem countEmptyPages_filterNonEmptyPages_le  (l : List DmaPage) : countEmptyPages (filterNonEmptyPages  l) ≤ countEmptyPages l := by
  induction l <;> first | grind [filterNonEmptyPages, countEmptyPages] | grind (splits := 20) [filterNonEmptyPages, countEmptyPages, Option.isSome]
theorem filterNonEmptyPages_key  (l : List DmaPage) (x : DmaPage) (h : x ∈ filterNonEmptyPages  l) : ∃ y ∈ l, y.pid = x.pid := by
  induction l <;> first | grind [filterNonEmptyPages] | grind (splits := 20) [filterNonEmptyPages, Option.isSome]
theorem NoDupDmaPids_filterNonEmptyPages_p  (l : List DmaPage) (h : NoDupDmaPids l) : NoDupDmaPids (filterNonEmptyPages  l) := by
  induction l <;> first | grind [filterNonEmptyPages, NoDupDmaPids, filterNonEmptyPages_sub, filterNonEmptyPages_key] | grind (splits := 20) [filterNonEmptyPages, NoDupDmaPids, filterNonEmptyPages_sub, filterNonEmptyPages_key, Option.isSome]
theorem NoDupDmaPids_cat_pid (l m : List DmaPage) : NoDupDmaPids (l ++ m) ↔ NoDupDmaPids l ∧ NoDupDmaPids m ∧ ∀ x ∈ l, ∀ y ∈ m, x.pid ≠ y.pid := by
  induction l <;> first | grind [NoDupDmaPids] | grind (splits := 20) [NoDupDmaPids, Option.isSome]
theorem findDmaPage_gs (pid : Nat) (l : List DmaPage) (x : DmaPage) (h : findDmaPage pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem findDmaPage_gn (pid : Nat) (l : List DmaPage) (h : findDmaPage pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [findDmaPage] | grind (splits := 20) [findDmaPage, Option.isSome]
theorem filterNonEmptyPages_gm  (l : List DmaPage) (x : DmaPage) (h : x ∈ filterNonEmptyPages  l) : x ∈ l := by
  induction l <;> first | grind [filterNonEmptyPages] | grind (splits := 20) [filterNonEmptyPages, Option.isSome]
theorem filterNonEmptyPages_gi  (l : List DmaPage) (x : DmaPage) : x ∈ filterNonEmptyPages  l ↔ x ∈ l ∧ ¬(x.inUse == 0) := by
  induction l <;> first | grind [filterNonEmptyPages] | grind (splits := 20) [filterNonEmptyPages, Option.isSome]
theorem sumDmaInUse_app_add  (l m : List DmaPage) : sumDmaInUse  (l ++ m) = sumDmaInUse  l + sumDmaInUse  m := by
  induction l <;> first | grind [sumDmaInUse] | grind (splits := 20) [sumDmaInUse, Option.isSome]
theorem countEmptyPages_app_add  (l m : List DmaPage) : countEmptyPages  (l ++ m) = countEmptyPages  l + countEmptyPages  m := by
  induction l <;> first | grind [countEmptyPages] | grind (splits := 20) [countEmptyPages, Option.isSome]
theorem NoDupDmaPids_n_hh (l : List DmaPage) : (NoDupDmaPids l) ↔ (l.map (·.pid)).Nodup := by
  induction l with
  | nil => simp [NoDupDmaPids]
  | cons a0 t ih => simp only [NoDupDmaPids, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupDmaPids_ap_id (a : DmaPage) (l : List DmaPage) (h : NoDupDmaPids l) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupDmaPids (l ++ [a]) := by
  rw [NoDupDmaPids_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updDmaPage_pid_s_hh (pid : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf_fn : ∀ x, (fn x).pid = x.pid) : ((updDmaPage pid fn l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [updDmaPage]
  | cons a0 t ih =>
    simp only [updDmaPage, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupDmaPids_updDmaPage_id (pid : Nat) (fn : DmaPage → DmaPage) (l : List DmaPage) (hf_fn : ∀ x, (fn x).pid = x.pid) (h : NoDupDmaPids l) : NoDupDmaPids (updDmaPage pid fn l) := by
  rw [NoDupDmaPids_n_hh] at h ⊢; exact h.sublist (updDmaPage_pid_s_hh pid fn l hf_fn)
theorem filterNonEmptyPages_pid_s_hh  (l : List DmaPage) : ((filterNonEmptyPages l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [filterNonEmptyPages]
  | cons a0 t ih =>
    simp only [filterNonEmptyPages, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupDmaPids_filterNonEmptyPages_id  (l : List DmaPage) (h : NoDupDmaPids l) : NoDupDmaPids (filterNonEmptyPages l) := by
  rw [NoDupDmaPids_n_hh] at h ⊢; exact h.sublist (filterNonEmptyPages_pid_s_hh  l)
theorem sumDmaInUse_findDmaPage_fle  (k0 : Nat) (l0 : List DmaPage) (e0 : DmaPage) (h : findDmaPage k0 l0 = some e0) : e0.inUse ≤ sumDmaInUse l0 := by
  induction l0 with
  | nil => simp [findDmaPage] at h
  | cons a0 t0 ih =>
    simp only [findDmaPage] at h; split at h
    · cases h; simp only [sumDmaInUse]; omega
    · have := ih h; simp only [sumDmaInUse]; omega
theorem countEmptyPages_findDmaPage_fle  (k0 : Nat) (l0 : List DmaPage) (e0 : DmaPage) (h : findDmaPage k0 l0 = some e0) : (if e0.inUse == 0 then 1 else 0) ≤ countEmptyPages l0 := by
  induction l0 with
  | nil => simp [findDmaPage] at h
  | cons a0 t0 ih =>
    simp only [findDmaPage] at h; split at h
    · cases h; simp only [countEmptyPages]; omega
    · have := ih h; simp only [countEmptyPages]; omega
--w119
theorem fd (k : Nat) (l : List DmaPage) (p : DmaPage) (h : findDmaPage k l = some p) : p ∈ l ∧ p.pid = k := by
  induction l with
  | nil => simp [findDmaPage] at h
  | cons a t ih => simp only [findDmaPage] at h; split at h
                   · rename_i c; cases h; exact ⟨by simp, by simpa using c⟩
                   · exact ⟨by simp [(ih h).1], (ih h).2⟩
theorem fa (b k : Nat) (l : List DmaPage) (h : findAvailPage b l = some k) : ∃ p ∈ l, p.pid = k ∧ p.inUse < b := by
  induction l with
  | nil => simp [findAvailPage] at h
  | cons a t ih => simp only [findAvailPage] at h; split at h
                   · cases h; exact ⟨a, by simp, rfl, by assumption⟩
                   · obtain ⟨p, q, r⟩ := ih h; exact ⟨p, by simp [q], r⟩
theorem uu (k : Nat) (f : DmaPage → DmaPage) (l : List DmaPage) (hf : ∀ x, (f x).pid = x.pid) (hn : NoDupDmaPids l) (p : DmaPage) (hp : p ∈ l) (hk : p.pid = k) : (updDmaPage k f l).length = l.length ∧ sumDmaInUse (updDmaPage k f l) + p.inUse = sumDmaInUse l + (f p).inUse ∧ (∀ x ∈ updDmaPage k f l, x ∈ l ∨ x = f p) ∧ NoDupDmaPids (updDmaPage k f l) := by
  induction l with
  | nil => simp at hp
  | cons a t ih => simp only [updDmaPage]; split
                   · rename_i c; simp at c; have e : p = a := by rcases List.mem_cons.1 hp with g | g
                                                                 · exact g
                                                                 · exact absurd (c.trans hk.symm) (hn.1 p g)
                     subst e; refine ⟨rfl, ?_, fun x hx => ?_, fun x hx => by rw [hf]; exact hn.1 x hx, hn.2⟩
                     · simp only [sumDmaInUse]; omega
                     · rcases List.mem_cons.1 hx with g | g <;> simp [g]
                   · rename_i c; simp at c; have hp2 : p ∈ t := (List.mem_cons.1 hp).resolve_left (fun e => c (e ▸ hk))
                     obtain ⟨a1, a2, a3, a4⟩ := ih hn.2 hp2; refine ⟨by simp [a1], by simp only [sumDmaInUse]; omega, fun x hx => ?_, fun x hx => ?_, a4⟩
                     · rcases List.mem_cons.1 hx with g | g
                       · simp [g]
                       · rcases a3 x g with r | r <;> simp [r]
                     · rcases a3 x hx with r | r
                       · exact hn.1 x r
                       · rw [r, hf, hk]; exact c
theorem sl (b : Nat) (l : List DmaPage) (h : ∀ p ∈ l, p.inUse ≤ b) : sumDmaInUse l ≤ l.length * b ∧ ((∃ p ∈ l, p.inUse < b) → sumDmaInUse l < l.length * b) ∧ ∀ p ∈ l, p.inUse ≤ sumDmaInUse l := by
  induction l with
  | nil => simp [sumDmaInUse]
  | cons a t ih => have q := ih (fun p hp => h p (by simp [hp])); have r := h a (by simp); simp only [sumDmaInUse, List.length_cons, Nat.succ_mul]
                   refine ⟨by omega, ?_, fun p hp => ?_⟩
                   · rintro ⟨p, hp, h1⟩; rcases List.mem_cons.1 hp with g | g
                     · subst g; omega
                     · have := q.2.1 ⟨p, g, h1⟩; omega
                   · rcases List.mem_cons.1 hp with g | g
                     · rw [g]; omega
                     · have := q.2.2 p g; omega
theorem fn (l : List DmaPage) : (filterNonEmptyPages l).length + countEmptyPages l = l.length ∧ sumDmaInUse (filterNonEmptyPages l) = sumDmaInUse l ∧ (∀ x ∈ filterNonEmptyPages l, x ∈ l) ∧ (NoDupDmaPids l → NoDupDmaPids (filterNonEmptyPages l)) := by
  induction l with
  | nil => simp [filterNonEmptyPages, countEmptyPages]
  | cons a t ih => obtain ⟨a1, a2, a3, a4⟩ := ih; simp only [filterNonEmptyPages, countEmptyPages, sumDmaInUse]; split
                   · rename_i c; simp at c; refine ⟨by simp only [List.length_cons]; omega, by omega, fun x hx => by simp [a3 x hx], fun h => a4 h.2⟩
                   · refine ⟨by simp only [List.length_cons]; omega, by simp only [sumDmaInUse]; omega, fun x hx => ?_, fun h => ⟨fun x hx => h.1 x (a3 x hx), a4 h.2⟩⟩
                     rcases List.mem_cons.1 hx with g | g
                     · simp [g]
                     · simp [a3 x g]
theorem v1 (s : DmaPoolState) (k : Nat) (h : ValidDmaPool s) (h0 : ¬ s.destroyed = true) (e : findAvailPage s.blocksPerPage s.pages = some k) : ValidDmaPool { s with pages := updDmaPage k (fun p => { p with inUse := p.inUse + 1 }) s.pages, inUseBlocks := s.inUseBlocks + 1, freeBlocks := s.freeBlocks - 1, allocCount := s.allocCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; obtain ⟨p, hp, hk, hl⟩ := fa _ _ _ e
  have u := uu k (fun p => { p with inUse := p.inUse + 1 }) s.pages (fun _ => rfl) b2 p hp hk
  have z := (sl s.blocksPerPage s.pages (fun p hp => (b3 p hp).2)).2.1 ⟨p, hp, hl⟩; dsimp only at u
  refine ⟨b1, u.2.2.2, fun x hx => ?_, by dsimp only; rw [u.1]; exact b4, by dsimp only; omega, by dsimp only; rw [u.1]; omega, by dsimp only; rw [u.1]; exact b7, by dsimp only; omega, fun q => absurd q h0⟩
  rcases u.2.2.1 x hx with g | g
  · exact b3 x g
  · rw [g]; exact ⟨(b3 p hp).1, hl⟩
theorem v2 (s : DmaPoolState) (h : ValidDmaPool s) (h0 : ¬ s.destroyed = true) (e : ¬ s.maxPages ≤ s.pages.length) : ValidDmaPool { s with pages := { pid := s.nextPid, inUse := 1 } :: s.pages, nextPid := s.nextPid + 1, inUseBlocks := s.inUseBlocks + 1, freeBlocks := s.freeBlocks + (s.blocksPerPage - 1), allocCount := s.allocCount + 1, pageAllocCount := s.pageAllocCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  refine ⟨b1, ⟨fun x hx => ?_, b2⟩, fun x hx => ?_, by simp only [List.length_cons]; omega, by simp only [sumDmaInUse]; omega, by simp only [List.length_cons, Nat.succ_mul]; omega, by simp only [List.length_cons]; omega, by dsimp only; omega, fun q => absurd q h0⟩
  · have := (b3 x hx).1; dsimp only; omega
  · rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact ⟨Nat.lt_succ_self _, b1⟩
    · have := b3 x g; exact ⟨by dsimp only; omega, this.2⟩
theorem v3 (s : DmaPoolState) (k : Nat) (p : DmaPage) (h : ValidDmaPool s) (h0 : ¬ s.destroyed = true) (e : findDmaPage k s.pages = some p) (e1 : ¬ (p.inUse == 0) = true) : ValidDmaPool { s with pages := updDmaPage k (fun x => { x with inUse := x.inUse - 1 }) s.pages, inUseBlocks := s.inUseBlocks - 1, freeBlocks := s.freeBlocks + 1, freeCount := s.freeCount + 1 } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; obtain ⟨hp, hk⟩ := fd _ _ _ e; simp at e1
  have u := uu k (fun p => { p with inUse := p.inUse - 1 }) s.pages (fun _ => rfl) b2 p hp hk
  have z := (sl s.blocksPerPage s.pages (fun p hp => (b3 p hp).2)).2.2 p hp; dsimp only at u
  refine ⟨b1, u.2.2.2, fun x hx => ?_, by dsimp only; rw [u.1]; exact b4, by dsimp only; omega, by dsimp only; rw [u.1]; omega, by dsimp only; rw [u.1]; exact b7, by dsimp only; omega, fun q => absurd q h0⟩
  rcases u.2.2.1 x hx with g | g
  · exact b3 x g
  · have := b3 p hp; rw [g]; exact ⟨this.1, by dsimp only; omega⟩
theorem v4 (s : DmaPoolState) (h : ValidDmaPool s) (h0 : ¬ s.destroyed = true) : ValidDmaPool { s with pages := filterNonEmptyPages s.pages, freeBlocks := s.freeBlocks - countEmptyPages s.pages * s.blocksPerPage, pageFreeCount := s.pageFreeCount + countEmptyPages s.pages } := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h; obtain ⟨a1, a2, a3, a4⟩ := fn s.pages
  have z := (sl s.blocksPerPage (filterNonEmptyPages s.pages) (fun p hp => (b3 p (a3 p hp)).2)).1
  have m : s.pages.length * s.blocksPerPage = (filterNonEmptyPages s.pages).length * s.blocksPerPage + countEmptyPages s.pages * s.blocksPerPage := by rw [← Nat.add_mul, a1]
  exact ⟨b1, a4 b2, fun x hx => b3 x (a3 x hx), by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, b8, fun q => absurd q h0⟩
--nohint fd
--nohint fa
--nohint uu
--nohint sl
--nohint fn
--nohint v1
--nohint v2
--nohint v3
--nohint v4
--stepalt have q := v1 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := v2 s hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := v3 s _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
--stepalt have q := v4 s hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2
theorem fo (b : Nat) (l : List DmaPage) (h : findAvailPage b l = none) : l.length * b ≤ sumDmaInUse l := by
  induction l with
  | nil => simp [sumDmaInUse]
  | cons a t ih => simp only [findAvailPage] at h; split at h
                   · cases h
                   · have := ih h; simp only [sumDmaInUse, List.length_cons, Nat.add_mul]; omega
theorem av (s : DmaPoolState) (h : ValidDmaPool s) (h1 : 0 < s.freeBlocks) : ∃ k, findAvailPage s.blocksPerPage s.pages = some k := by
  cases e : findAvailPage s.blocksPerPage s.pages with
  | some k => exact ⟨k, rfl⟩
  | none => have := fo _ _ e; have := h.2.2.2.2.1; have := h.2.2.2.2.2.1; omega
theorem nv (s : DmaPoolState) (h : ValidDmaPool s) (h1 : s.freeBlocks = 0) : findAvailPage s.blocksPerPage s.pages = none := by
  cases e : findAvailPage s.blocksPerPage s.pages with
  | none => rfl
  | some k => obtain ⟨p, p1, _, p3⟩ := fa _ _ _ e; have := (sl s.blocksPerPage s.pages (fun x hx => (h.2.2.1 x hx).2)).2.1 ⟨p, p1, p3⟩; have := h.2.2.2.2.1; have := h.2.2.2.2.2.1; omega
theorem ds (ops : List DmaPoolOp) : ∀ s, s.destroyed = true → runDmaPool s ops = s := by
  induction ops with
  | nil => intro s _; rfl
  | cons a t ih => intro s h; have e : stepDmaPool s a = s := by cases a <;> simp [stepDmaPool, h]
                   simp only [runDmaPool]; rw [e]; exact ih s h
--nohint fo
--nohint av
--nohint nv
--nohint ds

theorem step_ok (s : DmaPoolState) (op : DmaPoolOp) (h : ValidDmaPool s) : ValidDmaPool (stepDmaPool s op) := by
  have hv0 := h
  simp only [ValidDmaPool] at h
  cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDmaPool]); (repeat' apply And.intro) <;> first | omega | (have q := v1 s _ hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2) | (have q := v2 s hv0 (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2) | (have q := v3 s _ _ hv0 (by assumption) (by assumption) (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2) | (have q := v4 s hv0 (by assumption); first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2.1 | exact q.2.2.2.2.1 | exact q.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.1 | exact q.2.2.2.2.2.2.2.2) | grind [ValidDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle] | ((try have q0 := sumDmaInUse_findDmaPage_fle (h := by assumption) ..); (try have q1 := countEmptyPages_findDmaPage_fle (h := by assumption) ..); first | omega | grind [ValidDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]) | grind (splits := 20) [ValidDmaPool, Option.isSome, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]) | ((skip) <;> grind [ValidDmaPool, Option.isSome, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]) | (simp_all [Option.isSome]; grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]) | grind (splits := 25) (ematch := 10) [ValidDmaPool, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
theorem run_ok (ops : List DmaPoolOp) : ∀ s, ValidDmaPool s → ValidDmaPool (runDmaPool s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDmaPool (initDmaPool ) := by
  first | (simp [ValidDmaPool, initDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]; done) | grind [ValidDmaPool, initDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle] | (simp [ValidDmaPool, initDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]; omega)
theorem reach_ok  (ops : List DmaPoolOp) : ValidDmaPool (runDmaPool (initDmaPool ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDmaPool (initDmaPool ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDmaPool, initDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]; done) | grind [ValidDmaPool, initDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle] | (simp [ValidDmaPool, initDmaPool, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]; omega))
  · rename_i s h h1 h2
    obtain ⟨k, e⟩ := av s h h2
    simp [stepDmaPool, h1, e]
  · rename_i s h h1 h2
    obtain ⟨k, e⟩ := av s h h2
    simp [stepDmaPool, h1, e]
  · rename_i s h h1 h2
    obtain ⟨k, e⟩ := av s h h2
    simp [stepDmaPool, h1, e]
  · rename_i s h h1 h2 h3
    have e := nv s h h2
    simp [stepDmaPool, h1, e, h3]
  · rename_i s h h1 h2 h3
    have e := nv s h h2
    simp [stepDmaPool, h1, e, h3]
  · (simp_all [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, initDmaPool, stepDmaPool, runDmaPool, NoDupDmaPids, ValidDmaPool, dmaPoolWitnessTrace, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]; done)
  · (simp_all [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, initDmaPool, stepDmaPool, runDmaPool, NoDupDmaPids, ValidDmaPool, dmaPoolWitnessTrace, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]; done)
  · (rename_i s ops x h; induction ops generalizing s with
       | nil => first | assumption | (simp_all [runDmaPool]; done)
       | cons op t ih =>
         simp only [runDmaPool] at *
         apply ih <;> (cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | assumption | omega | (simp_all; done) | grind [ValidDmaPool, Option.isSome, findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
  · rename_i s ops h h1
    rw [ds ops s h1]; exact (h.2.2.2.2.2.2.2.2 h1).1
  · rename_i s ops h h1
    rw [ds ops s h1]; exact (h.2.2.2.2.2.2.2.2 h1).2.1
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDmaPool]) <;> (repeat' split) <;> first | rfl | grind [findDmaPage, findAvailPage, updDmaPage, sumDmaInUse, countEmptyPages, filterNonEmptyPages, NoDupDmaPids, findDmaPage_mem, findDmaPage_none, findDmaPage_isNone, findDmaPage_uniq, updDmaPage_mem, updDmaPage_same, updDmaPage_other, updDmaPage_memk, sumDmaInUse_updDmaPage, countEmptyPages_updDmaPage, sumDmaInUse_findDmaPage_le, countEmptyPages_findDmaPage_le, updDmaPage_length, NoDupDmaPids_updDmaPage, sumDmaInUse_append, countEmptyPages_append, NoDupDmaPids_append, filterNonEmptyPages_len_le, filterNonEmptyPages_sub, sumDmaInUse_filterNonEmptyPages_eq, sumDmaInUse_filterNonEmptyPages_le, countEmptyPages_filterNonEmptyPages_le, filterNonEmptyPages_key, NoDupDmaPids_filterNonEmptyPages_p, NoDupDmaPids_cat_pid, findDmaPage_gs, findDmaPage_gn, filterNonEmptyPages_gm, filterNonEmptyPages_gi, sumDmaInUse_app_add, countEmptyPages_app_add, NoDupDmaPids_ap_id, NoDupDmaPids_updDmaPage_id, NoDupDmaPids_filterNonEmptyPages_id, sumDmaInUse_findDmaPage_fle, countEmptyPages_findDmaPage_fle]))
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
