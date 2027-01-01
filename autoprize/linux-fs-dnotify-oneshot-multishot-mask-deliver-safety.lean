/-
  AutoPrize (autoprize.org), problem linux-fs-dnotify-oneshot-multishot-mask-deliver-safety
  Accepted 2026-12-31, proof id 59765, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findDnWatch_mem (k : Nat) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : e ∈ l ∧ e.fd = k := by
  induction l <;> first | grind [findDnWatch] | grind (splits := 20) [findDnWatch, Option.isSome]
theorem findDnWatch_none (k : Nat) (l : List DnWatch) (h : findDnWatch k l = none) : ∀ e ∈ l, e.fd ≠ k := by
  induction l <;> first | grind [findDnWatch] | grind (splits := 20) [findDnWatch, Option.isSome]
theorem findDnWatch_isNone (k : Nat) (l : List DnWatch) (h : (findDnWatch k l).isSome = false) : findDnWatch k l = none := by
  induction l <;> first | grind [findDnWatch, Option.isSome] | grind (splits := 20) [findDnWatch, Option.isSome, Option.isSome]
theorem findDnWatch_uniq (l : List DnWatch) (e : DnWatch) (hn : NoDupDnFds l) (h : e ∈ l) : findDnWatch e.fd l = some e := by
  induction l <;> first | grind [findDnWatch, NoDupDnFds] | grind (splits := 20) [findDnWatch, NoDupDnFds, Option.isSome]
theorem updDnWatch_mem (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (x : DnWatch) (h : x ∈ updDnWatch k fn l) : x ∈ l ∨ ∃ e, findDnWatch k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDnWatch, updDnWatch] | grind (splits := 20) [findDnWatch, updDnWatch, Option.isSome]
theorem updDnWatch_same (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (hf : ∀ e, (fn e).fd = e.fd) : findDnWatch k (updDnWatch k fn l) = (findDnWatch k l).map fn := by
  induction l <;> first | grind [findDnWatch, updDnWatch] | grind (splits := 20) [findDnWatch, updDnWatch, Option.isSome]
theorem updDnWatch_other (k j : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (hf : ∀ e, (fn e).fd = e.fd) (h : j ≠ k) : findDnWatch j (updDnWatch k fn l) = findDnWatch j l := by
  induction l <;> first | grind [findDnWatch, updDnWatch] | grind (splits := 20) [findDnWatch, updDnWatch, Option.isSome]
theorem updDnWatch_memk (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (x : DnWatch) (hf : ∀ e, (fn e).fd = e.fd) (hn : NoDupDnFds l) (h : x ∈ updDnWatch k fn l) : (x ∈ l ∧ x.fd ≠ k) ∨ ∃ e, findDnWatch k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findDnWatch, updDnWatch, NoDupDnFds, updDnWatch_mem, findDnWatch_mem] | grind (splits := 20) [findDnWatch, updDnWatch, NoDupDnFds, updDnWatch_mem, findDnWatch_mem, Option.isSome]
theorem sumDnFired_updDnWatch (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : sumDnFired (updDnWatch k fn l) + (e.firedCount) = sumDnFired l + ((fn e).firedCount) := by
  induction l <;> first | grind [findDnWatch, updDnWatch, sumDnFired] | grind (splits := 20) [findDnWatch, updDnWatch, sumDnFired, Option.isSome]
theorem sumDnFired_findDnWatch_le (k : Nat) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : (e.firedCount) ≤ sumDnFired l := by
  induction l <;> first | grind [findDnWatch, sumDnFired] | grind (splits := 20) [findDnWatch, sumDnFired, Option.isSome]
theorem updDnWatch_length (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) : (updDnWatch k fn l).length = l.length := by
  induction l <;> first | grind [updDnWatch] | grind (splits := 20) [updDnWatch, Option.isSome]
theorem NoDupDnFds_updDnWatch (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (hf : ∀ e, (fn e).fd = e.fd) (h : NoDupDnFds l) : NoDupDnFds (updDnWatch k fn l) := by
  induction l <;> first | grind [updDnWatch, NoDupDnFds, findDnWatch_mem, updDnWatch_mem] | grind (splits := 20) [updDnWatch, NoDupDnFds, findDnWatch_mem, updDnWatch_mem, Option.isSome]
theorem sumDnFired_append (l m : List DnWatch) : sumDnFired (l ++ m) = sumDnFired l + sumDnFired m := by
  induction l <;> first | grind [sumDnFired] | grind (splits := 20) [sumDnFired, Option.isSome]
theorem NoDupDnFds_append (l : List DnWatch) (a : DnWatch) (h : NoDupDnFds l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupDnFds (l ++ [a]) := by
  induction l <;> first | grind [NoDupDnFds] | grind (splits := 20) [NoDupDnFds, Option.isSome]
theorem applyDnEvent_len_le (effEv : Nat) (l : List DnWatch) : (applyDnEvent effEv l).length ≤ l.length := by
  induction l <;> first | grind [applyDnEvent] | grind (splits := 20) [applyDnEvent, Option.isSome]
theorem applyDnEvent_len_eq (effEv : Nat) (l : List DnWatch) : (applyDnEvent effEv l).length = l.length := by
  induction l <;> first | grind [applyDnEvent] | grind (splits := 20) [applyDnEvent, Option.isSome]
theorem applyDnEvent_key (effEv : Nat) (l : List DnWatch) (x : DnWatch) (h : x ∈ applyDnEvent effEv l) : ∃ y ∈ l, y.fd = x.fd := by
  induction l <;> first | grind [applyDnEvent] | grind (splits := 20) [applyDnEvent, Option.isSome]
theorem NoDupDnFds_applyDnEvent_p (effEv : Nat) (l : List DnWatch) (h : NoDupDnFds l) : NoDupDnFds (applyDnEvent effEv l) := by
  induction l <;> first | grind [applyDnEvent, NoDupDnFds, applyDnEvent_key] | grind (splits := 20) [applyDnEvent, NoDupDnFds, applyDnEvent_key, Option.isSome]
theorem NoDupDnFds_cat_fd (l m : List DnWatch) : NoDupDnFds (l ++ m) ↔ NoDupDnFds l ∧ NoDupDnFds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.fd ≠ y.fd := by
  induction l <;> first | grind [NoDupDnFds] | grind (splits := 20) [NoDupDnFds, Option.isSome]
theorem findDnWatch_gs (fd : Nat) (l : List DnWatch) (x : DnWatch) (h : findDnWatch fd l = some x) : x ∈ l ∧ (x.fd == fd) := by
  induction l <;> first | grind [findDnWatch] | grind (splits := 20) [findDnWatch, Option.isSome]
theorem findDnWatch_gn (fd : Nat) (l : List DnWatch) (h : findDnWatch fd l = none) : ∀ x ∈ l, ¬(x.fd == fd) := by
  induction l <;> first | grind [findDnWatch] | grind (splits := 20) [findDnWatch, Option.isSome]
theorem countDnActive_app_add (a : Bool) (l m : List DnWatch) : countDnActive a (l ++ m) = countDnActive a l + countDnActive a m := by
  induction l <;> first | grind [countDnActive] | grind (splits := 20) [countDnActive, Option.isSome]
theorem sumDnFired_app_add  (l m : List DnWatch) : sumDnFired  (l ++ m) = sumDnFired  l + sumDnFired  m := by
  induction l <;> first | grind [sumDnFired] | grind (splits := 20) [sumDnFired, Option.isSome]
theorem countDnMatches_app_add (effEv : Nat) (l m : List DnWatch) : countDnMatches effEv (l ++ m) = countDnMatches effEv l + countDnMatches effEv m := by
  induction l <;> first | grind [countDnMatches] | grind (splits := 20) [countDnMatches, Option.isSome]
theorem countDnOneshotMatches_app_add (effEv : Nat) (l m : List DnWatch) : countDnOneshotMatches effEv (l ++ m) = countDnOneshotMatches effEv l + countDnOneshotMatches effEv m := by
  induction l <;> first | grind [countDnOneshotMatches] | grind (splits := 20) [countDnOneshotMatches, Option.isSome]
theorem countDnActive_updDnWatch (a : Bool) (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : countDnActive a (updDnWatch k fn l) + ((if e.active == a then 1 else 0)) = countDnActive a l + ((if (fn e).active == a then 1 else 0)) := by
  induction l <;> first | grind [findDnWatch, updDnWatch, countDnActive] | grind (splits := 20) [findDnWatch, updDnWatch, countDnActive, Option.isSome]
theorem countDnMatches_updDnWatch (effEv : Nat) (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : countDnMatches effEv (updDnWatch k fn l) + ((if matchesDnEvent effEv e then 1 else 0)) = countDnMatches effEv l + ((if matchesDnEvent effEv (fn e) then 1 else 0)) := by
  induction l <;> first | grind [findDnWatch, updDnWatch, countDnMatches] | grind (splits := 20) [findDnWatch, updDnWatch, countDnMatches, Option.isSome]
theorem countDnOneshotMatches_updDnWatch (effEv : Nat) (k : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : countDnOneshotMatches effEv (updDnWatch k fn l) + ((if matchesDnEvent effEv e && !e.multishot then 1 else 0)) = countDnOneshotMatches effEv l + ((if matchesDnEvent effEv (fn e) && !(fn e).multishot then 1 else 0)) := by
  induction l <;> first | grind [findDnWatch, updDnWatch, countDnOneshotMatches] | grind (splits := 20) [findDnWatch, updDnWatch, countDnOneshotMatches, Option.isSome]
theorem countDnActive_findDnWatch_ge (a : Bool) (k : Nat) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : ((if e.active == a then 1 else 0)) ≤ countDnActive a l := by
  induction l <;> first | grind [findDnWatch, countDnActive] | grind (splits := 20) [findDnWatch, countDnActive, Option.isSome]
theorem countDnMatches_findDnWatch_ge (effEv : Nat) (k : Nat) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : ((if matchesDnEvent effEv e then 1 else 0)) ≤ countDnMatches effEv l := by
  induction l <;> first | grind [findDnWatch, countDnMatches] | grind (splits := 20) [findDnWatch, countDnMatches, Option.isSome]
theorem countDnOneshotMatches_findDnWatch_ge (effEv : Nat) (k : Nat) (l : List DnWatch) (e : DnWatch) (h : findDnWatch k l = some e) : ((if matchesDnEvent effEv e && !e.multishot then 1 else 0)) ≤ countDnOneshotMatches effEv l := by
  induction l <;> first | grind [findDnWatch, countDnOneshotMatches] | grind (splits := 20) [findDnWatch, countDnOneshotMatches, Option.isSome]
theorem NoDupDnFds_n_hh (l : List DnWatch) : (NoDupDnFds l) ↔ (l.map (·.fd)).Nodup := by
  induction l with
  | nil => simp [NoDupDnFds]
  | cons a0 t ih => simp only [NoDupDnFds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupDnFds_ap_id (a : DnWatch) (l : List DnWatch) (h : NoDupDnFds l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupDnFds (l ++ [a]) := by
  rw [NoDupDnFds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updDnWatch_fd_s_hh (fd : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (hf_fn : ∀ x, (fn x).fd = x.fd) : ((updDnWatch fd fn l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [updDnWatch]
  | cons a0 t ih =>
    simp only [updDnWatch, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupDnFds_updDnWatch_id (fd : Nat) (fn : DnWatch → DnWatch) (l : List DnWatch) (hf_fn : ∀ x, (fn x).fd = x.fd) (h : NoDupDnFds l) : NoDupDnFds (updDnWatch fd fn l) := by
  rw [NoDupDnFds_n_hh] at h ⊢; exact h.sublist (updDnWatch_fd_s_hh fd fn l hf_fn)
theorem applyDnEvent_fd_s_hh (effEv : Nat) (l : List DnWatch) : ((applyDnEvent effEv l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [applyDnEvent]
  | cons a0 t ih =>
    simp only [applyDnEvent, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupDnFds_applyDnEvent_id (effEv : Nat) (l : List DnWatch) (h : NoDupDnFds l) : NoDupDnFds (applyDnEvent effEv l) := by
  rw [NoDupDnFds_n_hh] at h ⊢; exact h.sublist (applyDnEvent_fd_s_hh effEv l)
theorem countDnActive_findDnWatch_fle (a : Bool) (k0 : Nat) (l0 : List DnWatch) (e0 : DnWatch) (h : findDnWatch k0 l0 = some e0) : (if e0.active == a then 1 else 0) ≤ countDnActive a l0 := by
  induction l0 with
  | nil => simp [findDnWatch] at h
  | cons a0 t0 ih =>
    simp only [findDnWatch] at h; split at h
    · cases h; simp only [countDnActive]; omega
    · have := ih h; simp only [countDnActive]; omega
theorem sumDnFired_findDnWatch_fle  (k0 : Nat) (l0 : List DnWatch) (e0 : DnWatch) (h : findDnWatch k0 l0 = some e0) : e0.firedCount ≤ sumDnFired l0 := by
  induction l0 with
  | nil => simp [findDnWatch] at h
  | cons a0 t0 ih =>
    simp only [findDnWatch] at h; split at h
    · cases h; simp only [sumDnFired]; omega
    · have := ih h; simp only [sumDnFired]; omega
theorem countDnMatches_findDnWatch_fle (effEv : Nat) (k0 : Nat) (l0 : List DnWatch) (e0 : DnWatch) (h : findDnWatch k0 l0 = some e0) : (if matchesDnEvent effEv e0 then 1 else 0) ≤ countDnMatches effEv l0 := by
  induction l0 with
  | nil => simp [findDnWatch] at h
  | cons a0 t0 ih =>
    simp only [findDnWatch] at h; split at h
    · cases h; simp only [countDnMatches]; omega
    · have := ih h; simp only [countDnMatches]; omega
theorem countDnOneshotMatches_findDnWatch_fle (effEv : Nat) (k0 : Nat) (l0 : List DnWatch) (e0 : DnWatch) (h : findDnWatch k0 l0 = some e0) : (if matchesDnEvent effEv e0 && !e0.multishot then 1 else 0) ≤ countDnOneshotMatches effEv l0 := by
  induction l0 with
  | nil => simp [findDnWatch] at h
  | cons a0 t0 ih =>
    simp only [findDnWatch] at h; split at h
    · cases h; simp only [countDnOneshotMatches]; omega
    · have := ih h; simp only [countDnOneshotMatches]; omega
--w101
theorem ap (e : Nat) (l : List DnWatch) : countDnActive true (applyDnEvent e l) + countDnOneshotMatches e l = countDnActive true l ∧ countDnActive false (applyDnEvent e l) = countDnActive false l + countDnOneshotMatches e l ∧ sumDnFired (applyDnEvent e l) = sumDnFired l + countDnMatches e l ∧ (applyDnEvent e l).length = l.length := by
  induction l with
  | nil => simp [applyDnEvent, countDnActive, countDnOneshotMatches, sumDnFired, countDnMatches]
  | cons a t ih =>
    obtain ⟨p, q, r, u⟩ := ih
    simp only [applyDnEvent, countDnActive, countDnOneshotMatches, sumDnFired, countDnMatches, List.length_cons]
    cases c : matchesDnEvent e a
    · simp; omega
    · have hc : a.active = true := by simp [matchesDnEvent] at c; exact c.1
      cases d : a.multishot <;> simp [hc] <;> omega
theorem am (e : Nat) (l : List DnWatch) (x : DnWatch) (h : x ∈ applyDnEvent e l) : ∃ y ∈ l, x.fd = y.fd ∧ ((x.eventMask = y.eventMask ∧ x.active = y.active) ∨ (x.eventMask = 0 ∧ x.active = false)) := by
  induction l with
  | nil => simp [applyDnEvent] at h
  | cons a t ih => simp only [applyDnEvent] at h; rcases List.mem_cons.1 h with q | q
                   · refine ⟨a, by simp, ?_⟩; rw [q]; (repeat' split) <;> simp
                   · obtain ⟨y, h1, h2⟩ := ih q; exact ⟨y, by simp [h1], h2⟩
theorem an (e : Nat) (l : List DnWatch) (h : NoDupDnFds l) : NoDupDnFds (applyDnEvent e l) := by
  induction l with
  | nil => exact h
  | cons a t ih => refine ⟨fun x hx => ?_, ih h.2⟩; obtain ⟨y, h1, h2, _⟩ := am _ _ _ hx; have := h.1 y h1; rw [h2]; (repeat' split) <;> exact this
theorem ul (k : Nat) (f : DnWatch → DnWatch) (l : List DnWatch) : (updDnWatch k f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [updDnWatch]; split <;> simp [ih]
theorem ca (l : List DnWatch) : countDnActive true l + countDnActive false l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [countDnActive, List.length_cons]; cases a.active <;> simp <;> omega
theorem cf (k : Nat) (l : List DnWatch) (x : DnWatch) (h : findDnWatch k l = some x) : 1 ≤ countDnActive x.active l := by
  induction l with
  | nil => simp [findDnWatch] at h
  | cons a t ih => simp only [findDnWatch] at h; simp only [countDnActive]; split at h
                   · cases h; simp
                   · have := ih h; omega
theorem cg (s : DnotifyState) (k : Nat) (x : DnWatch) (hv : ValidDnotify s) (h : findDnWatch k s.watches = some x) : (x.active = true → 1 ≤ s.activeCount) ∧ (x.active = false → 1 ≤ s.inactiveCount) := by
  have q := cf _ _ _ h; rw [hv.2.1, hv.2.2.1]; exact ⟨fun e => by rw [e] at q; exact q, fun e => by rw [e] at q; exact q⟩
--nohint cf
--nohint ca
--stepalt rw [ul]; have q := cg _ _ _ hv0 (by assumption); have := h.2.2.2.1; simp_all; omega


theorem step_ok (s : DnotifyState) (op : DnotifyOp) (h : ValidDnotify s) : ValidDnotify (stepDnotify s op) := by
  have hv0 := h
  simp only [ValidDnotify] at h
  cases op <;> (try simp only [stepDnotify]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidDnotify]); (repeat' apply And.intro) <;> first | omega | (rw [ul]; have q := cg _ _ _ hv0 (by assumption); have := h.2.2.2.1; simp_all; omega) | grind [ValidDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg] | ((try have q0 := countDnActive_findDnWatch_fle (h := by assumption) ..); (try have q1 := sumDnFired_findDnWatch_fle (h := by assumption) ..); (try have q2 := countDnMatches_findDnWatch_fle (h := by assumption) ..); (try have q3 := countDnOneshotMatches_findDnWatch_fle (h := by assumption) ..); first | omega | grind [ValidDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]) | grind (splits := 20) [ValidDnotify, Option.isSome, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]) | ((skip) <;> grind [ValidDnotify, Option.isSome, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]) | (simp_all [Option.isSome]; grind [findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]) | grind (splits := 25) (ematch := 10) [ValidDnotify, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]))
theorem run_ok (ops : List DnotifyOp) : ∀ s, ValidDnotify s → ValidDnotify (runDnotify s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidDnotify (initDnotify ) := by
  first | (simp [ValidDnotify, initDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]; done) | grind [ValidDnotify, initDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg] | (simp [ValidDnotify, initDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]; omega)
theorem reach_ok  (ops : List DnotifyOp) : ValidDnotify (runDnotify (initDnotify ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runDnotify (initDnotify ) ops

def CC (e : Nat) (w : DnWatch) : DnWatch := if matchesDnEvent e w then (if w.multishot then { w with firedCount := w.firedCount + 1 } else { w with active := false, eventMask := 0, firedCount := w.firedCount + 1 }) else w
theorem fc (e k : Nat) (l : List DnWatch) : findDnWatch k (applyDnEvent e l) = (findDnWatch k l).map (CC e) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h : (CC e a).fd = a.fd := by unfold CC; (repeat' split) <;> rfl
    show findDnWatch k (CC e a :: applyDnEvent e t) = _
    simp only [findDnWatch, h]; split
    · rfl
    · exact ih
theorem z0 (l : List DnWatch) : applyDnEvent 0 l = l ∧ countDnMatches 0 l = 0 ∧ countDnOneshotMatches 0 l = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a t ih => simp [applyDnEvent, countDnMatches, countDnOneshotMatches, matchesDnEvent, ih]
--nohint CC
--nohint fc
--nohint z0

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidDnotify, initDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]; done) | grind [ValidDnotify, initDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg] | (simp [ValidDnotify, initDnotify, findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]; omega))
  · rename_i s k w e hv h h1 h2 h3
    simp only [stepDnotify, fc, h, Option.map]; simp_all [CC, matchesDnEvent]
  · rename_i s k w e hv h h1 h2 h3
    simp only [stepDnotify, fc, h, Option.map]; simp_all [CC, matchesDnEvent]
  · rename_i s k w e hv h h1
    simp only [stepDnotify, fc, h, Option.map]; rcases h1 with h1 | h1 <;> simp_all [CC, matchesDnEvent]
  · rename_i s hv
    simp [stepDnotify, z0]
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDnotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDnotify]) <;> (repeat' split) <;> first | rfl | grind [findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDnotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDnotify]) <;> (repeat' split) <;> first | rfl | grind [findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepDnotify]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepDnotify]) <;> (repeat' split) <;> first | rfl | grind [findDnWatch, updDnWatch, countDnActive, sumDnFired, matchesDnEvent, countDnMatches, countDnOneshotMatches, applyDnEvent, NoDupDnFds, findDnWatch_mem, findDnWatch_none, findDnWatch_isNone, findDnWatch_uniq, updDnWatch_mem, updDnWatch_same, updDnWatch_other, updDnWatch_memk, sumDnFired_updDnWatch, sumDnFired_findDnWatch_le, updDnWatch_length, NoDupDnFds_updDnWatch, sumDnFired_append, NoDupDnFds_append, applyDnEvent_len_le, applyDnEvent_len_eq, applyDnEvent_key, NoDupDnFds_applyDnEvent_p, NoDupDnFds_cat_fd, findDnWatch_gs, findDnWatch_gn, countDnActive_app_add, sumDnFired_app_add, countDnMatches_app_add, countDnOneshotMatches_app_add, countDnActive_updDnWatch, countDnMatches_updDnWatch, countDnOneshotMatches_updDnWatch, countDnActive_findDnWatch_ge, countDnMatches_findDnWatch_ge, countDnOneshotMatches_findDnWatch_ge, NoDupDnFds_ap_id, NoDupDnFds_updDnWatch_id, NoDupDnFds_applyDnEvent_id, countDnActive_findDnWatch_fle, sumDnFired_findDnWatch_fle, countDnMatches_findDnWatch_fle, countDnOneshotMatches_findDnWatch_fle, ap, am, an, ul, cg]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
