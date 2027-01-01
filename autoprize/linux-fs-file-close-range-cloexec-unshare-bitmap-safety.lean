/-
  AutoPrize (autoprize.org), problem linux-fs-file-close-range-cloexec-unshare-bitmap-safety
  Accepted 2026-12-31, proof id 59956, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findFd_mem (k : Nat) (l : List FdSlot) (e : FdSlot) (h : findFd k l = some e) : e ∈ l ∧ e.fd = k := by
  induction l <;> first | grind [findFd] | grind (splits := 20) [findFd, Option.isSome]
theorem findFd_none (k : Nat) (l : List FdSlot) (h : findFd k l = none) : ∀ e ∈ l, e.fd ≠ k := by
  induction l <;> first | grind [findFd] | grind (splits := 20) [findFd, Option.isSome]
theorem findFd_isNone (k : Nat) (l : List FdSlot) (h : (findFd k l).isSome = false) : findFd k l = none := by
  induction l <;> first | grind [findFd, Option.isSome] | grind (splits := 20) [findFd, Option.isSome, Option.isSome]
theorem findFd_uniq (l : List FdSlot) (e : FdSlot) (hn : NoDupFdNums l) (h : e ∈ l) : findFd e.fd l = some e := by
  induction l <;> first | grind [findFd, NoDupFdNums] | grind (splits := 20) [findFd, NoDupFdNums, Option.isSome]
theorem updFd_mem (k : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (x : FdSlot) (h : x ∈ updFd k fn l) : x ∈ l ∨ ∃ e, findFd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFd, updFd] | grind (splits := 20) [findFd, updFd, Option.isSome]
theorem updFd_same (k : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (hf : ∀ e, (fn e).fd = e.fd) : findFd k (updFd k fn l) = (findFd k l).map fn := by
  induction l <;> first | grind [findFd, updFd] | grind (splits := 20) [findFd, updFd, Option.isSome]
theorem updFd_other (k j : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (hf : ∀ e, (fn e).fd = e.fd) (h : j ≠ k) : findFd j (updFd k fn l) = findFd j l := by
  induction l <;> first | grind [findFd, updFd] | grind (splits := 20) [findFd, updFd, Option.isSome]
theorem updFd_memk (k : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (x : FdSlot) (hf : ∀ e, (fn e).fd = e.fd) (hn : NoDupFdNums l) (h : x ∈ updFd k fn l) : (x ∈ l ∧ x.fd ≠ k) ∨ ∃ e, findFd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findFd, updFd, NoDupFdNums, updFd_mem, findFd_mem] | grind (splits := 20) [findFd, updFd, NoDupFdNums, updFd_mem, findFd_mem, Option.isSome]
theorem countOpen_updFd (k : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (e : FdSlot) (h : findFd k l = some e) : countOpen (updFd k fn l) + ((if e.isOpen then 1 else 0)) = countOpen l + ((if (fn e).isOpen then 1 else 0)) := by
  induction l <;> first | grind [findFd, updFd, countOpen] | grind (splits := 20) [findFd, updFd, countOpen, Option.isSome]
theorem countCloexec_updFd (k : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (e : FdSlot) (h : findFd k l = some e) : countCloexec (updFd k fn l) + ((if e.cloexec then 1 else 0)) = countCloexec l + ((if (fn e).cloexec then 1 else 0)) := by
  induction l <;> first | grind [findFd, updFd, countCloexec] | grind (splits := 20) [findFd, updFd, countCloexec, Option.isSome]
theorem countOpen_findFd_le (k : Nat) (l : List FdSlot) (e : FdSlot) (h : findFd k l = some e) : ((if e.isOpen then 1 else 0)) ≤ countOpen l := by
  induction l <;> first | grind [findFd, countOpen] | grind (splits := 20) [findFd, countOpen, Option.isSome]
theorem countCloexec_findFd_le (k : Nat) (l : List FdSlot) (e : FdSlot) (h : findFd k l = some e) : ((if e.cloexec then 1 else 0)) ≤ countCloexec l := by
  induction l <;> first | grind [findFd, countCloexec] | grind (splits := 20) [findFd, countCloexec, Option.isSome]
theorem updFd_length (k : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) : (updFd k fn l).length = l.length := by
  induction l <;> first | grind [updFd] | grind (splits := 20) [updFd, Option.isSome]
theorem NoDupFdNums_updFd (k : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (hf : ∀ e, (fn e).fd = e.fd) (h : NoDupFdNums l) : NoDupFdNums (updFd k fn l) := by
  induction l <;> first | grind [updFd, NoDupFdNums, findFd_mem, updFd_mem] | grind (splits := 20) [updFd, NoDupFdNums, findFd_mem, updFd_mem, Option.isSome]
theorem countOpen_append (l m : List FdSlot) : countOpen (l ++ m) = countOpen l + countOpen m := by
  induction l <;> first | grind [countOpen] | grind (splits := 20) [countOpen, Option.isSome]
theorem countCloexec_append (l m : List FdSlot) : countCloexec (l ++ m) = countCloexec l + countCloexec m := by
  induction l <;> first | grind [countCloexec] | grind (splits := 20) [countCloexec, Option.isSome]
theorem NoDupFdNums_append (l : List FdSlot) (a : FdSlot) (h : NoDupFdNums l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupFdNums (l ++ [a]) := by
  induction l <;> first | grind [NoDupFdNums] | grind (splits := 20) [NoDupFdNums, Option.isSome]
theorem applyCloseRangeClose_len_le (first last : Nat) (l : List FdSlot) : (applyCloseRangeClose first last l).length ≤ l.length := by
  induction l <;> first | grind [applyCloseRangeClose] | grind (splits := 20) [applyCloseRangeClose, Option.isSome]
theorem applyCloseRangeClose_len_eq (first last : Nat) (l : List FdSlot) : (applyCloseRangeClose first last l).length = l.length := by
  induction l <;> first | grind [applyCloseRangeClose] | grind (splits := 20) [applyCloseRangeClose, Option.isSome]
theorem countOpen_applyCloseRangeClose_le (first last : Nat) (l : List FdSlot) : countOpen (applyCloseRangeClose first last l) ≤ countOpen l := by
  induction l <;> first | grind [applyCloseRangeClose, countOpen] | grind (splits := 20) [applyCloseRangeClose, countOpen, Option.isSome]
theorem countCloexec_applyCloseRangeClose_le (first last : Nat) (l : List FdSlot) : countCloexec (applyCloseRangeClose first last l) ≤ countCloexec l := by
  induction l <;> first | grind [applyCloseRangeClose, countCloexec] | grind (splits := 20) [applyCloseRangeClose, countCloexec, Option.isSome]
theorem applyCloseRangeClose_key (first last : Nat) (l : List FdSlot) (x : FdSlot) (h : x ∈ applyCloseRangeClose first last l) : ∃ y ∈ l, y.fd = x.fd := by
  induction l <;> first | grind [applyCloseRangeClose] | grind (splits := 20) [applyCloseRangeClose, Option.isSome]
theorem NoDupFdNums_applyCloseRangeClose_p (first last : Nat) (l : List FdSlot) (h : NoDupFdNums l) : NoDupFdNums (applyCloseRangeClose first last l) := by
  induction l <;> first | grind [applyCloseRangeClose, NoDupFdNums, applyCloseRangeClose_key] | grind (splits := 20) [applyCloseRangeClose, NoDupFdNums, applyCloseRangeClose_key, Option.isSome]
theorem applyCloseRangeCloexec_len_le (first last : Nat) (l : List FdSlot) : (applyCloseRangeCloexec first last l).length ≤ l.length := by
  induction l <;> first | grind [applyCloseRangeCloexec] | grind (splits := 20) [applyCloseRangeCloexec, Option.isSome]
theorem applyCloseRangeCloexec_len_eq (first last : Nat) (l : List FdSlot) : (applyCloseRangeCloexec first last l).length = l.length := by
  induction l <;> first | grind [applyCloseRangeCloexec] | grind (splits := 20) [applyCloseRangeCloexec, Option.isSome]
theorem countOpen_applyCloseRangeCloexec_eq (first last : Nat) (l : List FdSlot) : countOpen (applyCloseRangeCloexec first last l) = countOpen l := by
  induction l <;> first | grind [applyCloseRangeCloexec, countOpen] | grind (splits := 20) [applyCloseRangeCloexec, countOpen, Option.isSome]
theorem countOpen_applyCloseRangeCloexec_le (first last : Nat) (l : List FdSlot) : countOpen (applyCloseRangeCloexec first last l) ≤ countOpen l := by
  induction l <;> first | grind [applyCloseRangeCloexec, countOpen] | grind (splits := 20) [applyCloseRangeCloexec, countOpen, Option.isSome]
theorem applyCloseRangeCloexec_key (first last : Nat) (l : List FdSlot) (x : FdSlot) (h : x ∈ applyCloseRangeCloexec first last l) : ∃ y ∈ l, y.fd = x.fd := by
  induction l <;> first | grind [applyCloseRangeCloexec] | grind (splits := 20) [applyCloseRangeCloexec, Option.isSome]
theorem NoDupFdNums_applyCloseRangeCloexec_p (first last : Nat) (l : List FdSlot) (h : NoDupFdNums l) : NoDupFdNums (applyCloseRangeCloexec first last l) := by
  induction l <;> first | grind [applyCloseRangeCloexec, NoDupFdNums, applyCloseRangeCloexec_key] | grind (splits := 20) [applyCloseRangeCloexec, NoDupFdNums, applyCloseRangeCloexec_key, Option.isSome]
theorem applyExecFlush_len_le  (l : List FdSlot) : (applyExecFlush  l).length ≤ l.length := by
  induction l <;> first | grind [applyExecFlush] | grind (splits := 20) [applyExecFlush, Option.isSome]
theorem applyExecFlush_len_eq  (l : List FdSlot) : (applyExecFlush  l).length = l.length := by
  induction l <;> first | grind [applyExecFlush] | grind (splits := 20) [applyExecFlush, Option.isSome]
theorem countOpen_applyExecFlush_le  (l : List FdSlot) : countOpen (applyExecFlush  l) ≤ countOpen l := by
  induction l <;> first | grind [applyExecFlush, countOpen] | grind (splits := 20) [applyExecFlush, countOpen, Option.isSome]
theorem countCloexec_applyExecFlush_le  (l : List FdSlot) : countCloexec (applyExecFlush  l) ≤ countCloexec l := by
  induction l <;> first | grind [applyExecFlush, countCloexec] | grind (splits := 20) [applyExecFlush, countCloexec, Option.isSome]
theorem applyExecFlush_key  (l : List FdSlot) (x : FdSlot) (h : x ∈ applyExecFlush  l) : ∃ y ∈ l, y.fd = x.fd := by
  induction l <;> first | grind [applyExecFlush] | grind (splits := 20) [applyExecFlush, Option.isSome]
theorem NoDupFdNums_applyExecFlush_p  (l : List FdSlot) (h : NoDupFdNums l) : NoDupFdNums (applyExecFlush  l) := by
  induction l <;> first | grind [applyExecFlush, NoDupFdNums, applyExecFlush_key] | grind (splits := 20) [applyExecFlush, NoDupFdNums, applyExecFlush_key, Option.isSome]
theorem NoDupFdNums_cat_fd (l m : List FdSlot) : NoDupFdNums (l ++ m) ↔ NoDupFdNums l ∧ NoDupFdNums m ∧ ∀ x ∈ l, ∀ y ∈ m, x.fd ≠ y.fd := by
  induction l <;> first | grind [NoDupFdNums] | grind (splits := 20) [NoDupFdNums, Option.isSome]
theorem findFd_gs (fd : Nat) (l : List FdSlot) (x : FdSlot) (h : findFd fd l = some x) : x ∈ l ∧ (x.fd == fd) := by
  induction l <;> first | grind [findFd] | grind (splits := 20) [findFd, Option.isSome]
theorem findFd_gn (fd : Nat) (l : List FdSlot) (h : findFd fd l = none) : ∀ x ∈ l, ¬(x.fd == fd) := by
  induction l <;> first | grind [findFd] | grind (splits := 20) [findFd, Option.isSome]
theorem countOpen_app_add  (l m : List FdSlot) : countOpen  (l ++ m) = countOpen  l + countOpen  m := by
  induction l <;> first | grind [countOpen] | grind (splits := 20) [countOpen, Option.isSome]
theorem countCloexec_app_add  (l m : List FdSlot) : countCloexec  (l ++ m) = countCloexec  l + countCloexec  m := by
  induction l <;> first | grind [countCloexec] | grind (splits := 20) [countCloexec, Option.isSome]
theorem countOpenInRange_app_add (first last : Nat) (l m : List FdSlot) : countOpenInRange first last (l ++ m) = countOpenInRange first last l + countOpenInRange first last m := by
  induction l <;> first | grind [countOpenInRange] | grind (splits := 20) [countOpenInRange, Option.isSome]
theorem countCloexecInRange_app_add (first last : Nat) (l m : List FdSlot) : countCloexecInRange first last (l ++ m) = countCloexecInRange first last l + countCloexecInRange first last m := by
  induction l <;> first | grind [countCloexecInRange] | grind (splits := 20) [countCloexecInRange, Option.isSome]
theorem countOpenNonCloxInRange_app_add (first last : Nat) (l m : List FdSlot) : countOpenNonCloxInRange first last (l ++ m) = countOpenNonCloxInRange first last l + countOpenNonCloxInRange first last m := by
  induction l <;> first | grind [countOpenNonCloxInRange] | grind (splits := 20) [countOpenNonCloxInRange, Option.isSome]
theorem NoDupFdNums_n_hh (l : List FdSlot) : (NoDupFdNums l) ↔ (l.map (·.fd)).Nodup := by
  induction l with
  | nil => simp [NoDupFdNums]
  | cons a0 t ih => simp only [NoDupFdNums, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupFdNums_ap_id (a : FdSlot) (l : List FdSlot) (h : NoDupFdNums l) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupFdNums (l ++ [a]) := by
  rw [NoDupFdNums_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updFd_fd_s_hh (fd : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (hf_fn : ∀ x, (fn x).fd = x.fd) : ((updFd fd fn l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [updFd]
  | cons a0 t ih =>
    simp only [updFd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFdNums_updFd_id (fd : Nat) (fn : FdSlot → FdSlot) (l : List FdSlot) (hf_fn : ∀ x, (fn x).fd = x.fd) (h : NoDupFdNums l) : NoDupFdNums (updFd fd fn l) := by
  rw [NoDupFdNums_n_hh] at h ⊢; exact h.sublist (updFd_fd_s_hh fd fn l hf_fn)
theorem applyCloseRangeClose_fd_s_hh (first last : Nat) (l : List FdSlot) : ((applyCloseRangeClose first last l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [applyCloseRangeClose]
  | cons a0 t ih =>
    simp only [applyCloseRangeClose, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFdNums_applyCloseRangeClose_id (first last : Nat) (l : List FdSlot) (h : NoDupFdNums l) : NoDupFdNums (applyCloseRangeClose first last l) := by
  rw [NoDupFdNums_n_hh] at h ⊢; exact h.sublist (applyCloseRangeClose_fd_s_hh first last l)
theorem applyCloseRangeCloexec_fd_s_hh (first last : Nat) (l : List FdSlot) : ((applyCloseRangeCloexec first last l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [applyCloseRangeCloexec]
  | cons a0 t ih =>
    simp only [applyCloseRangeCloexec, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFdNums_applyCloseRangeCloexec_id (first last : Nat) (l : List FdSlot) (h : NoDupFdNums l) : NoDupFdNums (applyCloseRangeCloexec first last l) := by
  rw [NoDupFdNums_n_hh] at h ⊢; exact h.sublist (applyCloseRangeCloexec_fd_s_hh first last l)
theorem applyExecFlush_fd_s_hh  (l : List FdSlot) : ((applyExecFlush l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [applyExecFlush]
  | cons a0 t ih =>
    simp only [applyExecFlush, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFdNums_applyExecFlush_id  (l : List FdSlot) (h : NoDupFdNums l) : NoDupFdNums (applyExecFlush l) := by
  rw [NoDupFdNums_n_hh] at h ⊢; exact h.sublist (applyExecFlush_fd_s_hh  l)
theorem countOpen_findFd_fle  (k0 : Nat) (l0 : List FdSlot) (e0 : FdSlot) (h : findFd k0 l0 = some e0) : (if e0.isOpen then 1 else 0) ≤ countOpen l0 := by
  induction l0 with
  | nil => simp [findFd] at h
  | cons a0 t0 ih =>
    simp only [findFd] at h; split at h
    · cases h; simp only [countOpen]; omega
    · have := ih h; simp only [countOpen]; omega
theorem countCloexec_findFd_fle  (k0 : Nat) (l0 : List FdSlot) (e0 : FdSlot) (h : findFd k0 l0 = some e0) : (if e0.cloexec then 1 else 0) ≤ countCloexec l0 := by
  induction l0 with
  | nil => simp [findFd] at h
  | cons a0 t0 ih =>
    simp only [findFd] at h; split at h
    · cases h; simp only [countCloexec]; omega
    · have := ih h; simp only [countCloexec]; omega
theorem countOpenInRange_findFd_fle (first last : Nat) (k0 : Nat) (l0 : List FdSlot) (e0 : FdSlot) (h : findFd k0 l0 = some e0) : (if inFdRange first last e0.fd && e0.isOpen then 1 else 0) ≤ countOpenInRange first last l0 := by
  induction l0 with
  | nil => simp [findFd] at h
  | cons a0 t0 ih =>
    simp only [findFd] at h; split at h
    · cases h; simp only [countOpenInRange]; omega
    · have := ih h; simp only [countOpenInRange]; omega
theorem countCloexecInRange_findFd_fle (first last : Nat) (k0 : Nat) (l0 : List FdSlot) (e0 : FdSlot) (h : findFd k0 l0 = some e0) : (if inFdRange first last e0.fd && e0.cloexec then 1 else 0) ≤ countCloexecInRange first last l0 := by
  induction l0 with
  | nil => simp [findFd] at h
  | cons a0 t0 ih =>
    simp only [findFd] at h; split at h
    · cases h; simp only [countCloexecInRange]; omega
    · have := ih h; simp only [countCloexecInRange]; omega
theorem countOpenNonCloxInRange_findFd_fle (first last : Nat) (k0 : Nat) (l0 : List FdSlot) (e0 : FdSlot) (h : findFd k0 l0 = some e0) : (if inFdRange first last e0.fd && e0.isOpen && !e0.cloexec then 1 else 0) ≤ countOpenNonCloxInRange first last l0 := by
  induction l0 with
  | nil => simp [findFd] at h
  | cons a0 t0 ih =>
    simp only [findFd] at h; split at h
    · cases h; simp only [countOpenNonCloxInRange]; omega
    · have := ih h; simp only [countOpenNonCloxInRange]; omega
--w145
def Q (l : List FdSlot) : Prop := ∀ x, x ∈ l → x.isOpen = false → x.cloexec = false
theorem cc (l : List FdSlot) (h : Q l) : countCloexec l ≤ countOpen l ∧ countOpen l ≤ l.length := by
  induction l with
  | nil => simp [countCloexec, countOpen]
  | cons a t ih => have q := ih (fun x hx => h x (by simp [hx])); have r := h a (by simp); simp only [countCloexec, countOpen, List.length_cons]
                   cases e1 : a.isOpen <;> cases e2 : a.cloexec <;> simp [e1, e2] at r ⊢ <;> omega
def M (l r : List FdSlot) : Prop := r.length = l.length ∧ (NoDupFdNums l → NoDupFdNums r) ∧ (∀ x ∈ r, ∃ y ∈ l, x.fd = y.fd) ∧ Q r
theorem mc (a b : FdSlot) (l r : List FdSlot) (hb : b.fd = a.fd) (hq : b.isOpen = false → b.cloexec = false) (h : M l r) : M (a :: l) (b :: r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h; refine ⟨by simp [h1], fun hn => ⟨fun x hx => ?_, h2 hn.2⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, y1, y2⟩ := h3 x hx; rw [hb, y2]; exact hn.1 y y1
  · rcases List.mem_cons.1 hx with g | g
    · exact ⟨a, by simp, by rw [g, hb]⟩
    · obtain ⟨y, y1, y2⟩ := h3 x g; exact ⟨y, by simp [y1], y2⟩
  · rcases List.mem_cons.1 hx with g | g
    · rw [g]; exact hq
    · exact h4 x g
theorem m0 : M [] [] := ⟨rfl, id, by simp, fun x hx => by simp at hx⟩
theorem mr (l : List FdSlot) (h : Q l) : M l l := ⟨rfl, id, fun x hx => ⟨x, hx, rfl⟩, h⟩
theorem xf (l : List FdSlot) (h : Q l) : M l (applyExecFlush l) ∧ countOpen (applyExecFlush l) + countCloexec l = countOpen l ∧ countCloexec (applyExecFlush l) = 0 := by
  induction l with
  | nil => exact ⟨m0, rfl, rfl⟩
  | cons a t ih => obtain ⟨q1, q2, q3⟩ := ih (fun x hx => h x (by simp [hx])); have r := h a (by simp)
                   cases e1 : a.isOpen <;> cases e2 : a.cloexec <;> simp [e1, e2] at r <;> simp only [applyExecFlush, e1, e2] <;> refine ⟨mc _ _ _ _ (by first | rfl | simp) (by simp [e1, e2]) q1, ?_, ?_⟩ <;> simp [countOpen, countCloexec, e1, e2] <;> omega
theorem xc (f g : Nat) (l : List FdSlot) (h : Q l) : M l (applyCloseRangeClose f g l) ∧ countOpen (applyCloseRangeClose f g l) + countOpenInRange f g l = countOpen l ∧ countCloexec (applyCloseRangeClose f g l) + countCloexecInRange f g l = countCloexec l := by
  induction l with
  | nil => exact ⟨m0, rfl, rfl⟩
  | cons a t ih => obtain ⟨q1, q2, q3⟩ := ih (fun x hx => h x (by simp [hx])); have r := h a (by simp)
                   cases e1 : a.isOpen <;> cases e2 : a.cloexec <;> cases e3 : inFdRange f g a.fd <;> simp [e1, e2] at r <;> simp only [applyCloseRangeClose, e1, e2, e3] <;> refine ⟨mc _ _ _ _ (by first | rfl | simp) (by simp [e1, e2]) q1, ?_, ?_⟩ <;> simp [countOpen, countCloexec, countOpenInRange, countCloexecInRange, e1, e2, e3] <;> omega
theorem xx (f g : Nat) (l : List FdSlot) (h : Q l) : M l (applyCloseRangeCloexec f g l) ∧ countOpen (applyCloseRangeCloexec f g l) = countOpen l ∧ countCloexec (applyCloseRangeCloexec f g l) = countCloexec l + countOpenNonCloxInRange f g l := by
  induction l with
  | nil => exact ⟨m0, rfl, rfl⟩
  | cons a t ih => obtain ⟨q1, q2, q3⟩ := ih (fun x hx => h x (by simp [hx])); have r := h a (by simp)
                   cases e1 : a.isOpen <;> cases e2 : a.cloexec <;> cases e3 : inFdRange f g a.fd <;> simp [e1, e2] at r <;> simp only [applyCloseRangeCloexec, e1, e2, e3] <;> refine ⟨mc _ _ _ _ (by first | rfl | simp) (by simp [e1, e2]) q1, ?_, ?_⟩ <;> simp [countOpen, countCloexec, countOpenNonCloxInRange, e1, e2, e3] <;> omega
theorem xa (b : Bool) (k : Nat) (l : List FdSlot) (h : Q l) (hn : NoDupFdNums l) (e : findFreeFd l = some k) : M l (updFd k (fun x => { x with isOpen := true, cloexec := b }) l) ∧ countOpen (updFd k (fun x => { x with isOpen := true, cloexec := b }) l) = countOpen l + 1 ∧ countCloexec (updFd k (fun x => { x with isOpen := true, cloexec := b }) l) = countCloexec l + (if b = true then 1 else 0) := by
  have fm : ∀ t : List FdSlot, findFreeFd t = some k → ∃ y ∈ t, y.fd = k := by
    intro t; induction t with
    | nil => intro z; simp [findFreeFd] at z
    | cons a t ih => intro z; simp only [findFreeFd] at z; split at z
                     · cases z; exact ⟨a, by simp, rfl⟩
                     · obtain ⟨y, y1, y2⟩ := ih z; exact ⟨y, by simp [y1], y2⟩
  induction l with
  | nil => simp [findFreeFd] at e
  | cons a t ih => have r := h a (by simp); have hq : Q t := fun x hx => h x (by simp [hx]); simp only [findFreeFd] at e; split at e
                   · rename_i c; simp at c; cases e; have r := r c; simp only [updFd, beq_self_eq_true, if_true]; refine ⟨mc _ _ _ _ rfl (by simp) (mr t hq), ?_, ?_⟩
                     · simp [countOpen, c]; omega
                     · simp [countCloexec, r]; omega
                   · obtain ⟨y, y1, y2⟩ := fm t e; have z : ¬ (a.fd == k) = true := by simp only [beq_iff_eq]; intro z; exact hn.1 y y1 (z.trans y2.symm)
                     obtain ⟨q1, q2, q3⟩ := ih hq hn.2 e; simp only [updFd, if_neg z]; exact ⟨mc _ _ _ _ rfl r q1, by simp only [countOpen]; omega, by simp only [countCloexec]; omega⟩
theorem wr (s : FdTableState) (h : ValidFdTable s) (l : List FdSlot) (m : M s.slots l) (a b c d e f g : Nat) (h1 : a = countOpen l) (h2 : b = countCloexec l) (h3 : a + d = c) : ValidFdTable ⟨s.maxFds, l, a, b, c, d, e, f, g⟩ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; obtain ⟨m1, m2, m3, m4⟩ := m; have q := cc l m4
  exact ⟨m1.trans b1, m2 b2, fun x hx => ⟨by obtain ⟨y, y1, y2⟩ := m3 x hx; rw [y2]; exact (b3 y y1).1, m4 x hx⟩, h1, h2, by dsimp only; omega, by dsimp only; omega, h3⟩
theorem step_ok (s : FdTableState) (op : FdTableOp) (h : ValidFdTable s) : ValidFdTable (stepFdTable s op) := by
  have hh := h; obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; have hq : Q s.slots := fun x hx => (b3 x hx).2
  cases op with
  | allocFd b => simp only [stepFdTable]; split
                 · exact hh
                 · rename_i k e; obtain ⟨q1, q2, q3⟩ := xa b k _ hq b2 e; exact wr s hh _ q1 _ _ _ _ _ _ _ (by omega) (by rw [q3, b5]) (by omega)
  | closeRange f g c => simp only [stepFdTable]; split
                        · exact hh
                        · split
                          · obtain ⟨q1, q2, q3⟩ := xx f g _ hq; exact wr s hh _ q1 _ _ _ _ _ _ _ (by omega) (by omega) b8
                          · obtain ⟨q1, q2, q3⟩ := xc f g _ hq; exact wr s hh _ q1 _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  | execCloseOnExec => simp only [stepFdTable]; obtain ⟨q1, q2, q3⟩ := xf _ hq; exact wr s hh _ q1 _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

--nohint cc
--nohint mc
--nohint m0
--nohint mr
--nohint xf
--nohint xc
--nohint xx
--nohint xa
--nohint wr
--nohint step_ok
theorem ocz (l : List FdSlot) : countOpen l ≤ l.length := by
  induction l with
  | nil => simp [countOpen]
  | cons a t ih => simp only [countOpen, List.length_cons]; split <;> omega
theorem ofz (l : List FdSlot) (h : countOpen l = l.length) : findFreeFd l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => have := ocz t; simp only [countOpen, List.length_cons] at h; cases e : a.isOpen <;> simp [e] at h
                   · omega
                   · simp only [findFreeFd, e]; exact ih (by omega)
theorem efz (k : Nat) (l : List FdSlot) (v : FdSlot) (h : findFd k l = some v) (hc : v.cloexec = false) : findFd k (applyExecFlush l) = some v := by
  induction l with
  | nil => simp [findFd] at h
  | cons a t ih => simp only [findFd] at h; simp only [applyExecFlush]; split at h
                   · rename_i c; cases h; simp only [hc, Bool.and_false, Bool.false_eq_true, if_false, findFd, if_pos c]
                   · rename_i c; have : ¬ ((if (a.isOpen && a.cloexec) = true then { a with isOpen := false, cloexec := false } else a).fd == k) = true := by split <;> exact c
                     simp only [findFd, if_neg this]; exact ih h
theorem fuz (s : FdTableState) (h : ValidFdTable s) (h1 : s.openCount = s.maxFds) : findFreeFd s.slots = none :=
  ofz _ (by rw [← h.2.2.2.1, h1, h.1])
--nohint ocz
--nohint ofz
--nohint efz
--nohint fuz


theorem run_ok (ops : List FdTableOp) : ∀ s, ValidFdTable s → ValidFdTable (runFdTable s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFdTable (initFdTable ) := by
  first | (simp [ValidFdTable, initFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]; done) | grind [ValidFdTable, initFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle] | (simp [ValidFdTable, initFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]; omega)
theorem reach_ok  (ops : List FdTableOp) : ValidFdTable (runFdTable (initFdTable ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFdTable (initFdTable ) ops


end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFdTable, initFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]; done) | grind [ValidFdTable, initFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle] | (simp [ValidFdTable, initFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]; omega))
  · (simp_all [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, initFdTable, stepFdTable, runFdTable, NoDupFdNums, ValidFdTable, fdTableWitnessTrace, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]; done)
  · (simp_all [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, initFdTable, stepFdTable, runFdTable, NoDupFdNums, ValidFdTable, fdTableWitnessTrace, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]; done)
  · grind [ValidFdTable, stepFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]
  · grind [ValidFdTable, stepFdTable, mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]
  · rename_i s c h h1
    simp only [stepFdTable, fuz s h h1]
  · rename_i s c h h1
    simp only [stepFdTable, fuz s h h1]
  · rfl
  · rename_i s h k v h1 h2 h3
    exact efz _ _ _ h1 h3
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | rfl | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | rfl | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | rfl | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | rfl | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFdTable]) <;> (repeat' split) <;> first | rfl | grind [mkInitFds, findFreeFd, findFd, updFd, countOpen, countCloexec, inFdRange, countOpenInRange, countCloexecInRange, countOpenNonCloxInRange, applyCloseRangeClose, applyCloseRangeCloexec, applyExecFlush, NoDupFdNums, findFd_mem, findFd_none, findFd_isNone, findFd_uniq, updFd_mem, updFd_same, updFd_other, updFd_memk, countOpen_updFd, countCloexec_updFd, countOpen_findFd_le, countCloexec_findFd_le, updFd_length, NoDupFdNums_updFd, countOpen_append, countCloexec_append, NoDupFdNums_append, applyCloseRangeClose_len_le, applyCloseRangeClose_len_eq, countOpen_applyCloseRangeClose_le, countCloexec_applyCloseRangeClose_le, applyCloseRangeClose_key, NoDupFdNums_applyCloseRangeClose_p, applyCloseRangeCloexec_len_le, applyCloseRangeCloexec_len_eq, countOpen_applyCloseRangeCloexec_eq, countOpen_applyCloseRangeCloexec_le, applyCloseRangeCloexec_key, NoDupFdNums_applyCloseRangeCloexec_p, applyExecFlush_len_le, applyExecFlush_len_eq, countOpen_applyExecFlush_le, countCloexec_applyExecFlush_le, applyExecFlush_key, NoDupFdNums_applyExecFlush_p, NoDupFdNums_cat_fd, findFd_gs, findFd_gn, countOpen_app_add, countCloexec_app_add, countOpenInRange_app_add, countCloexecInRange_app_add, countOpenNonCloxInRange_app_add, NoDupFdNums_ap_id, NoDupFdNums_updFd_id, NoDupFdNums_applyCloseRangeClose_id, NoDupFdNums_applyCloseRangeCloexec_id, NoDupFdNums_applyExecFlush_id, countOpen_findFd_fle, countCloexec_findFd_fle, countOpenInRange_findFd_fle, countCloexecInRange_findFd_fle, countOpenNonCloxInRange_findFd_fle]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
