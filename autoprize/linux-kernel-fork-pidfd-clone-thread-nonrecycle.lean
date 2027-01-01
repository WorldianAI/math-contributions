/-
  AutoPrize (autoprize.org), problem linux-kernel-fork-pidfd-clone-thread-nonrecycle
  Accepted 2026-12-31, proof id 60132, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem getProc_mem (k : Nat) (l : List Proc) (e : Proc) (h : getProc k l = some e) : e ∈ l ∧ e.pid = k := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
theorem getProc_none (k : Nat) (l : List Proc) (h : getProc k l = none) : ∀ e ∈ l, e.pid ≠ k := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
theorem getProc_isNone (k : Nat) (l : List Proc) (h : (getProc k l).isSome = false) : getProc k l = none := by
  induction l <;> first | grind [getProc, Option.isSome] | grind (splits := 20) [getProc, Option.isSome, Option.isSome]
theorem mapProc_mem (k : Nat) (fn : Proc → Proc) (l : List Proc) (x : Proc) (h : x ∈ mapProc k fn l) : x ∈ l ∨ ∃ e, getProc k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getProc, mapProc] | grind (splits := 20) [getProc, mapProc, Option.isSome]
theorem mapProc_same (k : Nat) (fn : Proc → Proc) (l : List Proc) (hf : ∀ e, (fn e).pid = e.pid) : getProc k (mapProc k fn l) = (getProc k l).map fn := by
  induction l <;> first | grind [getProc, mapProc] | grind (splits := 20) [getProc, mapProc, Option.isSome]
theorem mapProc_other (k j : Nat) (fn : Proc → Proc) (l : List Proc) (hf : ∀ e, (fn e).pid = e.pid) (h : j ≠ k) : getProc j (mapProc k fn l) = getProc j l := by
  induction l <;> first | grind [getProc, mapProc] | grind (splits := 20) [getProc, mapProc, Option.isSome]
theorem getPidfd_mem (k : Nat) (l : List Pidfd) (e : Pidfd) (h : getPidfd k l = some e) : e ∈ l ∧ e.fd = k := by
  induction l <;> first | grind [getPidfd] | grind (splits := 20) [getPidfd, Option.isSome]
theorem getPidfd_none (k : Nat) (l : List Pidfd) (h : getPidfd k l = none) : ∀ e ∈ l, e.fd ≠ k := by
  induction l <;> first | grind [getPidfd] | grind (splits := 20) [getPidfd, Option.isSome]
theorem getPidfd_isNone (k : Nat) (l : List Pidfd) (h : (getPidfd k l).isSome = false) : getPidfd k l = none := by
  induction l <;> first | grind [getPidfd, Option.isSome] | grind (splits := 20) [getPidfd, Option.isSome, Option.isSome]
theorem mapPidfd_mem (k : Nat) (fn : Pidfd → Pidfd) (l : List Pidfd) (x : Pidfd) (h : x ∈ mapPidfd k fn l) : x ∈ l ∨ ∃ e, getPidfd k l = some e ∧ x = fn e := by
  induction l <;> first | grind [getPidfd, mapPidfd] | grind (splits := 20) [getPidfd, mapPidfd, Option.isSome]
theorem mapPidfd_same (k : Nat) (fn : Pidfd → Pidfd) (l : List Pidfd) (hf : ∀ e, (fn e).fd = e.fd) : getPidfd k (mapPidfd k fn l) = (getPidfd k l).map fn := by
  induction l <;> first | grind [getPidfd, mapPidfd] | grind (splits := 20) [getPidfd, mapPidfd, Option.isSome]
theorem mapPidfd_other (k j : Nat) (fn : Pidfd → Pidfd) (l : List Pidfd) (hf : ∀ e, (fn e).fd = e.fd) (h : j ≠ k) : getPidfd j (mapPidfd k fn l) = getPidfd j l := by
  induction l <;> first | grind [getPidfd, mapPidfd] | grind (splits := 20) [getPidfd, mapPidfd, Option.isSome]
theorem mapProc_length (k : Nat) (fn : Proc → Proc) (l : List Proc) : (mapProc k fn l).length = l.length := by
  induction l <;> first | grind [mapProc] | grind (splits := 20) [mapProc, Option.isSome]
theorem mapPidfd_length (k : Nat) (fn : Pidfd → Pidfd) (l : List Pidfd) : (mapPidfd k fn l).length = l.length := by
  induction l <;> first | grind [mapPidfd] | grind (splits := 20) [mapPidfd, Option.isSome]
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem getProc_gs (pid : Nat) (l : List Proc) (x : Proc) (h : getProc pid l = some x) : x ∈ l ∧ (x.pid == pid) := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
theorem getProc_gn (pid : Nat) (l : List Proc) (h : getProc pid l = none) : ∀ x ∈ l, ¬(x.pid == pid) := by
  induction l <;> first | grind [getProc] | grind (splits := 20) [getProc, Option.isSome]
theorem getPidfd_gs (fd : Nat) (l : List Pidfd) (x : Pidfd) (h : getPidfd fd l = some x) : x ∈ l ∧ (x.fd == fd) := by
  induction l <;> first | grind [getPidfd] | grind (splits := 20) [getPidfd, Option.isSome]
theorem getPidfd_gn (fd : Nat) (l : List Pidfd) (h : getPidfd fd l = none) : ∀ x ∈ l, ¬(x.fd == fd) := by
  induction l <;> first | grind [getPidfd] | grind (splits := 20) [getPidfd, Option.isSome]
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
theorem NoDupNat_pid_ap_id (a : Proc) (l : List Proc) (h : NoDupNat (l.map (·.pid))) (h2 : ∀ x ∈ l, x.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapProc_pid_s_hh (pid : Nat) (f : Proc → Proc) (l : List Proc) (hf_f : ∀ x, (f x).pid = x.pid) : ((mapProc pid f l).map (·.pid)).Sublist (l.map (·.pid)) := by
  induction l with
  | nil => simp [mapProc]
  | cons a0 t ih =>
    simp only [mapProc, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_pid_mapProc_id (pid : Nat) (f : Proc → Proc) (l : List Proc) (hf_f : ∀ x, (f x).pid = x.pid) (h : NoDupNat (l.map (·.pid))) : NoDupNat ((mapProc pid f l).map (·.pid)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapProc_pid_s_hh pid f l hf_f)
theorem NoDupNat_fd_ap_id (a : Pidfd) (l : List Pidfd) (h : NoDupNat (l.map (·.fd))) (h2 : ∀ x ∈ l, x.fd ≠ a.fd) : NoDupNat ((l ++ [a]).map (·.fd)) := by
  rw [NoDupNat_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem mapPidfd_fd_s_hh (fd : Nat) (g : Pidfd → Pidfd) (l : List Pidfd) (hf_g : ∀ x, (g x).fd = x.fd) : ((mapPidfd fd g l).map (·.fd)).Sublist (l.map (·.fd)) := by
  induction l with
  | nil => simp [mapPidfd]
  | cons a0 t ih =>
    simp only [mapPidfd, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupNat_fd_mapPidfd_id (fd : Nat) (g : Pidfd → Pidfd) (l : List Pidfd) (hf_g : ∀ x, (g x).fd = x.fd) (h : NoDupNat (l.map (·.fd))) : NoDupNat ((mapPidfd fd g l).map (·.fd)) := by
  rw [NoDupNat_n_hh] at h ⊢; exact h.sublist (mapPidfd_fd_s_hh fd g l hf_g)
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
theorem NoDupNat_Proc_pid_uq_hh (l : List Proc) (hn : NoDupNat (l.map (·.pid))) (x y : Proc) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Proc_pid_ax_hh (l : List Proc) (a : Proc) (hn : NoDupNat (l.map (·.pid))) (h : ∀ y ∈ l, y.pid ≠ a.pid) : NoDupNat ((l ++ [a]).map (·.pid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_Pidfd_fd_uq_hh (l : List Pidfd) (hn : NoDupNat (l.map (·.fd))) (x y : Pidfd) (hx : x ∈ l) (hy : y ∈ l) (e : x.fd = y.fd) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Pidfd_fd_ax_hh (l : List Pidfd) (a : Pidfd) (hn : NoDupNat (l.map (·.fd))) (h : ∀ y ∈ l, y.fd ≠ a.fd) : NoDupNat ((l ++ [a]).map (·.fd)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem NoDupNat_Pidfd_targetPid_uq_hh (l : List Pidfd) (hn : NoDupNat (l.map (·.targetPid))) (x y : Pidfd) (hx : x ∈ l) (hy : y ∈ l) (e : x.targetPid = y.targetPid) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Pidfd_targetPid_ax_hh (l : List Pidfd) (a : Pidfd) (hn : NoDupNat (l.map (·.targetPid))) (h : ∀ y ∈ l, y.targetPid ≠ a.targetPid) : NoDupNat ((l ++ [a]).map (·.targetPid)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
theorem mapProc_yw (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (x : Proc) (h : x ∈ mapProc pid0 f0 l) : x ∈ l ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapProc] at h
  | cons a0 t ih => simp only [mapProc] at h; grind
theorem mapProc_yz_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (h : ∀ y ∈ l, y.pid ≠ pid0) : mapProc pid0 f0 l = l := by
  induction l with
  | nil => simp [mapProc]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapProc, *]
theorem mapProc_pid_yk_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (hf : ∀ y, (f0 y).pid = y.pid) (hn : (l.map (·.pid)).Nodup) (x : Proc) (h : x ∈ mapProc pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  induction l with
  | nil => simp [mapProc] at h
  | cons a0 t ih => have hz := mapProc_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapProc] at h; grind
theorem mapProc_getProc_fs (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (hf : ∀ y, (f0 y).pid = y.pid) : getProc pid0 (mapProc pid0 f0 l) = (getProc pid0 l).map f0 := by
  induction l with
  | nil => simp [mapProc, getProc]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> simp [mapProc, getProc, c, hf, ih]
theorem mapProc_getProc_fo (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (j : Nat) (hf : ∀ y, (f0 y).pid = y.pid) (hj : j ≠ pid0) : getProc j (mapProc pid0 f0 l) = getProc j l := by
  induction l with
  | nil => simp [mapProc, getProc]
  | cons a0 t ih => by_cases c : a0.pid = pid0 <;> by_cases c2 : a0.pid = j <;> first | (simp [mapProc, getProc, c, c2, hf, ih]; done) | (simp [mapProc, getProc, c, c2, hf, ih] <;> simp_all; done) | grind [mapProc, getProc]
theorem mapProc_NoDupNat_yi_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (y : Proc) (hn : NoDupNat (l.map (·.pid))) (h : y ∈ l) : (y ∈ mapProc pid0 f0 l ∧ y.pid ≠ pid0) ∨ (f0 y ∈ mapProc pid0 f0 l ∧ y.pid = pid0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapProc_yz_hh pid0 f0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.pid = pid0
      · exact Or.inr ⟨by simp [mapProc, c], c⟩
      · exact Or.inl ⟨by simp [mapProc, c], c⟩
    · by_cases c : a0.pid = pid0
      · have e : y.pid ≠ pid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapProc, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapProc, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapProc, c, q.1], q.2⟩
grind_pattern mapProc_NoDupNat_yi_hh => mapProc pid0 f0 l, y ∈ l
theorem mapProc_NoDupNat_ye_hh (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (e x : Proc) (hf : ∀ y, (f0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (hm : e ∈ l) (hk : e.pid = pid0) (h : x ∈ mapProc pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ x = f0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapProc_pid_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_Proc_pid_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapProc_NoDupNat_ye_hh => x ∈ mapProc pid0 f0 l, e ∈ l
theorem mapProc_NoDupNat_yk (pid0 : Nat) (f0 : Proc → Proc) (l : List Proc) (hf : ∀ y, (f0 y).pid = y.pid) (hn : NoDupNat (l.map (·.pid))) (x : Proc) (h : x ∈ mapProc pid0 f0 l) : (x ∈ l ∧ x.pid ≠ pid0) ∨ ∃ y ∈ l, y.pid = pid0 ∧ x = f0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapProc_pid_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem mapPidfd_yw (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (x : Pidfd) (h : x ∈ mapPidfd fd0 g0 l) : x ∈ l ∨ ∃ y ∈ l, y.fd = fd0 ∧ x = g0 y := by
  induction l with
  | nil => simp [mapPidfd] at h
  | cons a0 t ih => simp only [mapPidfd] at h; grind
theorem mapPidfd_yz_hh (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (h : ∀ y ∈ l, y.fd ≠ fd0) : mapPidfd fd0 g0 l = l := by
  induction l with
  | nil => simp [mapPidfd]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [mapPidfd, *]
theorem mapPidfd_fd_yk_hh (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (hf : ∀ y, (g0 y).fd = y.fd) (hn : (l.map (·.fd)).Nodup) (x : Pidfd) (h : x ∈ mapPidfd fd0 g0 l) : (x ∈ l ∧ x.fd ≠ fd0) ∨ ∃ y ∈ l, y.fd = fd0 ∧ x = g0 y := by
  induction l with
  | nil => simp [mapPidfd] at h
  | cons a0 t ih => have hz := mapPidfd_yz_hh fd0 g0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [mapPidfd] at h; grind
theorem mapPidfd_getPidfd_fs (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (hf : ∀ y, (g0 y).fd = y.fd) : getPidfd fd0 (mapPidfd fd0 g0 l) = (getPidfd fd0 l).map g0 := by
  induction l with
  | nil => simp [mapPidfd, getPidfd]
  | cons a0 t ih => by_cases c : a0.fd = fd0 <;> simp [mapPidfd, getPidfd, c, hf, ih]
theorem mapPidfd_getPidfd_fo (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (j : Nat) (hf : ∀ y, (g0 y).fd = y.fd) (hj : j ≠ fd0) : getPidfd j (mapPidfd fd0 g0 l) = getPidfd j l := by
  induction l with
  | nil => simp [mapPidfd, getPidfd]
  | cons a0 t ih => by_cases c : a0.fd = fd0 <;> by_cases c2 : a0.fd = j <;> first | (simp [mapPidfd, getPidfd, c, c2, hf, ih]; done) | (simp [mapPidfd, getPidfd, c, c2, hf, ih] <;> simp_all; done) | grind [mapPidfd, getPidfd]
theorem mapPidfd_NoDupNat_yi_hh (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (y : Pidfd) (hn : NoDupNat (l.map (·.fd))) (h : y ∈ l) : (y ∈ mapPidfd fd0 g0 l ∧ y.fd ≠ fd0) ∨ (g0 y ∈ mapPidfd fd0 g0 l ∧ y.fd = fd0) := by
  rw [NoDupNat_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := mapPidfd_yz_hh fd0 g0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.fd = fd0
      · exact Or.inr ⟨by simp [mapPidfd, c], c⟩
      · exact Or.inl ⟨by simp [mapPidfd, c], c⟩
    · by_cases c : a0.fd = fd0
      · have e : y.fd ≠ fd0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [mapPidfd, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [mapPidfd, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [mapPidfd, c, q.1], q.2⟩
grind_pattern mapPidfd_NoDupNat_yi_hh => mapPidfd fd0 g0 l, y ∈ l
theorem mapPidfd_NoDupNat_ye_hh (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (e x : Pidfd) (hf : ∀ y, (g0 y).fd = y.fd) (hn : NoDupNat (l.map (·.fd))) (hm : e ∈ l) (hk : e.fd = fd0) (h : x ∈ mapPidfd fd0 g0 l) : (x ∈ l ∧ x.fd ≠ fd0) ∨ x = g0 e := by
  have q := hn; rw [NoDupNat_n_hh] at q
  rcases mapPidfd_fd_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupNat_Pidfd_fd_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern mapPidfd_NoDupNat_ye_hh => x ∈ mapPidfd fd0 g0 l, e ∈ l
theorem mapPidfd_NoDupNat_yk (fd0 : Nat) (g0 : Pidfd → Pidfd) (l : List Pidfd) (hf : ∀ y, (g0 y).fd = y.fd) (hn : NoDupNat (l.map (·.fd))) (x : Pidfd) (h : x ∈ mapPidfd fd0 g0 l) : (x ∈ l ∧ x.fd ≠ fd0) ∨ ∃ y ∈ l, y.fd = fd0 ∧ x = g0 y := by
  rw [NoDupNat_n_hh] at hn; exact mapPidfd_fd_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem getProc_pk_hh (pid0 : Nat) (l : List Proc) (e : Proc) (h : getProc pid0 l = some e) : e ∈ l ∧ (e.pid == pid0) := by
  induction l generalizing e with
  | nil => simp [getProc] at h
  | cons a0 t ih => first | grind [getProc] | (simp only [getProc] at h; (repeat' split at h) <;> grind)
grind_pattern getProc_pk_hh => getProc pid0 l, some e
theorem getProc_pk (pid0 : Nat) (l : List Proc) (e : Proc) (h : getProc pid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getProc] at h
  | cons a0 t ih => first | grind [getProc] | (simp only [getProc] at h; (repeat' split at h) <;> grind)
theorem getPidfd_pk_hh (fd0 : Nat) (l : List Pidfd) (e : Pidfd) (h : getPidfd fd0 l = some e) : e ∈ l ∧ (e.fd == fd0) := by
  induction l generalizing e with
  | nil => simp [getPidfd] at h
  | cons a0 t ih => first | grind [getPidfd] | (simp only [getPidfd] at h; (repeat' split at h) <;> grind)
grind_pattern getPidfd_pk_hh => getPidfd fd0 l, some e
theorem getPidfd_pk (fd0 : Nat) (l : List Pidfd) (e : Pidfd) (h : getPidfd fd0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [getPidfd] at h
  | cons a0 t ih => first | grind [getPidfd] | (simp only [getPidfd] at h; (repeat' split at h) <;> grind)
--auto
theorem fs (k : Nat) (l : List Proc) (c : Proc) (h : getProc k l = some c) : c ∈ l ∧ c.pid = k := by
  induction l with
  | nil => simp [getProc] at h
  | cons a t ih => simp only [getProc] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem fa (k : Nat) (l m : List Proc) : getProc k (l ++ m) = (getProc k l).or (getProc k m) := by
  induction l with
  | nil => simp [getProc]
  | cons a t ih => simp only [List.cons_append, getProc]; split
                   · rfl
                   · exact ih
theorem uf (k : Nat) (f : Proc → Proc) (hf : ∀ x, (f x).pid = x.pid) (l : List Proc) (j : Nat) : getProc j (mapProc k f l) = if j = k then (getProc j l).map f else getProc j l := by
  induction l with
  | nil => simp [mapProc, getProc]
  | cons a t ih => simp only [mapProc]; split
                   · rename_i d; simp at d; simp only [getProc, hf, d]; by_cases g : j = k
                     · subst g; simp
                     · simp [g, Ne.symm g]
                   · rename_i d; simp only [getProc, ih]; split
                     · rename_i d2; simp at d d2; rw [if_neg (by rw [← d2]; exact d)]
                     · rfl
theorem fs2 (k : Nat) (l : List Pidfd) (c : Pidfd) (h : getPidfd k l = some c) : c ∈ l ∧ c.fd = k := by
  induction l with
  | nil => simp [getPidfd] at h
  | cons a t ih => simp only [getPidfd] at h; split at h
                   · cases h; rename_i d; simp at d; simp [d]
                   · have := ih h; simp [this]
theorem fa2 (k : Nat) (l m : List Pidfd) : getPidfd k (l ++ m) = (getPidfd k l).or (getPidfd k m) := by
  induction l with
  | nil => simp [getPidfd]
  | cons a t ih => simp only [List.cons_append, getPidfd]; split
                   · rfl
                   · exact ih
theorem uf2 (k : Nat) (f : Pidfd → Pidfd) (hf : ∀ x, (f x).fd = x.fd) (l : List Pidfd) (j : Nat) : getPidfd j (mapPidfd k f l) = if j = k then (getPidfd j l).map f else getPidfd j l := by
  induction l with
  | nil => simp [mapPidfd, getPidfd]
  | cons a t ih => simp only [mapPidfd]; split
                   · rename_i d; simp at d; simp only [getPidfd, hf, d]; by_cases g : j = k
                     · subst g; simp
                     · simp [g, Ne.symm g]
                   · rename_i d; simp only [getPidfd, ih]; split
                     · rename_i d2; simp at d d2; rw [if_neg (by rw [← d2]; exact d)]
                     · rfl
theorem uq (l : List Proc) (n : NoDupNat (l.map (·.pid))) (x y : Proc) (hx : x ∈ l) (hy : y ∈ l) (e : x.pid = y.pid) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a t ih => rcases List.mem_cons.1 hx with p | p <;> rcases List.mem_cons.1 hy with q | q
                   · rw [p, q]
                   · subst p; exact absurd (List.mem_map.2 ⟨y, q, e.symm⟩) n.1
                   · subst q; exact absurd (List.mem_map.2 ⟨x, p, e⟩) n.1
                   · exact ih n.2 p q
theorem mk (k : Nat) (f : Proc → Proc) (l : List Proc) (x : Proc) (h : x ∈ l) (n : x.pid ≠ k) : x ∈ mapProc k f l := by
  induction l with
  | nil => simp at h
  | cons a t ih => simp only [mapProc]; split
                   · rename_i c; simp at c; rcases List.mem_cons.1 h with g | g
                     · subst g; exact absurd c n
                     · simp [g]
                   · rcases List.mem_cons.1 h with g | g
                     · simp [g]
                     · simp [ih g]
theorem gn (k : Nat) (l : List Proc) (h : ∀ x ∈ l, x.pid ≠ k) : getProc k l = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [getProc]; rw [if_neg (by simpa using h a (by simp))]; exact ih (fun x hx => h x (by simp [hx]))
theorem st1 (s : ForkState) (op : ForkOp) (k : Nat) (p : Proc) (h : getProc k s.procs = some p) (n : p.state ≠ .running) : ∃ q, getProc k (stepFork s op).procs = some q ∧ q.state ≠ .running ∧ (p.state = .dead → q = p) := by
  have K : ∃ q, getProc k s.procs = some q ∧ q.state ≠ .running ∧ (p.state = .dead → q = p) := ⟨p, h, n, fun _ => rfl⟩
  have M : ∀ (j : Nat) (z : ProcState) (r : Proc), getProc j s.procs = some r → z ≠ .running → (r.state = .running ∨ r.state = .zombie) → ∃ q, getProc k (mapProc j (fun x => { x with state := z }) s.procs) = some q ∧ q.state ≠ .running ∧ (p.state = .dead → q = p) := by
    intro j z r hr hz hs; rw [uf _ _ (by intro x; rfl)]; split
    · rename_i c; subst c; rw [h] at hr ⊢; cases hr; refine ⟨_, rfl, hz, fun d => ?_⟩; rw [d] at hs; rcases hs with q | q <;> cases q
    · exact K
  cases op with
  | copyProcess a b => simp only [stepFork]; split
                       · exact K
                       · split
                         · exact K
                         · simp only [fa, h, Option.some_or]; exact ⟨p, rfl, n, fun _ => rfl⟩
  | exitProc j => simp only [stepFork]; split
                  · exact K
                  · split
                    · split
                      · exact K
                      · rename_i c; exact M _ _ _ (by assumption) (by simp) (Or.inl (by simpa using c))
                    · exact K
  | reapProc j => simp only [stepFork]; split
                  · split
                    · exact K
                    · rename_i c; exact M _ _ _ (by assumption) (by simp) (Or.inr (by simpa using c))
                  · exact K
  | pidfdOpen j => simp only [stepFork]; split
                   · split <;> exact K
                   · exact K
  | closePidfd j => simp only [stepFork]; split
                    · split <;> exact K
                    · exact K
theorem ru1 (k : Nat) (ops : List ForkOp) : ∀ (s : ForkState) (p : Proc), getProc k s.procs = some p → p.state ≠ .running → ∃ q, getProc k (runFork s ops).procs = some q ∧ q.state ≠ .running ∧ (p.state = .dead → q = p) := by
  induction ops with
  | nil => intro s p h n; exact ⟨p, h, n, fun _ => rfl⟩
  | cons a t ih => intro s p h n; obtain ⟨q, q1, q2, q3⟩ := st1 s a k p h n; obtain ⟨r, r1, r2, r3⟩ := ih _ q q1 q2
                   exact ⟨r, r1, r2, fun d => by have e := q3 d; subst e; exact r3 d⟩
theorem st2 (s : ForkState) (op : ForkOp) (k : Nat) (f : Pidfd) (h : getPidfd k s.pidfds = some f) : ∃ q, getPidfd k (stepFork s op).pidfds = some q ∧ q.targetPid = f.targetPid := by
  have K : ∃ q, getPidfd k s.pidfds = some q ∧ q.targetPid = f.targetPid := ⟨f, h, rfl⟩
  cases op with
  | pidfdOpen j => simp only [stepFork]; split
                   · split
                     · exact K
                     · simp only [fa2, h, Option.some_or]; exact ⟨f, rfl, rfl⟩
                   · exact K
  | closePidfd j => simp only [stepFork]; split
                    · split
                      · exact K
                      · simp only; rw [uf2 _ _ (by intro x; rfl)]; split
                        · rw [h]; exact ⟨_, rfl, rfl⟩
                        · exact K
                    · exact K
  | copyProcess a b => simp only [stepFork]; (repeat' split) <;> exact K
  | exitProc j => simp only [stepFork]; (repeat' split) <;> exact K
  | reapProc j => simp only [stepFork]; (repeat' split) <;> exact K
theorem ru2 (k : Nat) (ops : List ForkOp) : ∀ (s : ForkState) (f : Pidfd), getPidfd k s.pidfds = some f → ∃ q, getPidfd k (runFork s ops).pidfds = some q ∧ q.targetPid = f.targetPid := by
  induction ops with
  | nil => intro s f h; exact ⟨f, h, rfl⟩
  | cons a t ih => intro s f h; obtain ⟨q, q1, q2⟩ := st2 s a k f h; obtain ⟨r, r1, r2⟩ := ih _ q q1; exact ⟨r, r1, by rw [r2, q2]⟩
--nohint fs
--nohint fa
--nohint uf
--nohint fs2
--nohint fa2
--nohint uf2
--nohint uq
--nohint mk
--nohint gn
--nohint st1
--nohint ru1
--nohint st2
--nohint ru2

set_option maxHeartbeats 0 in
theorem step_ok (s : ForkState) (op : ForkOp) (h : ValidFork s) : ValidFork (stepFork s op) := by
  simp only [ValidFork] at h
  cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFork]); (repeat' apply And.intro)))
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · omega
  · omega
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · omega
  · omega
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [NoDupNat, getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · omega
  · omega
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [NoDupNat, getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · omega
  · omega
  · rename_i j _ r e c; simp at c; obtain ⟨p, p1, p2, p3, p4, p5⟩ := h.2.2.2.2.1; have q := fs _ _ _ e
    refine ⟨p, mk _ _ _ _ p1 (fun z => ?_), p2, p3, p4, p5⟩
    have := uq _ h.1 p r p1 q.1 (by rw [z, q.2]); subst this; rw [p4] at c; cases c
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [getProc, mapProc, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, mapProc_length, getProc_gs, getProc_gn, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · grind [NoDupNat, getProc, getProc_mem, getProc_none, getProc_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getProc_pk]
  · omega
  · omega
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [getProc, getProc_mem, getProc_none, getProc_isNone, getProc_gs, getProc_gn, getProc_pk]
  · grind [NoDupNat, getPidfd, getPidfd_mem, getPidfd_none, getPidfd_isNone, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, getPidfd_pk]
  · grind [NoDupNat, getPidfd, mapPidfd, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getPidfd_pk]
  · omega
  · omega
  · grind [getPidfd, getPidfd_mem, getPidfd_none, getPidfd_isNone, getPidfd_gs, getPidfd_gn, getPidfd_pk]
  · grind [getPidfd, getPidfd_mem, getPidfd_none, getPidfd_isNone, getPidfd_gs, getPidfd_gn, getPidfd_pk]
  · grind [getPidfd, mapPidfd, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapPidfd_length, getPidfd_gs, getPidfd_gn, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, getPidfd_pk]
theorem run_ok (ops : List ForkOp) : ∀ s, ValidFork s → ValidFork (runFork s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFork (initFork ) := by
  first | (simp [ValidFork, initFork, NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]; done) | grind [ValidFork, initFork, NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk] | (simp [ValidFork, initFork, NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]; omega)
theorem reach_ok  (ops : List ForkOp) : ValidFork (runFork (initFork ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFork (initFork ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFork, initFork, NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]; done) | grind [ValidFork, initFork, NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk] | (simp [ValidFork, initFork, NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]; omega))
  · rename_i s k p ct v e r _
    show getProc s.nextPid (stepFork s (.copyProcess k ct)).procs = _
    simp only [stepFork, e]; rw [if_neg (by simp [r])]
    simp only [fa]; rw [gn _ _ (fun x hx z => by have := (v.2.2.2.2.2.1 x hx).2.1; omega)]; simp [getProc]
  · rename_i s k p ops v e z p' e2 r
    obtain ⟨q, q1, q2, _⟩ := ru1 k ops s p e (by rw [z]; simp); rw [q1] at e2; cases e2; exact q2 r
  · rename_i s k p ops v e z
    obtain ⟨q, q1, _, q3⟩ := ru1 k ops s p e (by rw [z]; simp); rw [q1, q3 z]
  · rename_i s k f p ops v e e2 z; exact ru2 _ ops s f e
  · rename_i s k f p ops v e e2 z
    obtain ⟨q, q1, _, q3⟩ := ru1 _ ops s p e2 (by rw [z]; simp); rw [q1, q3 z]
  · omega
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFork]) <;> (repeat' split) <;> first | rfl | grind [NoDupNat, getProc, mapProc, getPidfd, mapPidfd, getProc_mem, getProc_none, getProc_isNone, mapProc_mem, mapProc_same, mapProc_other, getPidfd_mem, getPidfd_none, getPidfd_isNone, mapPidfd_mem, mapPidfd_same, mapPidfd_other, mapProc_length, mapPidfd_length, NoDupNat_append, NoDupNat_app, NoDupNat_cat, getProc_gs, getProc_gn, getPidfd_gs, getPidfd_gn, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_pid_ap_id, NoDupNat_pid_mapProc_id, NoDupNat_fd_ap_id, NoDupNat_fd_mapPidfd_id, mapProc_yw, mapProc_getProc_fs, mapProc_getProc_fo, mapProc_NoDupNat_yk, mapPidfd_yw, mapPidfd_getPidfd_fs, mapPidfd_getPidfd_fo, mapPidfd_NoDupNat_yk, getProc_pk, getPidfd_pk]))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
