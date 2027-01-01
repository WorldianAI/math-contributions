/-
  AutoPrize (autoprize.org), problem linux-fs-file-table-fget-fput-nr-files-rcu-safety
  Accepted 2026-12-31, proof id 60128, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem findKFile_mem (k : Nat) (l : List KernelFile) (e : KernelFile) (h : findKFile k l = some e) : e ∈ l ∧ e.fileId = k := by
  induction l <;> first | grind [findKFile] | grind (splits := 20) [findKFile, Option.isSome]
theorem findKFile_none (k : Nat) (l : List KernelFile) (h : findKFile k l = none) : ∀ e ∈ l, e.fileId ≠ k := by
  induction l <;> first | grind [findKFile] | grind (splits := 20) [findKFile, Option.isSome]
theorem findKFile_isNone (k : Nat) (l : List KernelFile) (h : (findKFile k l).isSome = false) : findKFile k l = none := by
  induction l <;> first | grind [findKFile, Option.isSome] | grind (splits := 20) [findKFile, Option.isSome, Option.isSome]
theorem findKFile_uniq (l : List KernelFile) (e : KernelFile) (hn : NoDupFileIds l) (h : e ∈ l) : findKFile e.fileId l = some e := by
  induction l <;> first | grind [findKFile, NoDupFileIds] | grind (splits := 20) [findKFile, NoDupFileIds, Option.isSome]
theorem updKFile_mem (k : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (x : KernelFile) (h : x ∈ updKFile k fn l) : x ∈ l ∨ ∃ e, findKFile k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKFile, updKFile] | grind (splits := 20) [findKFile, updKFile, Option.isSome]
theorem updKFile_same (k : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (hf : ∀ e, (fn e).fileId = e.fileId) : findKFile k (updKFile k fn l) = (findKFile k l).map fn := by
  induction l <;> first | grind [findKFile, updKFile] | grind (splits := 20) [findKFile, updKFile, Option.isSome]
theorem updKFile_other (k j : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (hf : ∀ e, (fn e).fileId = e.fileId) (h : j ≠ k) : findKFile j (updKFile k fn l) = findKFile j l := by
  induction l <;> first | grind [findKFile, updKFile] | grind (splits := 20) [findKFile, updKFile, Option.isSome]
theorem updKFile_memk (k : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (x : KernelFile) (hf : ∀ e, (fn e).fileId = e.fileId) (hn : NoDupFileIds l) (h : x ∈ updKFile k fn l) : (x ∈ l ∧ x.fileId ≠ k) ∨ ∃ e, findKFile k l = some e ∧ x = fn e := by
  induction l <;> first | grind [findKFile, updKFile, NoDupFileIds, updKFile_mem, findKFile_mem] | grind (splits := 20) [findKFile, updKFile, NoDupFileIds, updKFile_mem, findKFile_mem, Option.isSome]
theorem sumFCount_updKFile (k : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (e : KernelFile) (h : findKFile k l = some e) : sumFCount (updKFile k fn l) + (e.fCount) = sumFCount l + ((fn e).fCount) := by
  induction l <;> first | grind [findKFile, updKFile, sumFCount] | grind (splits := 20) [findKFile, updKFile, sumFCount, Option.isSome]
theorem sumFCount_findKFile_le (k : Nat) (l : List KernelFile) (e : KernelFile) (h : findKFile k l = some e) : (e.fCount) ≤ sumFCount l := by
  induction l <;> first | grind [findKFile, sumFCount] | grind (splits := 20) [findKFile, sumFCount, Option.isSome]
theorem updKFile_length (k : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) : (updKFile k fn l).length = l.length := by
  induction l <;> first | grind [updKFile] | grind (splits := 20) [updKFile, Option.isSome]
theorem NoDupFileIds_updKFile (k : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (hf : ∀ e, (fn e).fileId = e.fileId) (h : NoDupFileIds l) : NoDupFileIds (updKFile k fn l) := by
  induction l <;> first | grind [updKFile, NoDupFileIds, findKFile_mem, updKFile_mem] | grind (splits := 20) [updKFile, NoDupFileIds, findKFile_mem, updKFile_mem, Option.isSome]
theorem sumFCount_append (l m : List KernelFile) : sumFCount (l ++ m) = sumFCount l + sumFCount m := by
  induction l <;> first | grind [sumFCount] | grind (splits := 20) [sumFCount, Option.isSome]
theorem NoDupFileIds_append (l : List KernelFile) (a : KernelFile) (h : NoDupFileIds l) (h2 : ∀ x ∈ l, x.fileId ≠ a.fileId) : NoDupFileIds (l ++ [a]) := by
  induction l <;> first | grind [NoDupFileIds] | grind (splits := 20) [NoDupFileIds, Option.isSome]
theorem NoDupFileIds_cat_fileId (l m : List KernelFile) : NoDupFileIds (l ++ m) ↔ NoDupFileIds l ∧ NoDupFileIds m ∧ ∀ x ∈ l, ∀ y ∈ m, x.fileId ≠ y.fileId := by
  induction l <;> first | grind [NoDupFileIds] | grind (splits := 20) [NoDupFileIds, Option.isSome]
theorem findKFile_gs (fid : Nat) (l : List KernelFile) (x : KernelFile) (h : findKFile fid l = some x) : x ∈ l ∧ (x.fileId == fid) := by
  induction l <;> first | grind [findKFile] | grind (splits := 20) [findKFile, Option.isSome]
theorem findKFile_gn (fid : Nat) (l : List KernelFile) (h : findKFile fid l = none) : ∀ x ∈ l, ¬(x.fileId == fid) := by
  induction l <;> first | grind [findKFile] | grind (splits := 20) [findKFile, Option.isSome]
theorem countKFile_app_add (st : FileState) (l m : List KernelFile) : countKFile st (l ++ m) = countKFile st l + countKFile st m := by
  induction l <;> first | grind [countKFile] | grind (splits := 20) [countKFile, Option.isSome]
theorem sumFCount_app_add  (l m : List KernelFile) : sumFCount  (l ++ m) = sumFCount  l + sumFCount  m := by
  induction l <;> first | grind [sumFCount] | grind (splits := 20) [sumFCount, Option.isSome]
theorem countKFile_updKFile (st : FileState) (k : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (e : KernelFile) (h : findKFile k l = some e) : countKFile st (updKFile k fn l) + ((if e.state == st then 1 else 0)) = countKFile st l + ((if (fn e).state == st then 1 else 0)) := by
  induction l <;> first | grind [findKFile, updKFile, countKFile] | grind (splits := 20) [findKFile, updKFile, countKFile, Option.isSome]
theorem countKFile_findKFile_ge (st : FileState) (k : Nat) (l : List KernelFile) (e : KernelFile) (h : findKFile k l = some e) : ((if e.state == st then 1 else 0)) ≤ countKFile st l := by
  induction l <;> first | grind [findKFile, countKFile] | grind (splits := 20) [findKFile, countKFile, Option.isSome]
theorem NoDupFileIds_n_hh (l : List KernelFile) : (NoDupFileIds l) ↔ (l.map (·.fileId)).Nodup := by
  induction l with
  | nil => simp [NoDupFileIds]
  | cons a0 t ih => simp only [NoDupFileIds, List.map_cons, List.nodup_cons, List.mem_map, ih]; first | done | grind
theorem NoDupFileIds_ap_id (a : KernelFile) (l : List KernelFile) (h : NoDupFileIds l) (h2 : ∀ x ∈ l, x.fileId ≠ a.fileId) : NoDupFileIds (l ++ [a]) := by
  rw [NoDupFileIds_n_hh] at h ⊢; rw [List.map_append, List.nodup_append]; exact ⟨h, by simp, by simpa using h2⟩
theorem updKFile_fileId_s_hh (fid : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (hf_fn : ∀ x, (fn x).fileId = x.fileId) : ((updKFile fid fn l).map (·.fileId)).Sublist (l.map (·.fileId)) := by
  induction l with
  | nil => simp [updKFile]
  | cons a0 t ih =>
    simp only [updKFile, List.map_cons]; (repeat' split) <;> first | exact ih.cons _ | exact ih.cons₂ _ | exact List.sublist_cons_self _ _ | (simp_all; done) | (simp only [List.map_cons]; first | exact ih.cons₂ _ | (simp_all; done))
theorem NoDupFileIds_updKFile_id (fid : Nat) (fn : KernelFile → KernelFile) (l : List KernelFile) (hf_fn : ∀ x, (fn x).fileId = x.fileId) (h : NoDupFileIds l) : NoDupFileIds (updKFile fid fn l) := by
  rw [NoDupFileIds_n_hh] at h ⊢; exact h.sublist (updKFile_fileId_s_hh fid fn l hf_fn)
theorem countKFile_findKFile_fle (st : FileState) (k0 : Nat) (l0 : List KernelFile) (e0 : KernelFile) (h : findKFile k0 l0 = some e0) : (if e0.state == st then 1 else 0) ≤ countKFile st l0 := by
  induction l0 with
  | nil => simp [findKFile] at h
  | cons a0 t0 ih =>
    simp only [findKFile] at h; split at h
    · cases h; simp only [countKFile]; omega
    · have := ih h; simp only [countKFile]; omega
theorem sumFCount_findKFile_fle  (k0 : Nat) (l0 : List KernelFile) (e0 : KernelFile) (h : findKFile k0 l0 = some e0) : e0.fCount ≤ sumFCount l0 := by
  induction l0 with
  | nil => simp [findKFile] at h
  | cons a0 t0 ih =>
    simp only [findKFile] at h; split at h
    · cases h; simp only [sumFCount]; omega
    · have := ih h; simp only [sumFCount]; omega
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
theorem NoDupFileIds_KernelFile_fileId_uq_hh (l : List KernelFile) (hn : NoDupFileIds l) (x y : KernelFile) (hx : x ∈ l) (hy : y ∈ l) (e : x.fileId = y.fileId) : x = y := by
  rw [NoDupFileIds_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem updKFile_yw (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (x : KernelFile) (h : x ∈ updKFile fid0 fn0 l) : x ∈ l ∨ ∃ y ∈ l, y.fileId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updKFile] at h
  | cons a0 t ih => simp only [updKFile] at h; grind
theorem updKFile_yz_hh (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (h : ∀ y ∈ l, y.fileId ≠ fid0) : updKFile fid0 fn0 l = l := by
  induction l with
  | nil => simp [updKFile]
  | cons a0 t ih => have := h a0 (by simp); have := ih (fun y hy => h y (by simp [hy])); simp [updKFile, *]
theorem updKFile_fileId_yk_hh (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (hf : ∀ y, (fn0 y).fileId = y.fileId) (hn : (l.map (·.fileId)).Nodup) (x : KernelFile) (h : x ∈ updKFile fid0 fn0 l) : (x ∈ l ∧ x.fileId ≠ fid0) ∨ ∃ y ∈ l, y.fileId = fid0 ∧ x = fn0 y := by
  induction l with
  | nil => simp [updKFile] at h
  | cons a0 t ih => have hz := updKFile_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have := ih hn.2; simp only [updKFile] at h; grind
theorem countKFile_updKFile_ym_hh (st0 : FileState) (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (e : KernelFile) (hn : (l.map (·.fileId)).Nodup) (hm : e ∈ l) (hk : e.fileId = fid0) : countKFile st0 (updKFile fid0 fn0 l) + countKFile st0 [e] = countKFile st0 l + countKFile st0 [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updKFile_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updKFile, countKFile, w, hk]; try omega
    · have := i g; have c : ¬ (a0.fileId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updKFile, countKFile, c] at *; omega
theorem countKFile_updKFile_NoDupFileIds_yp_hh (st0 : FileState) (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (e : KernelFile) (hn : NoDupFileIds l) (hm : e ∈ l) (hk : e.fileId = fid0) : countKFile st0 (updKFile fid0 fn0 l) + countKFile st0 [e] = countKFile st0 l + countKFile st0 [fn0 e] := by
  rw [NoDupFileIds_n_hh] at hn; exact countKFile_updKFile_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern countKFile_updKFile_NoDupFileIds_yp_hh => countKFile st0 (updKFile fid0 fn0 l), e ∈ l
theorem sumFCount_updKFile_ym_hh  (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (e : KernelFile) (hn : (l.map (·.fileId)).Nodup) (hm : e ∈ l) (hk : e.fileId = fid0) : sumFCount  (updKFile fid0 fn0 l) + sumFCount  [e] = sumFCount  l + sumFCount  [fn0 e] := by
  induction l with
  | nil => simp at hm
  | cons a0 t ih =>
    have hz := updKFile_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 hm with g | g
    · subst g; have w := hz (by intro y hy g; exact hn.1 (by rw [hk, ← g]; exact List.mem_map_of_mem hy)); simp [updKFile, sumFCount, w, hk]; try omega
    · have := i g; have c : ¬ (a0.fileId = fid0) := fun q => hn.1 (by rw [q, ← hk]; exact List.mem_map_of_mem g); simp [updKFile, sumFCount, c] at *; omega
theorem sumFCount_updKFile_NoDupFileIds_yp_hh  (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (e : KernelFile) (hn : NoDupFileIds l) (hm : e ∈ l) (hk : e.fileId = fid0) : sumFCount  (updKFile fid0 fn0 l) + sumFCount  [e] = sumFCount  l + sumFCount  [fn0 e] := by
  rw [NoDupFileIds_n_hh] at hn; exact sumFCount_updKFile_ym_hh (hn := hn) (hm := hm) (hk := hk) ..
grind_pattern sumFCount_updKFile_NoDupFileIds_yp_hh => sumFCount  (updKFile fid0 fn0 l), e ∈ l
theorem updKFile_findKFile_fs (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (hf : ∀ y, (fn0 y).fileId = y.fileId) : findKFile fid0 (updKFile fid0 fn0 l) = (findKFile fid0 l).map fn0 := by
  induction l with
  | nil => simp [updKFile, findKFile]
  | cons a0 t ih => by_cases c : a0.fileId = fid0 <;> simp [updKFile, findKFile, c, hf, ih]
theorem updKFile_findKFile_fo (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (j : Nat) (hf : ∀ y, (fn0 y).fileId = y.fileId) (hj : j ≠ fid0) : findKFile j (updKFile fid0 fn0 l) = findKFile j l := by
  induction l with
  | nil => simp [updKFile, findKFile]
  | cons a0 t ih => by_cases c : a0.fileId = fid0 <;> by_cases c2 : a0.fileId = j <;> first | (simp [updKFile, findKFile, c, c2, hf, ih]; done) | (simp [updKFile, findKFile, c, c2, hf, ih] <;> simp_all; done) | grind [updKFile, findKFile]
theorem updKFile_NoDupFileIds_yi_hh (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (y : KernelFile) (hn : NoDupFileIds l) (h : y ∈ l) : (y ∈ updKFile fid0 fn0 l ∧ y.fileId ≠ fid0) ∨ (fn0 y ∈ updKFile fid0 fn0 l ∧ y.fileId = fid0) := by
  rw [NoDupFileIds_n_hh] at hn; induction l with
  | nil => simp at h
  | cons a0 t ih =>
    have hz := updKFile_yz_hh fid0 fn0 t; rw [List.map_cons, List.nodup_cons] at hn; have i := ih hn.2; rcases List.mem_cons.1 h with g | g
    · subst g; by_cases c : y.fileId = fid0
      · exact Or.inr ⟨by simp [updKFile, c], c⟩
      · exact Or.inl ⟨by simp [updKFile, c], c⟩
    · by_cases c : a0.fileId = fid0
      · have e : y.fileId ≠ fid0 := fun q => hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem g)
        have w := hz (by intro u hu q; exact hn.1 (by rw [c, ← q]; exact List.mem_map_of_mem hu))
        exact Or.inl ⟨by simp [updKFile, c, w, g], e⟩
      · rcases i g with q | q
        · exact Or.inl ⟨by simp [updKFile, c, q.1], q.2⟩
        · exact Or.inr ⟨by simp [updKFile, c, q.1], q.2⟩
grind_pattern updKFile_NoDupFileIds_yi_hh => updKFile fid0 fn0 l, y ∈ l
theorem updKFile_NoDupFileIds_ye_hh (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (e x : KernelFile) (hf : ∀ y, (fn0 y).fileId = y.fileId) (hn : NoDupFileIds l) (hm : e ∈ l) (hk : e.fileId = fid0) (h : x ∈ updKFile fid0 fn0 l) : (x ∈ l ∧ x.fileId ≠ fid0) ∨ x = fn0 e := by
  have q := hn; rw [NoDupFileIds_n_hh] at q
  rcases updKFile_fileId_yk_hh (hf := hf) (hn := q) (h := h) .. with g | ⟨y, y1, y2, y3⟩
  · exact Or.inl g
  · exact Or.inr (by rw [y3, NoDupFileIds_KernelFile_fileId_uq_hh l hn y e y1 hm (y2.trans hk.symm)])
grind_pattern updKFile_NoDupFileIds_ye_hh => x ∈ updKFile fid0 fn0 l, e ∈ l
theorem updKFile_NoDupFileIds_yk (fid0 : Nat) (fn0 : KernelFile → KernelFile) (l : List KernelFile) (hf : ∀ y, (fn0 y).fileId = y.fileId) (hn : NoDupFileIds l) (x : KernelFile) (h : x ∈ updKFile fid0 fn0 l) : (x ∈ l ∧ x.fileId ≠ fid0) ∨ ∃ y ∈ l, y.fileId = fid0 ∧ x = fn0 y := by
  rw [NoDupFileIds_n_hh] at hn; exact updKFile_fileId_yk_hh (hf := hf) (hn := hn) (h := h) ..
theorem findKFile_pk_hh (fid0 : Nat) (l : List KernelFile) (e : KernelFile) (h : findKFile fid0 l = some e) : e ∈ l ∧ (e.fileId == fid0) := by
  induction l generalizing e with
  | nil => simp [findKFile] at h
  | cons a0 t ih => first | grind [findKFile] | (simp only [findKFile] at h; (repeat' split at h) <;> grind)
grind_pattern findKFile_pk_hh => findKFile fid0 l, some e
theorem findKFile_pk (fid0 : Nat) (l : List KernelFile) (e : KernelFile) (h : findKFile fid0 l = some e) : e ∈ l := by
  induction l generalizing e with
  | nil => simp [findKFile] at h
  | cons a0 t ih => first | grind [findKFile] | (simp only [findKFile] at h; (repeat' split at h) <;> grind)
theorem countKFile_ml_hh (st0 : FileState) (l : List KernelFile) (e : KernelFile) (h : e ∈ l) : countKFile st0 [e] ≤ countKFile st0 l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [countKFile]; omega
                    · have := ih g; simp only [countKFile] at *; omega
grind_pattern countKFile_ml_hh => countKFile st0 l, e ∈ l
theorem sumFCount_ml_hh  (l : List KernelFile) (e : KernelFile) (h : e ∈ l) : sumFCount  [e] ≤ sumFCount  l := by
  induction l with
  | nil => simp at h
  | cons a0 t ih => rcases List.mem_cons.1 h with g | g
                    · subst g; simp only [sumFCount]; omega
                    · have := ih g; simp only [sumFCount] at *; omega
grind_pattern sumFCount_ml_hh => sumFCount  l, e ∈ l
theorem NoDupFileIds_pw_hh (l : List KernelFile) : NoDupFileIds l ↔ l.Pairwise (fun uu vv => uu.fileId ≠ vv.fileId) := by
  induction l with
  | nil => simp [NoDupFileIds]
  | cons a t ih => first | (simp only [NoDupFileIds, List.pairwise_cons, ih]; done) | (cases t with
    | nil => simp [NoDupFileIds]
    | cons c u =>
      simp only [NoDupFileIds] at ih ⊢; rw [List.pairwise_cons, ← ih]
      constructor
      · intro h; refine ⟨fun y hy => ?_, h.2⟩
        rcases List.mem_cons.1 hy with g | g
        · rw [g]; exact h.1
        · have w := (List.pairwise_cons.1 (ih.1 h.2)).1 y g; have z := h.1; first | omega | grind
      · intro h; exact ⟨h.1 c (by simp), h.2⟩)
theorem NoDupFileIds_sl_hh (l m : List KernelFile) (h : m.Sublist l) (h2 : NoDupFileIds l) : NoDupFileIds m := by
  rw [NoDupFileIds_pw_hh] at *; exact h2.sublist h
theorem NoDupFileIds_tail_sq (l : List KernelFile) (h : NoDupFileIds l) : NoDupFileIds l.tail := NoDupFileIds_sl_hh _ _ (List.tail_sublist _) h
theorem NoDupFileIds_dropLast_sq (l : List KernelFile) (h : NoDupFileIds l) : NoDupFileIds l.dropLast := NoDupFileIds_sl_hh _ _ (List.dropLast_sublist _) h
theorem cs (l : List KernelFile) (hp : ∀ f, f ∈ l → (f.state = .live → 0 < f.fCount) ∧ (f.state ≠ .live → f.fCount = 0)) : countKFile .live l ≤ sumFCount l := by
  induction l with
  | nil => simp [countKFile]
  | cons a t ih =>
    have i := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)); have q := hp a (by simp)
    simp only [countKFile, sumFCount]; by_cases c : a.state = .live <;> simp [c] at q ⊢ <;> omega
--nohint cs
theorem sg (k : Nat) (l : List KernelFile) (g : KernelFile) (h : findKFile k l = some g) (hl : g.state = .live) (hp : ∀ f, f ∈ l → (f.state = .live → 0 < f.fCount) ∧ (f.state ≠ .live → f.fCount = 0)) : countKFile .live l + g.fCount ≤ sumFCount l + 1 := by
  induction l with
  | nil => simp [findKFile] at h
  | cons a t ih =>
    have q := hp a (by simp)
    simp only [findKFile] at h; simp only [countKFile, sumFCount]; split at h
    · cases h; have := cs t (fun x hx => hp x (List.mem_cons_of_mem _ hx)); simp [hl]; omega
    · have i := ih h (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      by_cases c : a.state = .live <;> simp [c] at q ⊢ <;> omega
--stepalt (have q := sg _ _ _ (by assumption) (by assumption) hv0.2.2.2.2.2.2.2.2.2.2.2; have a := hv0.2.2.2.1; have b := hv0.2.2.2.2.2.2.2.2.2.1; simp only at *; omega)

set_option maxHeartbeats 0 in
theorem step_ok (s : FileTableState) (op : FileTableOp) (h : ValidFileTable s) : ValidFileTable (stepFileTable s op) := by
  simp only [ValidFileTable] at h
  cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidFileTable]); (repeat' apply And.intro)))
  · grind [findKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_gs, findKFile_gn, findKFile_pk]
  · grind [findKFile, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, NoDupFileIds_ap_id, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq]
  · omega
  · omega
  · grind [findKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_gs, findKFile_gn, countKFile_app_add, findKFile_pk]
  · grind [findKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_gs, findKFile_gn, countKFile_app_add, findKFile_pk]
  · grind [findKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_gs, findKFile_gn, countKFile_app_add, findKFile_pk]
  · grind [findKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_gs, findKFile_gn, findKFile_pk]
  · omega
  · grind [findKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_gs, findKFile_gn, findKFile_pk]
  · grind [findKFile, sumFCount, findKFile_mem, findKFile_none, findKFile_isNone, sumFCount_findKFile_le, sumFCount_append, findKFile_gs, findKFile_gn, sumFCount_app_add, sumFCount_findKFile_fle, findKFile_pk]
  · omega
  · grind [findKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_gs, findKFile_gn, findKFile_pk]
  · grind [findKFile, updKFile, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, updKFile_length, NoDupFileIds_updKFile, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq]
  · omega
  · omega
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · omega
  · omega
  · grind [findKFile, updKFile, sumFCount, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, sumFCount_append, findKFile_gs, findKFile_gn, sumFCount_app_add, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · omega
  · grind [findKFile, updKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, updKFile_length, NoDupFileIds_updKFile, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq]
  · omega
  · omega
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · omega
  · omega
  · grind [findKFile, updKFile, sumFCount, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, sumFCount_append, findKFile_gs, findKFile_gn, sumFCount_app_add, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · have q := sg _ _ _ ‹findKFile _ s.files = some _› (by assumption) h.2.2.2.2.2.2.2.2.2.2.2; have a := h.2.2.2.1; have b := h.2.2.2.2.2.2.2.2.2.1; omega
  · grind [findKFile, updKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, updKFile_length, NoDupFileIds_updKFile, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq]
  · omega
  · omega
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, sumFCount, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, findKFile_gs, findKFile_gn, countKFile_updKFile, countKFile_findKFile_ge, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk, sg]
  · omega
  · grind [findKFile, updKFile, sumFCount, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, sumFCount_append, findKFile_gs, findKFile_gn, sumFCount_app_add, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · omega
  · grind [findKFile, updKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, updKFile_length, NoDupFileIds_updKFile, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq]
  · omega
  · omega
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, countKFile_app_add, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, updKFile, countKFile, sumFCount, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · grind [findKFile, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, findKFile_gs, findKFile_gn, countKFile_updKFile, countKFile_findKFile_ge, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk, sg]
  · omega
  · grind [findKFile, updKFile, sumFCount, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, sumFCount_append, findKFile_gs, findKFile_gn, sumFCount_app_add, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
  · omega
  · grind [findKFile, updKFile, findKFile_mem, findKFile_none, findKFile_isNone, updKFile_mem, updKFile_same, updKFile_other, updKFile_length, findKFile_gs, findKFile_gn, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, findKFile_pk]
theorem run_ok (ops : List FileTableOp) : ∀ s, ValidFileTable s → ValidFileTable (runFileTable s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidFileTable (initFileTable ) := by
  first | (simp [ValidFileTable, initFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done) | grind [ValidFileTable, initFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg] | (simp [ValidFileTable, initFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; omega)
theorem reach_ok  (ops : List FileTableOp) : ValidFileTable (runFileTable (initFileTable ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runFileTable (initFileTable ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidFileTable, initFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done) | grind [ValidFileTable, initFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg] | (simp [ValidFileTable, initFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; omega))
  · (simp_all [findKFile, updKFile, countKFile, sumFCount, initFileTable, stepFileTable, runFileTable, NoDupFileIds, ValidFileTable, fileTableWitnessTrace, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done)
  · (simp_all [findKFile, updKFile, countKFile, sumFCount, initFileTable, stepFileTable, runFileTable, NoDupFileIds, ValidFileTable, fileTableWitnessTrace, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done)
  · (simp_all [findKFile, updKFile, countKFile, sumFCount, initFileTable, stepFileTable, runFileTable, NoDupFileIds, ValidFileTable, fileTableWitnessTrace, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done)
  · grind [ValidFileTable, stepFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]
  · grind [ValidFileTable, stepFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]
  · grind [ValidFileTable, stepFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]
  · grind [ValidFileTable, stepFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]
  · grind [ValidFileTable, stepFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]
  · grind [ValidFileTable, stepFileTable, findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]
  · (simp_all [findKFile, updKFile, countKFile, sumFCount, initFileTable, stepFileTable, runFileTable, NoDupFileIds, ValidFileTable, fileTableWitnessTrace, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done)
  · (simp_all [findKFile, updKFile, countKFile, sumFCount, initFileTable, stepFileTable, runFileTable, NoDupFileIds, ValidFileTable, fileTableWitnessTrace, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done)
  · (simp_all [findKFile, updKFile, countKFile, sumFCount, initFileTable, stepFileTable, runFileTable, NoDupFileIds, ValidFileTable, fileTableWitnessTrace, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]; done)
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepFileTable]) <;> (repeat' split) <;> first | rfl | grind [findKFile, updKFile, countKFile, sumFCount, NoDupFileIds, findKFile_mem, findKFile_none, findKFile_isNone, findKFile_uniq, updKFile_mem, updKFile_same, updKFile_other, updKFile_memk, sumFCount_updKFile, sumFCount_findKFile_le, updKFile_length, NoDupFileIds_updKFile, sumFCount_append, NoDupFileIds_append, NoDupFileIds_cat_fileId, findKFile_gs, findKFile_gn, countKFile_app_add, sumFCount_app_add, countKFile_updKFile, countKFile_findKFile_ge, NoDupFileIds_ap_id, NoDupFileIds_updKFile_id, countKFile_findKFile_fle, sumFCount_findKFile_fle, updKFile_yw, updKFile_findKFile_fs, updKFile_findKFile_fo, updKFile_NoDupFileIds_yk, findKFile_pk, NoDupFileIds_tail_sq, NoDupFileIds_dropLast_sq, sg]))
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
