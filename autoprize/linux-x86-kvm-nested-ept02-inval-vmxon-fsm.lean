/-
  AutoPrize (autoprize.org), problem linux-x86-kvm-nested-ept02-inval-vmxon-fsm
  Accepted 2026-12-31, proof id 61169, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupNat_append (l : List Nat) (a : Nat) (h : NoDupNat l) (h2 : a ∉ l) : NoDupNat (l ++ [a]) := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_app (l : List Nat) (m : List Nat) (h : NoDupNat (l ++ m)) : NoDupNat l := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_cat (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, ∀ y ∈ m, x ≠ y := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem hasL2Gpa_ex_l2Gpa (k : Nat) (l : List Ept02Entry) : hasL2Gpa k l = true ↔ ∃ e ∈ l, e.l2Gpa = k := by
  induction l <;> first | grind [hasL2Gpa] | grind (splits := 20) [hasL2Gpa, Option.isSome]
theorem hasL2Gpa_gx (gpa : Nat) (l : List Ept02Entry) : hasL2Gpa gpa l = true ↔ ∃ x ∈ l, ((x.l2Gpa == gpa)) := by
  induction l <;> first | grind [hasL2Gpa] | grind (splits := 20) [hasL2Gpa, Option.isSome]
theorem NoDupNat_nap (l m : List Nat) : NoDupNat (l ++ m) ↔ NoDupNat l ∧ NoDupNat m ∧ ∀ x ∈ l, x ∉ m := by
  induction l <;> first | grind [NoDupNat] | grind (splits := 20) [NoDupNat, Option.isSome]
theorem NoDupNat_nfi (p : Nat → Bool) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.filter p) := by
  induction l <;> first | grind [NoDupNat, List.mem_filter, List.filter_cons] | grind (splits := 20) [NoDupNat, List.mem_filter, List.filter_cons, Option.isSome]
theorem NoDupNat_ner (x : Nat) (l : List Nat) (h : NoDupNat l) : NoDupNat (l.erase x) := by
  induction l <;> first | grind [NoDupNat, List.erase_cons, List.mem_of_mem_erase] | grind (splits := 20) [NoDupNat, List.erase_cons, List.mem_of_mem_erase, Option.isSome]
theorem NoDupNat_nfl (k : Nat) (l : List Nat) (h : NoDupNat l) (h2 : k ∈ l) : (l.filter (· != k)).length + 1 = l.length := by
  induction l <;> first | grind [NoDupNat, List.filter_cons, List.filter_eq_self] | grind (splits := 20) [NoDupNat, List.filter_cons, List.filter_eq_self, Option.isSome]
theorem hasL2Gpa_app_or (gpa : Nat) (l m : List Ept02Entry) : hasL2Gpa gpa (l ++ m) = (hasL2Gpa gpa l || hasL2Gpa gpa m) := by
  induction l <;> first | grind [hasL2Gpa] | grind (splits := 20) [hasL2Gpa, Option.isSome]
theorem NoDupNat_n_hh (l : List Nat) : (NoDupNat l) ↔ l.Nodup := by
  induction l with
  | nil => simp [NoDupNat]
  | cons a0 t ih => first | (simp only [NoDupNat, List.nodup_cons, ih]; done) | grind [NoDupNat, List.nodup_cons]
theorem NoDupNat_l2Gpa_ap_id (a : Ept02Entry) (l : List Ept02Entry) (h : NoDupNat (l.map (·.l2Gpa))) (h2 : ∀ x ∈ l, x.l2Gpa ≠ a.l2Gpa) : NoDupNat ((l ++ [a]).map (·.l2Gpa)) := by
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
theorem NoDupNat_Ept02Entry_l2Gpa_uq_hh (l : List Ept02Entry) (hn : NoDupNat (l.map (·.l2Gpa))) (x y : Ept02Entry) (hx : x ∈ l) (hy : y ∈ l) (e : x.l2Gpa = y.l2Gpa) : x = y := by
  rw [NoDupNat_n_hh] at hn; exact njx_hh _ l hn x y hx hy e
theorem NoDupNat_Ept02Entry_l2Gpa_ax_hh (l : List Ept02Entry) (a : Ept02Entry) (hn : NoDupNat (l.map (·.l2Gpa))) (h : ∀ y ∈ l, y.l2Gpa ≠ a.l2Gpa) : NoDupNat ((l ++ [a]).map (·.l2Gpa)) := by
  rw [NoDupNat_n_hh] at hn ⊢; rw [List.map_append, List.nodup_append]; exact ⟨hn, by simp, by simpa using h⟩
set_option maxHeartbeats 0 in
theorem step_ok (s : NestedVmxState) (op : NestedVmxOp) (h : ValidNestedVmx s) : ValidNestedVmx (stepNestedVmx s op) := by
  simp only [ValidNestedVmx] at h
  cases op <;> (try simp only [stepNestedVmx]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNestedVmx]); (repeat' apply And.intro)))
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_l2Gpa_ap_id]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_l2Gpa_ap_id]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_l2Gpa_ap_id]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_l2Gpa_ap_id]
  · grind []
  · grind []
  · (simp_all [Option.isSome] <;> grind [])
  · grind []
  · grind []
  · grind [NoDupNat, hasL2Gpa, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]
  · grind [hasL2Gpa, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, hasL2Gpa_app_or]
  · grind [hasL2Gpa, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, hasL2Gpa_app_or]
  · grind [hasL2Gpa, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, hasL2Gpa_app_or]
  · grind [hasL2Gpa, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, hasL2Gpa_app_or]
  · grind [hasL2Gpa, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, hasL2Gpa_app_or]
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_l2Gpa_ap_id]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_l2Gpa_ap_id]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
  · grind [NoDupNat, NoDupNat_append, NoDupNat_app, NoDupNat_cat, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, NoDupNat_l2Gpa_ap_id]
  · grind []
  · grind []
  · grind []
  · grind []
  · grind []
theorem run_ok (ops : List NestedVmxOp) : ∀ s, ValidNestedVmx s → ValidNestedVmx (runNestedVmx s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidNestedVmx (initNestedVmx ) := by
  first | (simp [ValidNestedVmx, initNestedVmx, NoDupNat, hasL2Gpa, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done) | grind [ValidNestedVmx, initNestedVmx, NoDupNat, hasL2Gpa, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id] | (simp [ValidNestedVmx, initNestedVmx, NoDupNat, hasL2Gpa, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; omega)
theorem reach_ok  (ops : List NestedVmxOp) : ValidNestedVmx (runNestedVmx (initNestedVmx ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runNestedVmx (initNestedVmx ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNestedVmx, initNestedVmx, NoDupNat, hasL2Gpa, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done) | grind [ValidNestedVmx, initNestedVmx, NoDupNat, hasL2Gpa, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id] | (simp [ValidNestedVmx, initNestedVmx, NoDupNat, hasL2Gpa, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; omega))
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
  · (simp_all [NoDupNat, hasL2Gpa, initNestedVmx, stepNestedVmx, runNestedVmx, ValidNestedVmx, nestedVmxWitness, NoDupNat_append, NoDupNat_app, NoDupNat_cat, hasL2Gpa_ex_l2Gpa, hasL2Gpa_gx, NoDupNat_nap, NoDupNat_nfi, NoDupNat_ner, NoDupNat_nfl, hasL2Gpa_app_or, NoDupNat_l2Gpa_ap_id]; done)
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
  · decide +kernel
  · decide +kernel
