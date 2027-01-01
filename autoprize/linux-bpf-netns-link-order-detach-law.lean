/-
  AutoPrize (autoprize.org), problem linux-bpf-netns-link-order-detach-law
  Accepted 2026-12-31, proof id 60097, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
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
--auto
theorem fm (f : NetnsLink → NetnsLink) (p : NetnsLink → Bool) (l : List NetnsLink) (h : ∀ x, p (f x) = true → f x = x) : ((l.map f).filter p).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.filter_cons]; by_cases c : p (f a) = true
                   · have := h a c; rw [this] at c ⊢; simp [c, ih]
                   · rw [if_neg c]; split <;> (try simp only [List.length_cons]) <;> omega
theorem fe (f : NetnsLink → NetnsLink) (p : NetnsLink → Bool) (l : List NetnsLink) (h : ∀ x, f x = x ∨ (p (f x) = false ∧ p x = false)) : (l.map f).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.filter_cons, ih]; rcases h a with q | q
                   · rw [q]
                   · simp [q.1, q.2]
theorem c3 (l : List NetnsLink) : (l.filter (·.attached)).length + (l.filter (fun l => !l.attached && l.autoDetached)).length + (l.filter (fun l => !l.attached && !l.autoDetached)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons]; cases a.attached <;> cases a.autoDetached <;> simp <;> omega
--nohint fm
--nohint fe
--nohint c3

set_option maxHeartbeats 0 in
theorem step_ok (s : NetnsBpfState) (op : NetnsBpfOp) (h : ValidNetnsBpf s) : ValidNetnsBpf (stepNetnsBpf s op) := by
  simp only [ValidNetnsBpf] at h
  cases op <;> (try simp only [stepNetnsBpf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidNetnsBpf]); (repeat' apply And.intro)))
  · omega
  · grind [countAttached, countAutoDetached, countExplicitDetached]
  · exact h.2.2.1
  · grind []
  · grind [flowDissectorLinks]
  · grind [flowDissectorLinks, countAttached, countAutoDetached, countExplicitDetached]
  · rename_i ns ty p _ c; intro n; have q := h.2.2.1 n; simp only [flowDissectorLinks] at *; rw [List.filter_append, List.length_append]
    by_cases z : (ty == NetnsAttachType.flowDissector) = true ∧ ns = n
    · obtain ⟨z1, z2⟩ := z; subst z2; simp [z1] at c; have e : List.filter (fun l => l.attached && l.netnsId == ns && l.attachType == .flowDissector) s.links = [] := by simpa using c
      rw [e]; simp only [List.length_nil, Nat.zero_add]; exact List.length_filter_le _ _
    · have e : List.filter (fun l : NetnsLink => l.attached && l.netnsId == n && l.attachType == .flowDissector) [{ linkId := s.nextLinkId, netnsId := ns, attachType := ty, progId := p, attached := true, autoDetached := false }] = [] := by
        rw [List.filter_cons, if_neg (by simp only [Bool.and_eq_true]; rintro ⟨⟨_, u⟩, v⟩; exact z ⟨v, by simpa using u⟩)]; rfl
      rw [e]; exact q
  · grind [flowDissectorLinks]
  · grind []
  · have q := h.1; simp only [countAttached, countAutoDetached, countExplicitDetached]; rw [c3, List.length_map]; exact q
  · intro n; refine Nat.le_trans (fm _ _ _ ?_) (h.2.2.1 n); intro x; split <;> simp
  · grind []
  · grind []
  · have q := h.1; simp only [countAttached, countAutoDetached, countExplicitDetached]; rw [c3, List.length_map]; exact q
  · intro n; refine Nat.le_trans (fm _ _ _ ?_) (h.2.2.1 n); intro x; split <;> simp
  · grind []
theorem run_ok (ops : List NetnsBpfOp) : ∀ s, ValidNetnsBpf s → ValidNetnsBpf (runNetnsBpf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok  : ValidNetnsBpf (initNetnsBpf ) := by
  first | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; done) | grind [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached] | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; omega)
theorem reach_ok  (ops : List NetnsBpfOp) : ValidNetnsBpf (runNetnsBpf (initNetnsBpf ) ops) := run_ok ops _ (init_ok )
grind_pattern reach_ok => runNetnsBpf (initNetnsBpf ) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; done) | grind [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached] | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; omega))
  · grind [ValidNetnsBpf, stepNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]
  · grind [ValidNetnsBpf, stepNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]
  · (simp_all [flowDissectorLinks, skLookupArray, initNetnsBpf, stepNetnsBpf, runNetnsBpf, countAttached, countAutoDetached, countExplicitDetached, ValidNetnsBpf, wNetnsOps]; done)
  · (rename_i s h; (skip) <;> simp_all [ValidNetnsBpf, stepNetnsBpf, Option.isSome, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached] <;> grind [flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached])
  · (rename_i s h; (skip) <;> simp_all [ValidNetnsBpf, stepNetnsBpf, Option.isSome, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached] <;> grind [flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached])
  · (simp_all [flowDissectorLinks, skLookupArray, initNetnsBpf, stepNetnsBpf, runNetnsBpf, countAttached, countAutoDetached, countExplicitDetached, ValidNetnsBpf, wNetnsOps]; done)
  · have n := ‹_ ≠ _›; simp only [flowDissectorLinks, stepNetnsBpf]; refine fe _ _ _ fun x => ?_; split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; right; simp [c.1]; intro _ e; exact absurd e.symm n
    · exact Or.inl rfl
  · have n := ‹_ ≠ _›; simp only [skLookupArray, stepNetnsBpf]; congr 1; refine fe _ _ _ fun x => ?_; split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; right; simp [c.1]; intro _ e; exact absurd e.symm n
    · exact Or.inl rfl
  · (with_reducible apply run_ok; first | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; done) | grind [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached] | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; done) | grind [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached] | (simp [ValidNetnsBpf, initNetnsBpf, flowDissectorLinks, skLookupArray, countAttached, countAutoDetached, countExplicitDetached]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
