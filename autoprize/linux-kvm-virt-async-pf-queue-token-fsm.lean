/-
  AutoPrize (autoprize.org), problem linux-kvm-virt-async-pf-queue-token-fsm
  Accepted 2026-12-31, proof id 59652, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem NoDupGfn_append (l : List ApfWork) (a : ApfWork) (h : NoDupGfn l) (h2 : ∀ x ∈ l, x.gfn ≠ a.gfn) : NoDupGfn (l ++ [a]) := by
  induction l <;> first | grind [NoDupGfn] | grind (splits := 20) [NoDupGfn, Option.isSome]
theorem NoDupGfn_cat_gfn (l m : List ApfWork) : NoDupGfn (l ++ m) ↔ NoDupGfn l ∧ NoDupGfn m ∧ ∀ x ∈ l, ∀ y ∈ m, x.gfn ≠ y.gfn := by
  induction l <;> first | grind [NoDupGfn] | grind (splits := 20) [NoDupGfn, Option.isSome]
theorem hasGfn_ex_gfn (k : Nat) (l : List ApfWork) : hasGfn k l = true ↔ ∃ e ∈ l, e.gfn = k := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem AllTokensPosLt_cat (k : Nat) (l m : List ApfWork) : AllTokensPosLt k (l ++ m) ↔ AllTokensPosLt k l ∧ AllTokensPosLt k m := by
  induction l <;> first | grind [AllTokensPosLt] | grind (splits := 20) [AllTokensPosLt, Option.isSome]
theorem AllTokensPosLt_mono (k j : Nat) (l : List ApfWork) (h : AllTokensPosLt k l) (hj : k ≤ j) : AllTokensPosLt j l := by
  induction l <;> first | grind [AllTokensPosLt] | grind (splits := 20) [AllTokensPosLt, Option.isSome]
theorem AllTokensPosLt_lt_token (k : Nat) (l : List ApfWork) (e : ApfWork) (h : AllTokensPosLt k l) (hm : e ∈ l) : e.token < k := by
  induction l <;> first | grind [AllTokensPosLt] | grind (splits := 20) [AllTokensPosLt, Option.isSome]
theorem hasGfn_gx (gfn : Nat) (l : List ApfWork) : hasGfn gfn l = true ↔ ∃ x ∈ l, (x.gfn == gfn) := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem AllTokensPosLt_gp (bound : Nat) (l : List ApfWork) : AllTokensPosLt bound l ↔ ∀ x ∈ l, ((1 ≤ x.token ∧ x.token < bound)) := by
  induction l <;> first | grind [AllTokensPosLt] | grind (splits := 20) [AllTokensPosLt, Option.isSome]
theorem hasGfn_app_or (gfn : Nat) (l m : List ApfWork) : hasGfn gfn (l ++ m) = (hasGfn gfn l || hasGfn gfn m) := by
  induction l <;> first | grind [hasGfn] | grind (splits := 20) [hasGfn, Option.isSome]
theorem n1 (l : List ApfWork) : NoDupGfn l ↔ (l.map (·.gfn)).Nodup := by
  induction l with
  | nil => simp [NoDupGfn]
  | cons a t ih => simp only [NoDupGfn, List.map_cons, List.nodup_cons, ih, List.mem_map, not_exists, not_and]; exact ⟨fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩, fun h => ⟨fun x hx e => h.1 x hx e.symm, h.2⟩⟩
theorem t1 (b : Nat) (l : List ApfWork) : AllTokensPosLt b l ↔ ∀ w ∈ l, 1 ≤ w.token ∧ w.token < b := by
  induction l <;> simp_all [AllTokensPosLt]
theorem np (a b : List ApfWork) (h : a.Perm b) (h2 : NoDupGfn a) : NoDupGfn b := by
  rw [n1] at *; exact (h.map _).nodup_iff.1 h2
theorem hz (g : Nat) (l : List ApfWork) (h : hasGfn g l = false) : ∀ w ∈ l, g ≠ w.gfn := by
  induction l <;> grind [hasGfn]
theorem rp (g : Nat) (w : ApfWork) (l : List ApfWork) : ∀ r, removeByGfn g l = some (w, r) → l.Perm (w :: r) := by
  induction l with
  | nil => intro r h; simp [removeByGfn] at h
  | cons a t ih =>
    intro r h; simp only [removeByGfn] at h; split at h
    · simp at h; obtain ⟨rfl, rfl⟩ := h; exact List.Perm.refl _
    · split at h
      · cases h
      · rename_i f r2 e; simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ((ih _ e).cons a).trans (List.Perm.swap _ _ _)
theorem rq (g : Nat) (w : ApfWork) (p r d : List ApfWork) (h : removeByGfn g p = some (w, r)) : (p ++ d).Perm (r ++ (d ++ [w])) := by
  refine ((rp g w p r h).append_right d).trans ?_
  rw [← List.append_assoc]; exact (List.perm_append_singleton w (r ++ d)).symm
theorem k1 (g t : Nat) (p d : List ApfWork) (h : NoDupGfn (p ++ d)) (h2 : hasGfn g p = false) (h3 : hasGfn g d = false) : NoDupGfn (p ++ [{ gfn := g, token := t }] ++ d) := by
  refine np ({ gfn := g, token := t } :: (p ++ d)) _ ?_ ⟨?_, h⟩
  · rw [List.append_assoc]; exact List.perm_middle.symm
  · intro x hx; rcases List.mem_append.1 hx with hx | hx
    · exact hz _ _ h2 x hx
    · exact hz _ _ h3 x hx
theorem k2 (g : Nat) (w : ApfWork) (p r d : List ApfWork) (h : removeByGfn g p = some (w, r)) (h2 : NoDupGfn (p ++ d)) : NoDupGfn (r ++ (d ++ [w])) := np _ _ (rq g w p r d h) h2
theorem k3 (g n : Nat) (w : ApfWork) (p r d : List ApfWork) (h : removeByGfn g p = some (w, r)) (h2 : AllTokensPosLt n (p ++ d)) : AllTokensPosLt n (r ++ (d ++ [w])) := by
  rw [t1] at *; intro x hx; exact h2 x ((rq g w p r d h).mem_iff.2 hx)
theorem k4 (g : Nat) (w : ApfWork) (p r : List ApfWork) (h : removeByGfn g p = some (w, r)) : p.length = r.length + 1 := (rp g w p r h).length_eq
theorem k5 (w : ApfWork) (p r : List ApfWork) (h : NoDupGfn (p ++ w :: r)) : NoDupGfn (p ++ r) := (np _ _ List.perm_middle h).2
theorem k6 (n : Nat) (w : ApfWork) (p r : List ApfWork) (h : AllTokensPosLt n (p ++ w :: r)) : AllTokensPosLt n (p ++ r) := by
  rw [t1] at *; intro x hx; exact h x (by simp at hx ⊢; grind)
theorem k7 (g n : Nat) (p d : List ApfWork) (h : AllTokensPosLt n (p ++ d)) (h2 : 1 ≤ n) : AllTokensPosLt (n + 1) (p ++ [{ gfn := g, token := n }] ++ d) := by
  rw [t1] at *; intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx h
  rcases hx with (hx | hx) | hx
  · have := h x (Or.inl hx); omega
  · subst hx; dsimp only; omega
  · have := h x (Or.inr hx); omega
--nohint n1
--nohint t1
--nohint np
--nohint hz
--nohint rp
--nohint rq

theorem step_ok (s : ApfState) (op : ApfOp) (h : ValidApf s) : ValidApf (stepApf s op) := by
  simp only [ValidApf] at h
  cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> (first | exact h | ((try simp only [ValidApf]); (repeat' apply And.intro) <;> first | omega | grind [ValidApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7] | grind (splits := 20) [ValidApf, Option.isSome, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7] | (simp_all; done) | ((skip) <;> simp_all [Option.isSome] <;> grind [ValidApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]) | ((skip) <;> grind [ValidApf, Option.isSome, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]) | (simp_all [Option.isSome]; grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]) | grind (splits := 25) (ematch := 10) [ValidApf, Nat.div_mul_le_self, Nat.div_add_mod, Nat.mod_lt, List.length_take, List.length_drop, List.take_of_length_le, List.drop_eq_nil_of_le, Option.isSome, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
theorem run_ok (ops : List ApfOp) : ∀ s, ValidApf s → ValidApf (runApf s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (cap : Nat) : ValidApf (initApf cap) := by
  first | (simp [ValidApf, initApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]; done) | grind [ValidApf, initApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7] | (simp [ValidApf, initApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]; omega)
theorem reach_ok (cap : Nat) (ops : List ApfOp) : ValidApf (runApf (initApf cap) ops) := run_ok ops _ (init_ok cap)
grind_pattern reach_ok => runApf (initApf cap) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidApf, initApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]; done) | grind [ValidApf, initApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7] | (simp [ValidApf, initApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]; omega))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
  · (rename_i s ops; induction ops generalizing s with
       | nil => first | exact Nat.le_refl _ | rfl
       | cons op t ih => first
         | (refine Nat.le_trans ?_ (ih _); cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | (dsimp only; omega) | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7])
         | (refine Eq.trans (ih _) ?_; cases op <;> (try simp only [stepApf]) <;> (repeat' split) <;> first | rfl | grind [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]))
  · grind [ValidApf, stepApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]
  · grind [ValidApf, stepApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]
  · grind [ValidApf, stepApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]
  · grind [ValidApf, stepApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]
  · grind [ValidApf, stepApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]
  · grind [ValidApf, stepApf, hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]
  · rfl
  · rfl
  · rfl
  · (simp_all [hasGfn, removeByGfn, NoDupGfn, AllTokensPosLt, initApf, stepApf, runApf, ValidApf, apfWitnessTrace, NoDupGfn_append, NoDupGfn_cat_gfn, hasGfn_ex_gfn, AllTokensPosLt_cat, AllTokensPosLt_mono, AllTokensPosLt_lt_token, hasGfn_gx, AllTokensPosLt_gp, hasGfn_app_or, k1, k2, k3, k4, k5, k6, k7]; done)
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
