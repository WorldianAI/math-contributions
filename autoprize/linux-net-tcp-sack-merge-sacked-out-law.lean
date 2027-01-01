/-
  AutoPrize (autoprize.org), problem linux-net-tcp-sack-merge-sacked-out-law
  Accepted 2026-12-31, proof id 59675, first solver
  `Spec` is the problem statement file published by AutoPrize.
-/
import Spec
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace Autoprize
theorem totalSackedBytes_append (l m : List SackBlock) : totalSackedBytes (l ++ m) = totalSackedBytes l + totalSackedBytes m := by
  induction l <;> first | grind [totalSackedBytes] | grind (splits := 20) [totalSackedBytes, Option.isSome]
theorem trimBlocksCumAck_len_le (newUna : Nat) (l : List SackBlock) : (trimBlocksCumAck newUna l).length ≤ l.length := by
  induction l <;> first | grind [trimBlocksCumAck] | grind (splits := 20) [trimBlocksCumAck, Option.isSome]
theorem inBlocks_gx (seq : Nat) (l : List SackBlock) : inBlocks seq l = true ↔ ∃ x ∈ l, ((decide (x.startSeq ≤ seq) && decide (seq < x.endSeq))) := by
  induction l <;> first | grind [inBlocks] | grind (splits := 20) [inBlocks, Option.isSome]
theorem totalSackedBytes_app_add  (l m : List SackBlock) : totalSackedBytes  (l ++ m) = totalSackedBytes  l + totalSackedBytes  m := by
  induction l <;> first | grind [totalSackedBytes] | grind (splits := 20) [totalSackedBytes, Option.isSome]
theorem inBlocks_app_or (seq : Nat) (l m : List SackBlock) : inBlocks seq (l ++ m) = (inBlocks seq l || inBlocks seq m) := by
  induction l <;> first | grind [inBlocks] | grind (splits := 20) [inBlocks, Option.isSome]
theorem sd (b : SackBlock) (l : List SackBlock) : SortedDisjoint (b :: l) ↔ b.startSeq < b.endSeq ∧ (∀ x ∈ l, b.endSeq < x.startSeq) ∧ SortedDisjoint l := by
  induction l generalizing b with
  | nil => simp [SortedDisjoint]
  | cons c t ih =>
    constructor
    · intro h; refine ⟨h.1, ?_, h.2.2⟩
      intro x hx; have := (ih c).1 h.2.2
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.2.1
      · have := this.2.1 x hx; have := h.2.1; omega
    · intro h; exact ⟨h.1, h.2.1 c (by simp), h.2.2⟩
theorem im (P : SackBlock → Prop) (hm : ∀ a b, P a → P b → P { startSeq := min a.startSeq b.startSeq, endSeq := max a.endSeq b.endSeq }) (l : List SackBlock) : ∀ n, P n → (∀ x ∈ l, P x) → ∀ x ∈ insertMergeBlock n l, P x := by
  induction l with
  | nil => intro n h _ x hx; simp [insertMergeBlock] at hx; subst hx; exact h
  | cons b t ih =>
    intro n h h2 x hx
    simp only [insertMergeBlock] at hx; split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact h2 x hx
    · split at hx
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h2 x (by simp)
        · exact ih n h (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) x hx
      · exact ih _ (hm n b h (h2 b (by simp))) (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) x hx
theorem is (l : List SackBlock) : ∀ n, n.startSeq < n.endSeq → SortedDisjoint l → SortedDisjoint (insertMergeBlock n l) := by
  induction l with
  | nil => intro n h _; exact h
  | cons b t ih =>
    intro n h h2
    have h3 := (sd _ _).1 h2
    simp only [insertMergeBlock]; split
    · exact ⟨h, ‹_›, h2⟩
    · split
      · rename_i c
        rw [sd]; refine ⟨h3.1, ?_, ih n h h3.2.2⟩
        exact im (fun x => b.endSeq < x.startSeq) (fun p q hp hq => by dsimp only; omega) t n c h3.2.1
      · exact ih _ (by dsimp only; omega) h3.2.2
theorem ib (q : Nat) (l : List SackBlock) : ∀ n, n.startSeq < n.endSeq → SortedDisjoint l → inBlocks q (insertMergeBlock n l) = (inBlocks q l || (decide (n.startSeq ≤ q) && decide (q < n.endSeq))) := by
  induction l with
  | nil => intro n h _; simp [insertMergeBlock, inBlocks]
  | cons b t ih =>
    intro n h h2
    have h3 := (sd _ _).1 h2
    simp only [insertMergeBlock]; split
    · simp only [inBlocks]; rw [Bool.or_comm]
    · split
      · simp only [inBlocks]; rw [ih n h h3.2.2, Bool.or_assoc]
      · rw [ih _ (by dsimp only; omega) h3.2.2]
        simp only [inBlocks]
        cases inBlocks q t with
        | true => simp
        | false => rw [Bool.eq_iff_iff]; simp; omega
theorem co (p r : Nat → Bool) (l : List Nat) (h : ∀ q, p q = true → r q = false) : l.countP (fun q => p q || r q) = l.countP p + l.countP r := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, ih]; have := h a
    cases hp : p a <;> cases hr : r a <;> simp_all <;> omega
theorem ci (s e N : Nat) (h : s ≤ e) : (List.range N).countP (fun q => decide (s ≤ q) && decide (q < e)) = min e N - s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, Bool.and_eq_true, decide_eq_true_eq]; split <;> omega
theorem ns (q : Nat) (l : List SackBlock) (h : ∀ x ∈ l, q < x.startSeq) : inBlocks q l = false := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have := h b (by simp)
    simp only [inBlocks]; rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; simp; omega
theorem ct (N : Nat) (l : List SackBlock) (h : SortedDisjoint l) (h2 : ∀ x ∈ l, x.endSeq ≤ N) : totalSackedBytes l = (List.range N).countP (fun q => inBlocks q l) := by
  induction l with
  | nil => simp [totalSackedBytes, inBlocks]
  | cons b t ih =>
    have h3 := (sd _ _).1 h
    simp only [totalSackedBytes, inBlocks]
    rw [ih h3.2.2 (fun x hx => h2 x (List.mem_cons_of_mem _ hx)), co, ci _ _ _ (Nat.le_of_lt h3.1), blockLen]
    · have := h2 b (by simp); omega
    · intro q hq; simp at hq; exact ns q t (fun x hx => by have := h3.2.1 x hx; omega)
theorem tw (l : List SackBlock) (n : Nat) : ∀ u, SortedDisjoint l → BlocksInWindow u n l → totalSackedBytes l ≤ n - u := by
  induction l with
  | nil => intro u _ _; simp [totalSackedBytes]
  | cons b t ih =>
    intro u h h2
    have h3 := (sd _ _).1 h
    have h4 := h2 b (by simp)
    have := ih b.endSeq h3.2.2 (fun x hx => ⟨Nat.le_of_lt (h3.2.1 x hx), (h2 x (List.mem_cons_of_mem _ hx)).2⟩)
    simp only [totalSackedBytes, blockLen]; omega
theorem iw (u n : Nat) (b : SackBlock) (l : List SackBlock) (h : u ≤ b.startSeq ∧ b.startSeq < b.endSeq ∧ b.endSeq ≤ n) (h2 : BlocksInWindow u n l) : BlocksInWindow u n (insertMergeBlock b l) :=
  im (fun x => u ≤ x.startSeq ∧ x.startSeq < x.endSeq ∧ x.endSeq ≤ n) (fun p q hp hq => by dsimp only; omega) l b h h2
theorem tm (u : Nat) (l : List SackBlock) (x : SackBlock) (h : x ∈ trimBlocksCumAck u l) : u ≤ x.startSeq ∧ ∃ y ∈ l, y.startSeq ≤ x.startSeq ∧ x.endSeq = y.endSeq ∧ (y.startSeq < y.endSeq → x.startSeq < x.endSeq) := by
  induction l with
  | nil => simp [trimBlocksCumAck] at h
  | cons b t ih =>
    simp only [trimBlocksCumAck] at h
    split at h
    · obtain ⟨h1, y, hy, h2⟩ := ih h; exact ⟨h1, y, List.mem_cons_of_mem _ hy, h2⟩
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨Nat.le_refl _, b, by simp, by dsimp only; omega, rfl, fun _ => by dsimp only; omega⟩
        · obtain ⟨h1, y, hy, h2⟩ := ih h; exact ⟨h1, y, List.mem_cons_of_mem _ hy, h2⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨by omega, x, by simp, Nat.le_refl _, rfl, id⟩
        · obtain ⟨h1, y, hy, h2⟩ := ih h; exact ⟨h1, y, List.mem_cons_of_mem _ hy, h2⟩
theorem ts (u : Nat) (l : List SackBlock) (h : SortedDisjoint l) : SortedDisjoint (trimBlocksCumAck u l) := by
  induction l with
  | nil => trivial
  | cons b t ih =>
    have h3 := (sd _ _).1 h
    have h4 : ∀ x ∈ trimBlocksCumAck u t, b.endSeq < x.startSeq := by
      intro x hx; obtain ⟨_, y, hy, h2⟩ := tm _ _ _ hx; have := h3.2.1 y hy; omega
    simp only [trimBlocksCumAck]; split
    · exact ih h3.2.2
    · split
      · rw [sd]; exact ⟨by dsimp only; omega, h4, ih h3.2.2⟩
      · rw [sd]; exact ⟨h3.1, h4, ih h3.2.2⟩
theorem step_ok (s : TcpSackState) (op : SackOp) (h : ValidSack s) : ValidSack (stepSack s op) := by
  have h0 := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases op with
  | recvSack lo hi =>
    simp only [stepSack]; split
    · rename_i c; simp at c
      have a := is s.blocks ⟨lo, hi⟩ c.1.2 h2
      have b := iw s.sndUna s.sndNxt ⟨lo, hi⟩ s.blocks ⟨c.1.1, c.1.2, c.2⟩ h3
      exact ⟨h1, a, b, rfl, tw _ _ _ a b⟩
    · exact h0
  | recvCumAck k =>
    simp only [stepSack]; split
    · rename_i c; simp at c
      have a := ts k s.blocks h2
      have b : BlocksInWindow k s.sndNxt (trimBlocksCumAck k s.blocks) := by
        intro x hx; obtain ⟨p, y, hy, q⟩ := tm _ _ _ hx; have := h3 y hy
        exact ⟨p, q.2.2 this.2.1, by omega⟩
      exact ⟨c.2, a, b, rfl, tw _ _ _ a b⟩
    · exact h0
  | _ => exact ⟨by simp only [stepSack]; omega, h2, fun x hx => by have := h3 x hx; simp only [stepSack]; omega, h4, by simp only [stepSack]; omega⟩
theorem rs (s : TcpSackState) (lo hi : Nat) (h : ValidSack s) (a : s.sndUna ≤ lo) (b : lo < hi) (c : hi ≤ s.sndNxt) : (stepSack s (.recvSack lo hi)).sackedOut = (List.range s.sndNxt).countP (fun q => inBlocks q s.blocks || (decide (lo ≤ q) && decide (q < hi))) ∧ s.sackedOut = (List.range s.sndNxt).countP (fun q => inBlocks q s.blocks) := by
  have h9 := step_ok s (.recvSack lo hi) h
  have e : stepSack s (.recvSack lo hi) = { s with blocks := insertMergeBlock ⟨lo, hi⟩ s.blocks, sackedOut := totalSackedBytes (insertMergeBlock ⟨lo, hi⟩ s.blocks) } := by simp [stepSack, a, b, c]
  rw [e] at h9 ⊢
  refine ⟨?_, ?_⟩
  · dsimp only; rw [ct s.sndNxt _ h9.2.1 (fun x hx => (h9.2.2.1 x hx).2.2)]
    congr 1; funext q; exact ib q s.blocks ⟨lo, hi⟩ b h.2.1
  · rw [h.2.2.2.1]; exact ct _ _ h.2.1 (fun x hx => (h.2.2.1 x hx).2.2)
theorem bn (q : Nat) (l : List SackBlock) (h : inBlocks q l = true) : ∃ b ∈ l, b.startSeq ≤ q ∧ q < b.endSeq := by
  induction l with
  | nil => simp [inBlocks] at h
  | cons b t ih =>
    simp only [inBlocks, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨x, hx, h⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
--nohint sd
--nohint im
--nohint is
--nohint ib
--nohint co
--nohint ci
--nohint ns
--nohint ct
--nohint tw
--nohint iw
--nohint tm
--nohint ts
--nohint rs
--nohint bn


theorem run_ok (ops : List SackOp) : ∀ s, ValidSack s → ValidSack (runSack s ops) := by
  induction ops with
  | nil => intro s h; exact h
  | cons a t ih => intro s h; exact ih _ (step_ok s a h)
theorem init_ok (iss : Nat) : ValidSack (initSack iss) := by
  first | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; done) | grind [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or] | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; omega)
theorem reach_ok (iss : Nat) (ops : List SackOp) : ValidSack (runSack (initSack iss) ops) := run_ok ops _ (init_ok iss)
grind_pattern reach_ok => runSack (initSack iss) ops

end Autoprize
open Autoprize in
theorem solution : Autoprize.Statement := by
  unfold Statement
  repeat' (first | ((fail_if_success (with_reducible apply run_ok)); apply And.intro) | intro _)
  · (with_reducible apply run_ok; first | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; done) | grind [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or] | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; omega))
  · rename_i s lo hi q h a b c
    simp only [stepSack, a, b, c, decide_true, Bool.and_self, if_true]
    exact ib q s.blocks ⟨lo, hi⟩ b h.2.1
  · grind [ValidSack, stepSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]
  · rename_i s lo hi h
    by_cases c : s.sndUna ≤ lo ∧ lo < hi ∧ hi ≤ s.sndNxt
    · have := rs s lo hi h c.1 c.2.1 c.2.2
      rw [this.1, this.2]; exact List.countP_mono_left (fun x _ hx => by simp [hx])
    · simp only [stepSack]; split
      · rename_i d; simp at d; exact absurd ⟨d.1.1, d.1.2, d.2⟩ c
      · exact Nat.le_refl _
  · rename_i s lo hi h a b c d
    have := rs s lo hi h a b c
    rw [this.1, this.2, co, ci _ _ _ (Nat.le_of_lt b)]
    · omega
    · intro q hq; obtain ⟨x, hx, h1⟩ := bn _ _ hq
      have := d x hx; simp; omega
  · rename_i s k q h a b c
    simp only [stepSack, a, b, decide_true, Bool.and_self, if_true]
    exact ns _ _ (fun x hx => by have := (tm _ _ _ hx).1; omega)
  · (with_reducible apply run_ok; first | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; done) | grind [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or] | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; omega))
  · decide +kernel
  · decide +kernel
  · (with_reducible apply run_ok; first | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; done) | grind [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or] | (simp [ValidSack, initSack, blockLen, totalSackedBytes, inBlocks, insertMergeBlock, trimBlocksCumAck, SortedDisjoint, BlocksInWindow, totalSackedBytes_append, trimBlocksCumAck_len_le, inBlocks_gx, totalSackedBytes_app_add, inBlocks_app_or]; omega))
  · decide +kernel
  · decide +kernel
  · decide +kernel
