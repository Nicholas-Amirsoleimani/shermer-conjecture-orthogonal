module

public import RightAngle.RingMix

/-! # Corner colours, signs, and the one break at a T-quad

`pot`: on a tree of links the axes give corner colours. `ends_neg`: along a track the signed pair
alternates, so the two ends have opposite pairs. `shutF`: the ring closed at one side; `painter`: this is a
colouring with at most one break, at the quad of `a j`. -/

@[expose] public section

namespace RightAngle

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem sp_op : ∀ x a b : Col, a ≠ 0 → b ≠ 0 → b ≠ a →
    sp (x + a + b) (x + a + b + a) = neg (sp x (x + a)) := by decide +kernel
theorem sp_lk : ∀ x a d : Col, d = 0 ∨ d = a → sp (x + a + d) (x + a + d + a) = sp x (x + a) := by
  decide +kernel
theorem sp_lk' : ∀ x a d : Col, a ≠ 0 → sp (x + a + d) (x + a + d + a) = sp x (x + a) →
    d = 0 ∨ d = a := by decide +kernel
theorem neg_ne : ∀ x : SP, neg x ≠ x := by decide +kernel
theorem quad_all : ∀ x a b y : Col, a ≠ 0 → b ≠ 0 → b ≠ a →
    (x = y ∨ x + a = y) ∨ (x + a + b = y ∨ x + a + b + a = y) := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
/-- the T-quad if the shift is 0 or the axis `a` of the ring track; `p` first corner of `a j` -/
theorem close0 : ∀ p a b d : Col, a ≠ 0 → b ≠ 0 → b ≠ a → (d = 0 ∨ d = a) → ∃ u1 u2 : Col,
    u1 ≠ u2 ∧ (∀ x, x ∈ [p + a + d + a, p + a + d, p + a, p + a + b, p + a + b, p + a + b + a, u1, u2]) ∧
    ((if p + a + d ≠ p + a then 1 else 0) + (if p + a + b ≠ p + a + b then 1 else 0) +
      (if p + a + b + a ≠ u1 then 1 else 0) + (if u2 ≠ p + a + d + a then 1 else 0) : ℕ) ≤ 1 := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
/-- the T-quad with three different axes `a`, `a'` (ring), `a + a'` (third side): the third side may
be shifted by `h`. `y` = first corner of the opposite side, `r` = first corner of `lk (a j)`. -/
theorem close1 : ∀ y r a a' : Col, a ≠ 0 → a' ≠ 0 → a ≠ a' → ∃ h u1 u2 : Col,
    u1 ≠ u2 ∧ (∀ x, x ∈ [r + a', r, y + (a + a') + h, y + h, y, y + a, u1, u2]) ∧
    ((if r ≠ y + (a + a') + h then 1 else 0) + (if y + h ≠ y then 1 else 0) +
      (if y + a ≠ u1 then 1 else 0) + (if u2 ≠ r + a' then 1 else 0) : ℕ) ≤ 1 := by
  decide +kernel

theorem bq_four (F : Fin 4 → Col × Col) (i : Fin 4) : bq F =
    (if (F i).2 ≠ (F (i + 1)).1 then 1 else 0) + (if (F (i + 1)).2 ≠ (F (i + 2)).1 then 1 else 0) +
    (if (F (i + 2)).2 ≠ (F (i + 3)).1 then 1 else 0) + (if (F (i + 3)).2 ≠ (F i).1 then 1 else 0) := by
  have h01 : (0 : Fin 4) + 1 = 1 := rfl
  have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl
  have h30 : (3 : Fin 4) + 1 = 0 := rfl
  have h02 : (0 : Fin 4) + 2 = 2 := rfl
  have h13 : (1 : Fin 4) + 2 = 3 := rfl
  have h20 : (2 : Fin 4) + 2 = 0 := rfl
  have h31 : (3 : Fin 4) + 2 = 1 := rfl
  have h03 : (0 : Fin 4) + 3 = 3 := rfl
  have h10 : (1 : Fin 4) + 3 = 0 := rfl
  have h21 : (2 : Fin 4) + 3 = 1 := rfl
  have h32 : (3 : Fin 4) + 3 = 2 := rfl
  unfold bq
  rw [Fin.sum_univ_four, h01, h12, h23, h30]
  revert i
  refine fin4_all ?_ ?_ ?_ ?_
  · rw [h01, h02, h03]
  · rw [h12, h13, h10]; ac_rfl
  · rw [h23, h20, h21]; ac_rfl
  · rw [h30, h31, h32]; ac_rfl

end RightAngle

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
open Body (Trk)
variable {Q : Type*} [Fintype Q]

/-! ## Potentials on a tree -/

theorem offset {B : Body Q} (hB : B.Tree) (δ : Sd Q → Col) (hδ : ∀ s, δ (B.lk s) = δ s) :
    ∃ o : Q → Col, ∀ s, B.lk s ≠ s → o (B.lk s).1 = o s.1 + δ s := by
  have main : ∀ (n : ℕ) (Y : Finset Q), Y ⊆ B.K → Y.card = n →
      ∃ o : Q → Col, ∀ s ∈ LL Prod.fst B.lk Y, o (B.lk s).1 = o s.1 + δ s := by
    intro n
    induction n with
    | zero =>
      intro Y _ hY
      rw [card_eq_zero] at hY
      subst hY
      exact ⟨fun _ => 0, fun s hs => absurd (mem_LL.1 hs).2.1 (notMem_empty _)⟩
    | succ n ih =>
      intro Y hYK hY
      have h1 := hB Y hYK (card_pos.1 (by omega))
      obtain ⟨q, hq, h2⟩ : ∃ q ∈ Y, ((LL Prod.fst B.lk Y).filter fun s => s.1 = q).card ≤ 1 := by
        by_contra hc
        push Not at hc
        have h3 : (LL Prod.fst B.lk Y).card =
            ∑ q ∈ Y, ((LL Prod.fst B.lk Y).filter fun s => s.1 = q).card :=
          card_eq_sum_card_fiberwise fun s hs => (mem_LL.1 hs).2.1
        have h4 := Finset.sum_le_sum fun q hq => Nat.succ_le_of_lt (hc q hq)
        rw [Finset.sum_const, smul_eq_mul] at h4
        omega
      have hself : ∀ s ∈ LL Prod.fst B.lk Y, s.1 = q → (B.lk s).1 ≠ q := by
        intro s hs h3 h4
        have h5 := hB {q} (singleton_subset_iff.2 (hYK hq)) (singleton_nonempty _)
        have h6 := card_pos.2 ⟨s, mem_LL.2 ⟨(mem_LL.1 hs).1, mem_singleton.2 h3, mem_singleton.2 h4⟩⟩
        rw [card_singleton] at h5
        omega
      obtain ⟨o, ho⟩ := ih (Y.erase q) ((erase_subset _ _).trans hYK) (by
        rw [card_erase_of_mem hq]; omega)
      have hback : ∀ s ∈ LL Prod.fst B.lk Y, B.lk s ∈ LL Prod.fst B.lk Y := by
        intro s hs
        obtain ⟨h3, h4, h5⟩ := mem_LL.1 hs
        exact mem_LL.2 ⟨by rw [B.inv]; exact h3.symm, h5, by rw [B.inv]; exact h4⟩
      have hrest : ∀ s ∈ LL Prod.fst B.lk Y, s.1 ≠ q → (B.lk s).1 ≠ q →
          o (B.lk s).1 = o s.1 + δ s := by
        intro s hs h3 h4
        obtain ⟨h5, h6, h7⟩ := mem_LL.1 hs
        exact ho s (mem_LL.2 ⟨h5, mem_erase.2 ⟨h3, h6⟩, mem_erase.2 ⟨h4, h7⟩⟩)
      by_cases h3 : ∃ s0 ∈ LL Prod.fst B.lk Y, s0.1 = q
      · obtain ⟨s0, h4, h5⟩ := h3
        have huniq : ∀ s ∈ LL Prod.fst B.lk Y, s.1 = q → s = s0 := fun s hs h6 =>
          card_le_one.1 h2 s (mem_filter.2 ⟨hs, h6⟩) s0 (mem_filter.2 ⟨h4, h5⟩)
        refine ⟨Function.update o q (o (B.lk s0).1 + δ s0), fun s hs => ?_⟩
        have hcc : ∀ x y : Col, x + y + y = x := by decide
        by_cases h6 : s.1 = q
        · obtain rfl := huniq s hs h6
          rw [Function.update_of_ne (hself s hs h6), h6, Function.update_self, hcc]
        · by_cases h7 : (B.lk s).1 = q
          · have h8 := huniq _ (hback s hs) h7
            rw [h7, Function.update_self, Function.update_of_ne h6, ← h8, B.inv, hδ]
          · rw [Function.update_of_ne h6, Function.update_of_ne h7]; exact hrest s hs h6 h7
      · push Not at h3
        exact ⟨o, fun s hs => hrest s hs (h3 s hs) (h3 _ (hback s hs))⟩
  obtain ⟨o, ho⟩ := main _ B.K Subset.rfl rfl
  refine ⟨o, fun s hs => ho s (mem_LL.2 ⟨hs, B.mem s hs, B.lk_K (B.mem s hs)⟩)⟩

/-- **Corner colours** from the axes: `w s` = colour of the first corner of `s`. -/
theorem pot {B : Body Q} (hB : B.Tree) (χ : Sd Q → Col) (h1 : ∀ s, s.1 ∈ B.K → χ (op s) = χ s)
    (h2 : ∀ s, χ (B.lk s) = χ s) : ∃ w : Sd Q → Col, (∀ s, s.1 ∈ B.K → w s.nx = w s + χ s) ∧
      ∀ s, B.lk s ≠ s → w (B.lk s) = w s + χ s := by
  let ws : Sd Q → Col := fun s => if s.2 = 0 then 0 else if s.2 = 1 then χ (s.1, 0) else
    if s.2 = 2 then χ (s.1, 0) + χ (s.1, 1) else χ (s.1, 1)
  have hws : ∀ s, s.1 ∈ B.K → ws s.nx = ws s + χ s := by
    rintro ⟨q, i⟩ hq
    have e2 : χ (q, 2) = χ (q, 0) := h1 (q, 0) hq
    have e3 : χ (q, 3) = χ (q, 1) := h1 (q, 1) hq
    have c1 : ∀ x : Col, x = 0 + x := by decide
    have c2 : ∀ x y : Col, y = x + y + x := by decide
    have c3 : ∀ x : Col, 0 = x + x := by decide
    clear hq
    revert i
    refine fin4_all ?_ ?_ ?_ ?_
    · exact c1 _
    · exact rfl
    · show χ (q, 1) = χ (q, 0) + χ (q, 1) + χ (q, 2)
      rw [e2]; exact c2 _ _
    · show (0 : Col) = χ (q, 1) + χ (q, 3)
      rw [e3]; exact c3 _
  obtain ⟨o, ho⟩ := offset hB (fun s => ws s + ws (B.lk s) + χ s) (fun s => by
    show ws (B.lk s) + ws (B.lk (B.lk s)) + χ (B.lk s) = _
    rw [B.inv, h2, add_comm (ws (B.lk s))])
  refine ⟨fun s => o s.1 + ws s, fun s hs => ?_, fun s hs => ?_⟩
  · show o s.nx.1 + ws s.nx = o s.1 + ws s + χ s
    rw [hws s hs, ← add_assoc]; rfl
  · show o (B.lk s).1 + ws (B.lk s) = o s.1 + ws s + χ s
    rw [ho s hs]
    have : ∀ x y z t : Col, x + (y + z + t) + z = x + y + t := by decide +kernel
    exact this _ _ _ _

/-! ## Signs along a track -/

/-- The two ends of a track have opposite signed pairs. -/
theorem ends_neg {B : Body Q} {g : Sd Q → SP} {e e' : Sd Q}
    (h1 : ∀ s ∈ B.tk e, g (op s) = neg (g s))
    (h2 : ∀ s ∈ B.tk e, B.lk s ≠ s → g (B.lk s) = neg (g s)) (he' : e' ∈ B.tk e) (hne : e ≠ e')
    (l1 : B.lk e = e) (l2 : B.lk e' = e') : g e' = neg (g e) := by
  have hop : ∀ s ∈ B.tk e, op s ∈ B.tk e := fun s hs => by
    rw [← Body.tk_eq hs, ← Body.tk_op]; exact Body.self_tk _
  have hlk : ∀ s ∈ B.tk e, B.lk s ∈ B.tk e := fun s hs => by
    rw [← Body.tk_eq hs, ← Body.tk_lk]; exact Body.self_tk _
  have hall : ∀ s ∈ B.tk e, g s = g e ∨ g s = neg (g e) := by
    intro s hs
    have h := Body.mem_tk.1 hs
    induction h with
    | refl => exact Or.inl rfl
    | tail _ h4 ih =>
      rename_i b c h3
      have hb := Body.mem_tk.2 h3
      rcases h4 with rfl | rfl
      · rw [h1 b hb]
        rcases ih hb with h5 | h5 <;> rw [h5]
        · exact Or.inr rfl
        · exact Or.inl (neg_neg' _)
      · by_cases h6 : B.lk b = b
        · rw [h6]; exact ih hb
        · rw [h2 b hb h6]
          rcases ih hb with h5 | h5 <;> rw [h5]
          · exact Or.inr rfl
          · exact Or.inl (neg_neg' _)
  rcases hall e' he' with h | h
  swap
  · exact h
  exfalso
  let P : SP → Finset (Sd Q) := fun x => (B.tk e).filter fun s => g s = x
  have c1 : (P (g e)).card ≤ (P (neg (g e))).card := by
    refine card_le_card_of_injOn op (fun s hs => ?_) fun s _ t _ hst => ?_
    · obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hs)
      exact mem_coe.2 (mem_filter.2 ⟨hop s h3, by rw [h1 s h3, h4]⟩)
    · rw [← op_op s, hst, op_op]
  have c2 : ((P (neg (g e))).filter fun s => ¬ B.lk s = s).card ≤
      ((P (g e)).filter fun s => ¬ B.lk s = s).card := by
    refine card_le_card_of_injOn B.lk (fun s hs => ?_) fun s _ t _ hst => ?_
    · obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hs)
      obtain ⟨h5, h6⟩ := mem_filter.1 h3
      refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨hlk s h5, ?_⟩, ?_⟩)
      · rw [h2 s h5 h4, h6, neg_neg']
      · rw [B.inv]; exact fun h => h4 h.symm
    · rw [← B.inv s, hst, B.inv]
  have c3 := card_filter_add_card_filter_not (s := P (g e)) (fun s => B.lk s = s)
  have c4 := card_filter_add_card_filter_not (s := P (neg (g e))) (fun s => B.lk s = s)
  have c5 : 2 ≤ ((P (g e)).filter fun s => B.lk s = s).card := by
    rw [← card_pair hne]
    refine card_le_card fun s hs => ?_
    rw [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact mem_filter.2 ⟨mem_filter.2 ⟨Body.self_tk _, rfl⟩, l1⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨he', h⟩, l2⟩
  have c6 := Body.en_tk (B := B) e
  have c7 : ((P (g e)).filter fun s => B.lk s = s).card +
      ((P (neg (g e))).filter fun s => B.lk s = s).card ≤ (B.en (B.tk e)).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun s hs => ?_
      rcases mem_union.1 hs with hs | hs
      · obtain ⟨h3, h4⟩ := mem_filter.1 hs
        exact mem_filter.2 ⟨(mem_filter.1 h3).1, h4⟩
      · obtain ⟨h3, h4⟩ := mem_filter.1 hs
        exact mem_filter.2 ⟨(mem_filter.1 h3).1, h4⟩
    · rw [Finset.disjoint_left]
      intro s h3 h4
      have h5 := (mem_filter.1 (mem_filter.1 h3).1).2
      have h6 := (mem_filter.1 (mem_filter.1 h4).1).2
      exact neg_ne (g e) (h6.symm.trans h5)
  omega

/-! ## Good blocks -/

theorem Ring.good_all {β : Type*} {R : Ring Q} {blk : Sd Q → β} {i : Fin 3}
    {A : Trk Q → Trk Q → Prop} {φ : Trk Q → Col}
    (h : (R.D blk i).GoodOn A (R.kd blk i) ((R.L i).tks R.all) φ) {g : Sd Q → SP}
    (hax : ∀ e ∈ R.ex, (g e).1 = φ ((R.L i).tr e))
    (hrt : ∀ p ∈ R.ex, ∀ q ∈ R.ex, p ≠ q → (R.L i).tr p = (R.L i).tr q → g q = neg (g p))
    {b : β} (hb : ∃ e ∈ R.ex, blk e = b) : GoodS g (R.ex.filter fun e => blk e = b) := by
  rcases Nat.even_or_odd (R.ex.filter fun e => blk e = b).card with he | ho
  swap
  · exact goodS_of_odd _ ho
  have hall : ∀ e ∈ (R.D blk i).E, (R.D blk i).tr e ∈ (R.L i).tks R.all := fun e he =>
    mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (R.hex e he).2⟩)
  have hends : ∀ t, ((R.D blk i).ends t).card ≤ 2 := by
    intro t
    by_cases h1 : ((R.D blk i).ends t).Nonempty
    · obtain ⟨e, he⟩ := h1
      obtain ⟨h2, h3⟩ := (R.D blk i).mem_ends.1 he
      have h3 : (R.L i).tr e = t := h3
      refine (card_le_card fun x hx => ?_).trans (Body.en_tk (B := R.L i) e)
      obtain ⟨h4, h5⟩ := (R.D blk i).mem_ends.1 hx
      have h5 : (R.L i).tr x = t := h5
      refine mem_filter.2 ⟨Body.tr_eq.1 (h5.trans h3.symm), ?_⟩
      rw [Ring.L_lk]; split_ifs
      · rfl
      · exact (R.hex x h4).1
    · rw [not_nonempty_iff_eq_empty] at h1; rw [h1]; simp
  have hk : R.kd blk i b = (R.D blk i).kind0 b := by
    have h1 : Even ((R.D blk i).bs b) := he
    unfold Ring.kd; rw [ite_eq_left h1]
  have key := Occ.goodB_of_kind0 (Rt := fun p q => g q = neg (g p)) h hall hends hrt hk hb
  rcases key with h1 | ⟨p, h1, q, h2, h3, h4, h5, h6, h7, h8⟩
  · left
    by_contra hc
    push Not at hc
    apply h1
    unfold Occ.S
    have h2 : ∑ e ∈ (R.D blk i).E.filter (fun e => (R.D blk i).blk e = b), φ ((R.D blk i).tr e) =
        ∑ a : Col, ((R.ex.filter fun e => blk e = b).filter fun p => (g p).1 = a).card • a := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := fun e => (g e).1)
        (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨h3, h4⟩ := mem_filter.1 he
      rw [← h4]; exact (hax e (mem_filter.1 h3).1).symm
    rw [h2]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [col_nsmul, ite_eq_right (Nat.not_odd_iff_even.2 (hc a))]
  · right
    refine ⟨p, mem_filter.2 ⟨h1, h4⟩, q, mem_filter.2 ⟨h2, h5⟩, h3, h8, fun r hr hr2 => ?_⟩
    obtain ⟨h9, h10⟩ := mem_filter.1 hr
    rw [hax r h9, hax p h1] at hr2
    exact h7 r h9 h10 hr2

/-! ## The painter -/

/-- the ring `R` describes the region `K` of the complex `S` -/
structure Rep (S : QuadComplex Q) (K : Finset Q) (R : Ring Q) : Prop where
  bk : R.B.K = K
  hl : ∀ s t, S.HL s t → s.1 ∈ K → R.B.lk s = t
  par : ∀ s, R.B.lk s ≠ s → (s.Even ↔ ¬ (R.B.lk s).Even)
  ex : ∀ s, s ∈ R.ex ↔ S.lk s ≠ s ∧ s.1 ∈ K
  ns : ∀ q ∈ K, ¬ S.Straight q
  conn : ∀ i, Cn Prod.fst (R.L i).lk K

/-- the pairs of colours of the sides from corners and axes -/
def f0 (w χ : Sd Q → Col) (s : Sd Q) : Col × Col := (w s, w s + χ s)

/-- the ring closed at the side `a`: `a` gets the pair of its partner turned round, the fourth side of the
quad gets the pair `u`, all others keep theirs -/
def shutF (B : Body Q) (w χ : Sd Q → Col) (a : Sd Q) (u : Col × Col) (s : Sd Q) : Col × Col :=
  if s = a then (w (B.lk a) + χ (B.lk a), w (B.lk a)) else if s = op a.nx then u else f0 w χ s

theorem painter {S : QuadComplex Q} {K : Finset Q} {R : Ring Q} (H : Rep S K R) (j : Fin 3)
    {χ w : Sd Q → Col} (h0 : ∀ s, s.1 ∈ K → χ s ≠ 0) (h1 : ∀ s, s.1 ∈ K → χ (op s) = χ s)
    (h2 : ∀ s, s.1 ∈ K → χ s.nx ≠ χ s) (h3 : ∀ s, s.1 ∈ K → s.1 ≠ (R.a j).1 → w s.nx = w s + χ s)
    (h4 : ∀ s, R.B.lk s ≠ s → s ≠ R.a j → s ≠ R.B.lk (R.a j) →
      χ (R.B.lk s) = χ s ∧ w (R.B.lk s) = w s + χ s)
    {A B C : Col × Col} (eA : A = (w (R.B.lk (R.a j)) + χ (R.B.lk (R.a j)), w (R.B.lk (R.a j))))
    (eB : B = f0 w χ (R.a j).nx) (eC : C = f0 w χ (op (R.a j))) {u1 u2 : Col} (hu : u1 ≠ u2)
    (hx : ∀ x, x ∈ [A.1, A.2, B.1, B.2, C.1, C.2, u1, u2])
    (hb : (if A.2 ≠ B.1 then 1 else 0) + (if B.2 ≠ C.1 then 1 else 0) +
      (if C.2 ≠ u1 then 1 else 0) + (if u2 ≠ A.1 then 1 else 0) ≤ 1) :
    S.Paints K (shutF R.B w χ (R.a j) (u1, u2)) ∧
      QuadComplex.brk K (shutF R.B w χ (R.a j) (u1, u2)) ≤ 1 ∧
      ∀ e ∈ R.ex, QuadComplex.spS (shutF R.B w χ (R.a j) (u1, u2)) e = QuadComplex.spS (f0 w χ) e := by
  set a := R.a j with ha
  let f : Sd Q → Col × Col := shutF R.B w χ a (u1, u2)
  have aK : a.1 ∈ K := H.bk ▸ Ring.a_K j
  have n1 : op a.nx ≠ a := by
    have : ∀ i : Fin 4, i + 1 + 2 ≠ i := by decide
    exact fun h => this a.2 (congrArg Prod.snd h)
  have n2 : a.nx ≠ a := by
    have : ∀ i : Fin 4, i + 1 ≠ i := by decide
    exact fun h => this a.2 (congrArg Prod.snd h)
  have n3 : op a ≠ op a.nx := by
    have : ∀ i : Fin 4, i + 2 ≠ i + 1 + 2 := by decide
    exact fun h => this a.2 (congrArg Prod.snd h)
  have fa : f a = A := (ite_eq_left rfl).trans eA.symm
  have fs : f (op a.nx) = (u1, u2) := (ite_eq_right n1).trans (ite_eq_left rfl)
  have fo : ∀ s, s ≠ a → s ≠ op a.nx → f s = f0 w χ s := fun s h h' =>
    (ite_eq_right h).trans (ite_eq_right h')
  have fn : f a.nx = B := (fo _ n2 (op_ne _).symm).trans eB.symm
  have fp : f (op a) = C := (fo _ (op_ne _) n3).trans eC.symm
  have fq : ∀ s : Sd Q, s.1 ≠ a.1 → f s = f0 w χ s := fun s h =>
    fo s (fun h' => h (h' ▸ rfl)) (fun h' => h (h' ▸ rfl))
  have hla : R.B.lk a ≠ a := R.la j
  have hlaK : (R.B.lk a).1 ∈ K := by rw [← H.bk]; exact R.B.lk_K (H.bk ▸ aK)
  have hso : R.B.lk (op a.nx) = op a.nx := (R.so j).1
  have key : ∀ x y : Col, y ≠ 0 → x ≠ x + y := by decide
  have fne : ∀ s : Sd Q, s.1 ∈ K → (f s).1 ≠ (f s).2 := by
    intro s hs
    by_cases e1 : s = a
    · rw [e1, fa, eA]; exact (key _ _ (h0 _ hlaK)).symm
    · by_cases e2 : s = op a.nx
      · rw [e2, fs]; exact hu
      · rw [fo s e1 e2]; exact key _ _ (h0 _ hs)
  show S.Paints K f ∧ QuadComplex.brk K f ≤ 1 ∧
    ∀ e ∈ R.ex, QuadComplex.spS f e = QuadComplex.spS (f0 w χ) e
  refine ⟨⟨fne, ?_, ?_, fun q hq h => absurd h (H.ns q hq)⟩, ?_, ?_⟩
  · intro s t hst hs
    have e1 := H.hl s t hst hs
    have e2 : R.B.lk s ≠ s := by
      rw [e1]; rintro rfl
      have := S.parity _ _ hst.1
      tauto
    have hcc : ∀ x y : Col, x + y + y = x := by decide
    have e3 : t ≠ op a.nx := by
      intro h; rw [h] at e1
      have : R.B.lk (R.B.lk s) = R.B.lk (op a.nx) := by rw [e1]
      rw [R.B.inv, hso, ← e1] at this
      exact e2 this.symm
    have e4 : s ≠ op a.nx := by rintro rfl; exact e2 hso
    by_cases e5 : s = a
    · rw [e5, fa, eA]
      have e6 : t = R.B.lk a := by rw [← e1, e5]
      rw [e6, fo _ hla (by rw [← e6]; exact e3)]; rfl
    · by_cases e6 : t = a
      · have e7 : s = R.B.lk a := by rw [← e6, ← e1, R.B.inv]
        rw [e6, fa, eA, fo s e5 e4, e7]; rfl
      · have e7 : s ≠ R.B.lk a := by
          intro h; apply e6; rw [← e1, h, R.B.inv]
        obtain ⟨e8, e9⟩ := h4 s e2 e5 e7
        rw [e1] at e8 e9
        rw [fo t e6 e3, fo s e5 e4]
        unfold f0
        rw [e8, e9, hcc]
  · intro q hq x
    by_cases e1 : q = a.1
    · subst e1
      have h5 := hx x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      have g1 : f (a.1, a.2) = A := fa
      have g2 : f (a.1, a.nx.2) = B := fn
      have g3 : f (a.1, (op a).2) = C := fp
      have g4 : f (a.1, (op a.nx).2) = (u1, u2) := fs
      rcases h5 with h | h | h | h | h | h | h | h
      · exact ⟨a.2, Or.inl (by rw [g1, h])⟩
      · exact ⟨a.2, Or.inr (by rw [g1, h])⟩
      · exact ⟨a.nx.2, Or.inl (by rw [g2, h])⟩
      · exact ⟨a.nx.2, Or.inr (by rw [g2, h])⟩
      · exact ⟨(op a).2, Or.inl (by rw [g3, h])⟩
      · exact ⟨(op a).2, Or.inr (by rw [g3, h])⟩
      · exact ⟨(op a.nx).2, Or.inl (by rw [g4, h])⟩
      · exact ⟨(op a.nx).2, Or.inr (by rw [g4, h])⟩
    · have g0 := fq (q, 0) e1
      have g2 := fq (q, 2) e1
      have e2 : w (q, 1) = w (q, 0) + χ (q, 0) := h3 (q, 0) hq e1
      have e3 : w (q, 2) = w (q, 1) + χ (q, 1) := h3 (q, 1) hq e1
      have e4 : χ (q, 2) = χ (q, 0) := h1 (q, 0) hq
      rcases quad_all (w (q, 0)) (χ (q, 0)) (χ (q, 1)) x (h0 (q, 0) hq) (h0 (q, 1) hq)
        (h2 (q, 0) hq) with h | h
      · exact ⟨0, by rw [g0]; exact h⟩
      · refine ⟨2, ?_⟩
        rw [g2]; unfold f0; rw [e4, e3, e2]; exact h
  · rw [QuadComplex.brk_eq, ← Finset.sum_subset (singleton_subset_iff.2 aK)]
    · rw [Finset.sum_singleton, bq_four _ a.2]
      have g1 : f (a.1, a.2) = A := fa
      have g2 : f (a.1, a.2 + 1) = B := fn
      have g3 : f (a.1, a.2 + 2) = C := fp
      have g4 : f (a.1, a.2 + 3) = (u1, u2) := by
        have : (a.1, a.2 + 3) = op a.nx := by
          have : ∀ i : Fin 4, i + 3 = i + 1 + 2 := by decide
          exact Prod.ext rfl (this _)
        rw [this]; exact fs
      rw [g1, g2, g3, g4]
      exact hb
    · intro q hq hq'
      have e1 : q ≠ a.1 := fun h => hq' (mem_singleton.2 h)
      unfold bq
      refine Finset.sum_eq_zero fun k _ => ite_eq_right (not_not.2 ?_)
      have g0 := fq (q, k) e1
      have g2 := fq (q, k + 1) e1
      show (f (q, k)).2 = (f (q, k + 1)).1
      rw [g0, g2]
      exact (h3 (q, k) hq e1).symm
  · intro e he
    have e1 : e ≠ a := by rintro rfl; exact hla (R.hex _ he).1
    have e2 : e ≠ op a.nx := by rintro rfl; exact (R.so j).2 he
    unfold QuadComplex.spS
    rw [fo e e1 e2]

end RightAngle
