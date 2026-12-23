module

public import Rooms.Ring

/-! # A ring in the plane passes at least four quads straight; every region is of kind (T) or (R) -/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Rooms
variable {Q : Type} [Fintype Q] {S : QuadComplex Q} {P : Type*} [Fintype P]

/-- The turning numbers of the boundary polygons: (90 degree corners) - (270 degree corners) is 4
or -4, and 4 at least once. -/
structure Turned (B : Bal S) (c : Sd Q → P) (τ : P → ℤ) : Prop where
  tau : ∀ j, τ j = 1 ∨ τ j = -1
  turn : ∀ j, ∑ s with S.glue s = none ∧ c s = j, (1 - 2 * (B.r s : ℤ)) = 4 * τ j
  outer : ∃ j, τ j = 1

theorem f2_cases : ∀ x y : Dims.F2, x ≠ y → x = y + 1 := by decide
theorem f2_ne : ∀ x : Dims.F2, x + 1 ≠ x := by decide
theorem f2_one : ∀ x y : Dims.F2, 1 = x + y → y = x + 1 := by decide
theorem f2_zero : ∀ x y : Dims.F2, 0 = x + y → y = x := by decide

/-- The function `F` of a ring. -/
theorem exists_side (hS : S.Connected) {c : Sd Q → P} (hc : Dims.IsParts S c)
    (hp : S.links + 2 ≤ Fintype.card P + Fintype.card Q) {Z : Finset Q} (hZ : IsRing S Z) :
    ∃ g : P → Dims.F2, (∀ s, Inn S Z s → g (c s.nx) = g (c s) + 1) ∧
      ∀ s, ¬ Inn S Z s → g (c s.nx) = g (c s) := by
  obtain ⟨g, hg⟩ := Dims.potential hS hc hp (f := fun s => if Inn S Z s then 1 else 0)
    ⟨fun s hs => by simp [show ¬ Inn S Z s from fun h => h.2.1 hs],
     fun s t hs => by
      have : t = mt S s := (mt_some hs).symm
      simp only [this, inn_mt_iff],
     fun q => by
      rw [sum_boole]
      change ((dg S Z q : ℕ) : ZMod 2) = 0
      by_cases hq : q ∈ Z
      · rw [hZ.two q hq]; rfl
      · have : dg S Z q = 0 := by
          unfold dg; rw [card_eq_zero, filter_eq_empty_iff]
          exact fun i _ h => hq h.1
        rw [this]; rfl⟩
  refine ⟨g, fun s hs => f2_one _ _ ?_, fun s hs => f2_zero _ _ ?_⟩
  · rw [← hg s, ite_eq_left hs]
  · rw [← hg s, ite_eq_right hs]

theorem ne23 : ∀ i : Fin 4, i + 2 ≠ i + 3 := by decide

/-- At one quad of the ring. `F` is given at the four corners. -/
theorem local_ring (F : Fin 4 → Dims.F2) (I w : Fin 4 → Prop) (φ : Fin 4 → ℤ) (e : Dims.F2)
    (h1 : ∀ i, I i → F (i + 1) = F i + 1) (h0 : ∀ i, ¬ I i → F (i + 1) = F i)
    (h2 : (univ.filter I).card = 2) (hφ : ∀ i, φ i ≤ 1) (hg : ∀ i, ¬ w i → φ i ≤ -1)
    (hw : ∀ i, w i → w (i + 1) → φ (i + 1) ≤ -1) :
    ∑ i with ¬ I i ∧ F i ≠ e, φ i ≤ if ∃ i, I i ∧ I (i + 2) then 1 else 0 := by
  have a : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  -- the two cases after a turn
  have opp : ∀ i, I i → I (i + 2) → ¬ I (i + 1) → ¬ I (i + 3) →
      ∑ i with ¬ I i ∧ F i ≠ e, φ i ≤ if ∃ i, I i ∧ I (i + 2) then 1 else 0 := by
    intro i b0 b2 b1 b3
    rw [ite_eq_left ⟨i, b0, b2⟩]
    have c1 := h1 _ b0
    have c2 := h0 _ b1
    have c3 := h1 _ b2
    rw [show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl] at c2
    rw [show i + 2 + 1 = i + 3 by rw [add_assoc]; rfl] at c3
    have c4 : (F (i + 1) = e ↔ F (i + 3) ≠ e) := by
      rw [c3, c2]; generalize F (i + 1) = x; revert x e; decide
    by_cases d : F (i + 1) = e
    · have : (univ.filter fun i => ¬ I i ∧ F i ≠ e) ⊆ {i + 3} := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_singleton] at hj ⊢
        rcases fin4_cases i j with rfl | rfl | rfl | rfl <;> tauto
      rcases subset_singleton_iff.1 this with h | h <;> rw [h]
      · simp
      · simpa using hφ _
    · have : (univ.filter fun i => ¬ I i ∧ F i ≠ e) ⊆ {i + 1} := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_singleton] at hj ⊢
        rcases fin4_cases i j with rfl | rfl | rfl | rfl <;> tauto
      rcases subset_singleton_iff.1 this with h | h <;> rw [h]
      · simp
      · simpa using hφ _
  have adj : ∀ i, I i → I (i + 1) → ¬ I (i + 2) → ¬ I (i + 3) →
      ∑ i with ¬ I i ∧ F i ≠ e, φ i ≤ if ∃ i, I i ∧ I (i + 2) then 1 else 0 := by
    intro i b0 b1 b2 b3
    have c2 := h0 _ b2
    have d := hw (i + 2)
    rw [show i + 2 + 1 = i + 3 by rw [add_assoc]; rfl] at c2 d
    refine le_trans ?_ (show (0 : ℤ) ≤ _ by split_ifs <;> norm_num)
    by_cases h : F (i + 2) = e
    · have : (univ.filter fun i => ¬ I i ∧ F i ≠ e) = ∅ := by
        rw [filter_eq_empty_iff]
        intro j _
        rcases fin4_cases i j with rfl | rfl | rfl | rfl
        · tauto
        · tauto
        · tauto
        · rw [c2]; tauto
      rw [this]; simp
    · have : (univ.filter fun i => ¬ I i ∧ F i ≠ e) = {i + 2, i + 3} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_insert]
        constructor
        · rintro ⟨h3, _⟩
          rcases fin4_cases i j with rfl | rfl | rfl | rfl <;> tauto
        · rintro (rfl | rfl)
          · exact ⟨b2, h⟩
          · exact ⟨b3, by rw [c2]; exact h⟩
      have hne : i + 2 ≠ i + 3 := ne23 i
      rw [this, sum_pair hne]
      have g1 := hφ (i + 2)
      have g2 := hφ (i + 3)
      by_cases w1 : w (i + 2)
      · by_cases w2 : w (i + 3)
        · have := d w1 w2; omega
        · have := hg _ w2; omega
      · have := hg _ w1; omega
  have hcard : (if I 0 then 1 else 0) + (if I 1 then 1 else 0) + (if I 2 then 1 else 0) +
      (if I 3 then 1 else 0) = 2 := by
    rw [← h2, card_filter, Fin.sum_univ_four]
  by_cases i0 : I 0 <;> by_cases i1 : I 1 <;> by_cases i2 : I 2 <;> by_cases i3 : I 3 <;>
    simp only [i0, i1, i2, i3, ite_true, ite_false] at hcard <;> try omega
  · exact adj 0 i0 i1 i2 i3
  · exact opp 0 i0 i2 i1 i3
  · exact adj 3 i3 i0 i1 i2
  · exact adj 1 i1 i2 i3 i0
  · exact opp 1 i1 i3 i2 i0
  · exact adj 2 i2 i3 i0 i1

/-- **In the plane a ring passes at least four quads straight.** -/
theorem four_opp (hS : S.Connected) {c : Sd Q → P} (hc : Dims.IsParts S c)
    (hp : S.links + 2 ≤ Fintype.card P + Fintype.card Q) (B : Bal S) {τ : P → ℤ}
    (hτ : Turned B c τ) {Z : Finset Q} (hZ : IsRing S Z) : 4 ≤ (Z.filter (Opp S Z)).card := by
  obtain ⟨g, g1, g0⟩ := exists_side hS hc hp hZ
  obtain ⟨j0, hj0⟩ := hτ.outer
  obtain ⟨e, he⟩ : ∃ e, e = g j0 := ⟨_, rfl⟩
  -- outside the ring `F` is constant on a quad
  have hconst : ∀ q, q ∉ Z → ∀ i, g (c (q, i)) = g (c (q, 0)) := by
    intro q hq
    have h : ∀ i, g (c (q, i + 1)) = g (c (q, i)) := fun i => g0 (q, i) fun h => hq h.1
    intro i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    fin_cases i
    · rfl
    · exact h0
    · exact h1.trans h0
    · exact h2.trans (h1.trans h0)
  let Y : Finset Q := univ.filter fun q => q ∈ Z ∨ g (c (q, 0)) = e
  have hY : ∀ q, q ∈ Y ↔ q ∈ Z ∨ g (c (q, 0)) = e := by simp [Y]
  have hZY : Z ⊆ Y := fun q hq => (hY q).2 (.inl hq)
  have hmem : ∀ s : Sd Q, g (c s) = e → s.1 ∈ Y := by
    rintro ⟨q, i⟩ h
    by_cases hq : q ∈ Z
    · exact hZY hq
    · exact (hY q).2 (.inr (by rw [← hconst q hq i]; exact h))
  have hout : ∀ s : Sd Q, s.1 ∈ Y → s.1 ∉ Z → g (c s) = e := by
    rintro ⟨q, i⟩ h hq
    rw [hconst q hq i]; exact ((hY q).1 h).resolve_left hq
  -- a link on the side `e` stays in `Y`
  have hin : ∀ s, S.glue s ≠ none → g (c s) = e → ¬ Inn S Z s → Inn S Y s := by
    intro s hs h1 h2
    refine ⟨hmem s h1, hs, hmem _ ?_⟩
    have h3 : c (mt S s).nx = c s := hc.link s _ (glue_mt hs)
    have h4 : ¬ Inn S Z (mt S s) := by rwa [inn_mt_iff]
    rw [← g0 _ h4, h3, h1]
  have hhang : Hang S Y := by
    intro W hW h1 h2
    by_contra hcon
    push Not at hcon
    -- a set of `Y` without `Z` that is closed in `Y` is closed
    have key : ∀ V ⊆ Y, V.Nonempty → (∀ s, Inn S Y s → s.1 ∈ V → (mt S s).1 ∈ V) →
        Disjoint V Z → False := by
      intro V hV hne hcl hd
      obtain ⟨z, hz⟩ := hZ.ne
      refine disjoint_left.1 hd (closed_eq_univ hS hne ?_ z) hz
      intro s hs h3
      have h4 : s.1 ∉ Z := disjoint_left.1 hd h3
      exact hcl s (hin s hs (hout s (hV h3) h4) fun h => h4 h.1) h3
    by_cases h3 : Disjoint W Z
    · exact key W hW h1 hcon h3
    · have h4 : W ∩ Z = Z := by
        by_contra h4
        obtain ⟨s, h5, h6, h7⟩ := hZ.hang (W ∩ Z) inter_subset_right
          (by rwa [not_disjoint_iff_nonempty_inter] at h3) h4
        exact h7 (mem_inter.2 ⟨hcon s (h5.mono hZY) (mem_inter.1 h6).1, h5.2.2⟩)
      refine key (Y \ W) sdiff_subset ?_ (fun s hs h => no_link_symm hcon hs h) ?_
      · rw [sdiff_nonempty]; exact fun h => h2 (Subset.antisymm hW h)
      · rw [disjoint_left]
        intro x hx hx'
        rw [← h4] at hx'
        exact (mem_sdiff.1 hx).2 (mem_inter.1 hx').1
  -- the boundary parts of `Y`: those with `F = e`, and one more
  let c' : Sd Y → Option {j // g j = e} := fun s =>
    if h : g (c (up s)) = e then some ⟨_, h⟩ else none
  have hc'1 : ∀ s t : Sd Y, c (up s) = c (up t) → c' s = c' t := by
    intro s t h; simp only [c', h]
  have hc'2 : ∀ s : Sd Y, g (c (up s)) ≠ e → c' s = none := by
    intro s h; simp only [c', h, dite_false]
  have hparts : Dims.IsParts (res S Y) c' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | ⟨j, hj⟩)
      · obtain ⟨z, hz⟩ := hZ.ne
        have h3 := hZ.two z hz
        obtain ⟨i, hi⟩ : (univ.filter fun i : Fin 4 => Inn S Z (z, i)).Nonempty := by
          rw [← card_pos]; unfold dg at h3; omega
        replace hi : Inn S Z (z, i) := (mem_filter.1 hi).2
        have h4 := g1 _ hi
        by_cases h5 : g (c (z, i)) = e
        · refine ⟨(⟨z, hZY hz⟩, i + 1), hc'2 _ ?_⟩
          change g (c (Sd.nx (z, i))) ≠ e
          rw [h4, h5]; exact f2_ne e
        · exact ⟨(⟨z, hZY hz⟩, i), hc'2 _ h5⟩
      · obtain ⟨s, rfl⟩ := hc.onto j
        obtain ⟨t, rfl⟩ := exists_up (hmem s hj)
        exact ⟨t, by simp only [c', hj, dite_true]⟩
    · intro s hs
      rw [res_none] at hs
      by_cases h3 : S.glue (up s) = none
      · exact hc'1 _ _ (hc.wall _ h3)
      · have h4 : ¬ Inn S Z (up s) := fun h => hs (h.mono hZY)
        have h5 : g (c (up s)) ≠ e := fun h => hs (hin _ h3 h h4)
        rw [hc'2 s h5, hc'2]
        rw [up_nx, g0 _ h4]; exact h5
    · intro s t hs
      obtain ⟨h3, h4⟩ := res_some.1 hs
      refine hc'1 _ _ ?_
      rw [up_nx, h4]
      exact hc.link _ _ (glue_mt h3.2.1)
  have hYne : Y.Nonempty := hZ.ne.mono hZY
  have hnum := Dims.parts_le (hhang.connected hYne) hparts
  rw [res_links, Fintype.card_option, Fintype.card_coe, Fintype.card_subtype] at hnum
  -- the sum of the turning numbers on the side `e`
  have hT : 2 - ((univ.filter fun j => g j = e).card : ℤ) ≤ ∑ j with g j = e, τ j := by
    have h3 : j0 ∈ univ.filter fun j => g j = e := by simp [he]
    rw [card_eq_sum_ones, ← add_sum_erase _ _ h3, ← add_sum_erase _ _ h3, hj0]
    push_cast
    have : ∑ j ∈ (univ.filter fun j => g j = e).erase j0, -(1 : ℤ) ≤
        ∑ j ∈ (univ.filter fun j => g j = e).erase j0, τ j :=
      sum_le_sum fun j _ => by rcases hτ.tau j with h | h <;> rw [h]; norm_num
    rw [sum_neg_distrib] at this
    linarith
  -- the sides of `Y`
  let D1 : Finset (Sd Q) := univ.filter fun s => S.glue s = none ∧ g (c s) = e
  let D2 : Finset (Sd Q) := univ.filter fun s => s.1 ∈ Z ∧ ¬ Inn S Z s ∧ g (c s) ≠ e
  have hD : (univ.filter fun s : Sd Q => s.1 ∈ Y ∧ ¬ Inn S Y s) = D1 ∪ D2 := by
    ext s
    simp only [D1, D2, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : ¬ Inn S Z s := fun h => h4 (h.mono hZY)
      by_cases h6 : g (c s) = e
      · refine .inl ⟨?_, h6⟩
        by_contra h7; exact h4 (hin s h7 h6 h5)
      · refine .inr ⟨?_, h5, h6⟩
        by_contra h7; exact h6 (hout s h3 h7)
    · rintro (⟨h3, h4⟩ | ⟨h3, h4, h5⟩)
      · exact ⟨hmem s h4, fun h => h.2.1 h3⟩
      · refine ⟨hZY h3, fun h => ?_⟩
        have h6 : ¬ Inn S Z (mt S s) := by rwa [inn_mt_iff]
        have h7 : g (c (mt S s)) = g (c s) := by
          rw [← g0 _ h6, hc.link s _ (glue_mt h.2.1)]
        by_cases h8 : (mt S s).1 ∈ Z
        · exact h4 ⟨h3, h.2.1, h8⟩
        · exact h5 (by rw [← h7]; exact hout _ h.2.2 h8)
  have hdisj : Disjoint D1 D2 := by
    simp only [D1, D2, disjoint_filter]; tauto
  have hstar := B.star Y
  rw [hD, sum_union hdisj, sum_union hdisj] at hstar
  have hb1 : ∑ s ∈ D1, B.b s = 0 := sum_eq_zero fun s hs => B.wall s (mem_filter.1 hs).2.1
  -- the number of sides of `Y`
  have hcard : 4 * Y.card = 2 * S.inner Y + (D1.card + D2.card) := by
    rw [← card_union_of_disjoint hdisj, ← hD, ← card_inn]
    have h3 : (univ.filter fun s : Sd Q => s.1 ∈ Y).card = 4 * Y.card := by
      have : (univ.filter fun s : Sd Q => s.1 ∈ Y) = Y ×ˢ univ := by ext ⟨q, i⟩; simp
      rw [this, card_product]; simp [mul_comm]
    rw [← h3, ← card_union_of_disjoint]
    · congr 1; ext s; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h; by_cases h' : Inn S Y s
        · exact .inl h'
        · exact .inr ⟨h, h'⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    · rw [disjoint_filter]; tauto
  have hturn : (D1.card : ℤ) - 2 * ∑ s ∈ D1, (B.r s : ℤ) = 4 * ∑ j with g j = e, τ j := by
    rw [mul_sum (univ.filter fun j => g j = e), sum_congr rfl fun j _ => (hτ.turn j).symm]
    have h3 : ∀ j, ∑ s with S.glue s = none ∧ c s = j, (1 - 2 * (B.r s : ℤ)) =
        ∑ s : Sd Q, if S.glue s = none ∧ c s = j then (1 - 2 * (B.r s : ℤ)) else 0 := fun j => by
      rw [sum_filter]
    rw [sum_congr rfl fun j _ => h3 j, sum_comm]
    have h4 : ∀ s : Sd Q, (∑ j with g j = e, if S.glue s = none ∧ c s = j then
        (1 - 2 * (B.r s : ℤ)) else 0) =
        if S.glue s = none ∧ g (c s) = e then (1 - 2 * (B.r s : ℤ)) else 0 := by
      intro s
      by_cases h5 : S.glue s = none
      · simp only [h5, true_and]
        rw [sum_ite_eq]
        simp
      · simp [h5]
    rw [sum_congr rfl fun s _ => h4 s, ← sum_filter]
    change _ = ∑ s ∈ D1, (1 - 2 * (B.r s : ℤ))
    rw [sum_sub_distrib, ← mul_sum]; simp
  have hmain : 4 ≤ ∑ s ∈ D2, (2 * (B.r s : ℤ) - 1 - 2 * (B.b s : ℤ)) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have h3 : ((S.inner Y : ℤ) + ∑ s ∈ D2, (B.b s : ℤ)) =
        ∑ s ∈ D1, (B.r s : ℤ) + ∑ s ∈ D2, (B.r s : ℤ) := by
      have : S.inner Y + ∑ s ∈ D2, B.b s = ∑ s ∈ D1, B.r s + ∑ s ∈ D2, B.r s := by omega
      exact_mod_cast this
    have h4 : ∑ s ∈ D2, (1 : ℤ) = D2.card := by simp
    rw [h4]
    have h5 : (4 : ℤ) * Y.card = 2 * S.inner Y + (D1.card + D2.card) := by exact_mod_cast hcard
    have h6 : ((univ.filter fun j => g j = e).card : ℤ) + 1 + Y.card ≤ S.inner Y + 2 := by
      exact_mod_cast hnum
    linarith
  -- quad by quad
  have hloc : ∑ s ∈ D2, (2 * (B.r s : ℤ) - 1 - 2 * (B.b s : ℤ)) ≤
      ∑ q ∈ Z, if Opp S Z q then (1 : ℤ) else 0 := by
    have h3 : D2 = (Z ×ˢ (univ : Finset (Fin 4))).filter
        fun s : Sd Q => ¬ Inn S Z s ∧ g (c s) ≠ e := by
      ext ⟨q, i⟩; simp [D2]
    rw [h3, sum_filter, sum_product]
    refine sum_le_sum fun q hq => ?_
    have h4 := local_ring (fun i => g (c (q, i))) (fun i => Inn S Z (q, i))
      (fun i => S.glue (q, i) = none) (fun i => 2 * (B.r (q, i) : ℤ) - 1 - 2 * (B.b (q, i) : ℤ)) e
      (fun i h => g1 (q, i) h) (fun i h => g0 (q, i) h) (hZ.two q hq)
      (fun i => by have := B.r_le (q, i); omega)
      (fun i h => by have := B.r_le (q, i); have := B.pos (q, i) h; omega)
      (fun i h h' => by
        have : B.r (q, i + 1) = 0 := B.turn (q, i) h h'
        simp only [this]; push_cast; omega)
    rw [← sum_filter]
    refine h4.trans (le_of_eq ?_)
    by_cases h5 : Opp S Z q
    · rw [ite_eq_left h5]; exact ite_eq_left h5
    · rw [ite_eq_right h5]; exact ite_eq_right h5
  rw [sum_boole] at hloc
  have := hmain.trans hloc
  exact_mod_cast this

/-- **Proposition 2** for abstract complexes: the complex is in the class C. -/
theorem Bal.inC (hS : S.Connected) {c : Sd Q → P} (hc : Dims.IsParts S c)
    (hp : S.links + 2 ≤ Fintype.card P + Fintype.card Q) (B : Bal S) {τ : P → ℤ}
    (hτ : Turned B c τ) : S.InC := by
  intro q hq
  rcases B.region hq with h | h
  · exact .inl h
  right
  have hns := region_not_straight hq
  have h4 := (B.count hns).1
  refine ⟨h, ?_, ?_⟩
  · intro x hx hx'
    have : 0 < ((S.region q).filter S.FourWay).card := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hx'⟩⟩
    omega
  · obtain ⟨Z, hZK, hZ⟩ := exists_ring (region_nonempty q) h fun Y hY =>
      le_trans (Nat.le_add_right _ _) (B.count fun x hx => hns x (hY hx)).1
    refine le_trans (by norm_num) ((four_opp hS hc hp B hτ hZ).trans (card_le_card ?_))
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hZK hx.1, hZ.passed hZK hx.1 hx.2⟩

end Rooms
