module

public import Rooms.Restrict

/-! # Regions with a cycle (Proposition 2, second half)

A region with as many links as quads contains a ring `Z` (every quad of `Z` has two links in `Z`).
In the plane a function `F` on the sides changes exactly when one passes a link of the ring: `F`
tells on which side of the ring a side lies. The turning number of the polygons on the side of an
outer polygon then forces that at least four quads are passed straight. -/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Rooms
variable {Q : Type} [Fintype Q] {S : QuadComplex Q}

/-- The number of links of `q` into `Z`. -/
def dg (S : QuadComplex Q) (Z : Finset Q) (q : Q) : ℕ :=
  (univ.filter fun i : Fin 4 => Inn S Z (q, i)).card

theorem sum_dg {Z W : Finset Q} (h : W ⊆ Z) :
    ∑ q ∈ W, dg S Z q = (univ.filter fun s : Sd Q => Inn S Z s ∧ s.1 ∈ W).card := by
  simp only [dg, card_filter]
  rw [Fintype.sum_prod_type, ← sum_subset (subset_univ W)]
  · refine sum_congr rfl fun q hq => sum_congr rfl fun i _ => ?_
    simp [hq]
  · intro q _ hq; simp [hq]

/-- A ring. -/
structure IsRing (S : QuadComplex Q) (Z : Finset Q) : Prop where
  ne : Z.Nonempty
  two : ∀ q ∈ Z, dg S Z q = 2
  hang : Hang S Z

theorem exists_ring {K : Finset Q} (hK : K.Nonempty) (hin : S.inner K = K.card)
    (hle : ∀ Y ⊆ K, S.inner Y ≤ Y.card) : ∃ Z ⊆ K, IsRing S Z := by
  obtain ⟨Z, hZ1, hZ2⟩ := exists_min_image
    (K.powerset.filter fun Z => Z.Nonempty ∧ S.inner Z = Z.card) card
    ⟨K, by simp [hK, hin]⟩
  simp only [mem_filter, mem_powerset] at hZ1 hZ2
  obtain ⟨hZK, hne, hZi⟩ := hZ1
  have hmin : ∀ W ⊆ Z, W.Nonempty → W ≠ Z → S.inner W < W.card := by
    intro W hW h1 h2
    by_contra h3
    have h4 := hZ2 W ⟨hW.trans hZK, h1, le_antisymm (hle W (hW.trans hZK)) (not_lt.1 h3)⟩
    exact h2 (eq_of_subset_of_card_le hW h4)
  have hsum : ∑ q ∈ Z, dg S Z q = 2 * Z.card := by
    rw [sum_dg subset_rfl, ← hZi, ← card_inn]
    congr 1; ext s
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  have hge : ∀ q ∈ Z, 2 ≤ dg S Z q := by
    intro q hq
    by_cases h1 : (Z.erase q).Nonempty
    · have h2 := hmin _ (erase_subset q Z) h1 (by
        intro h; have := h ▸ hq; simp at this)
      rw [card_erase_of_mem hq] at h2
      have h3 := card_inn (S := S) Z
      have h4 := card_inn (S := S) (Z.erase q)
      -- every link of `Z` is one of `Z \ q` or has an end at `q`
      have h5 : (univ.filter fun s : Sd Q => Inn S Z s).card ≤
          (univ.filter fun s : Sd Q => Inn S (Z.erase q) s).card + (dg S Z q + dg S Z q) := by
        have h6 : (univ.filter fun s : Sd Q => Inn S Z s ∧ s.1 = q).card = dg S Z q := by
          have := sum_dg (S := S) (Z := Z) (W := {q}) (by simpa using hq)
          simpa using this.symm
        have h7 : (univ.filter fun s : Sd Q => Inn S Z s ∧ (mt S s).1 = q).card = dg S Z q := by
          rw [← h6]
          refine card_bij (fun s _ => mt S s) ?_ ?_ ?_
          · intro s hs
            simp only [mem_filter, mem_univ, true_and] at hs ⊢
            exact ⟨hs.1.mt, hs.2⟩
          · intro s _ t _ h
            have := congrArg (mt S) h
            rwa [mt_mt, mt_mt] at this
          · intro s hs
            simp only [mem_filter, mem_univ, true_and] at hs
            exact ⟨mt S s, by simp only [mem_filter, mem_univ, true_and, mt_mt]; exact ⟨hs.1.mt, hs.2⟩,
              mt_mt s⟩
        rw [← h6]
        nth_rewrite 2 [h6]
        rw [← h7]
        refine le_trans ?_ (Nat.add_le_add_left (card_union_le _ _) _)
        refine le_trans ?_ (card_union_le _ _)
        refine card_le_card fun s hs => ?_
        simp only [mem_filter, mem_univ, true_and, mem_union] at hs ⊢
        by_cases h8 : s.1 = q
        · exact .inr (.inl ⟨hs, h8⟩)
        by_cases h9 : (mt S s).1 = q
        · exact .inr (.inr ⟨hs, h9⟩)
        exact .inl ⟨mem_erase.2 ⟨h8, hs.1⟩, hs.2.1, mem_erase.2 ⟨h9, hs.2.2⟩⟩
      have h6 : 1 ≤ Z.card := card_pos.2 hne
      omega
    · have h2 : Z = {q} := by
        rw [not_nonempty_iff_eq_empty, erase_eq_empty_iff] at h1
        rcases h1 with h1 | h1
        · rw [h1] at hq; simp at hq
        · exact h1
      rw [h2] at hsum ⊢
      simp at hsum; omega
  have htwo : ∀ q ∈ Z, dg S Z q = 2 := by
    have h1 : ∑ q ∈ Z, 2 = ∑ q ∈ Z, dg S Z q := by rw [hsum]; simp [mul_comm]
    exact fun q hq => ((sum_eq_sum_iff_of_le hge).1 h1 q hq).symm
  refine ⟨Z, hZK, hne, htwo, ?_⟩
  intro W hW h1 h2
  by_contra hcon
  push Not at hcon
  have h3 := hmin W hW h1 h2
  have h4 : ∑ q ∈ W, dg S Z q = 2 * W.card := by
    rw [sum_congr rfl fun q hq => htwo q (hW hq)]; simp [mul_comm]
  rw [sum_dg hW] at h4
  have h5 := card_inn (S := S) W
  have h6 : (univ.filter fun s : Sd Q => Inn S Z s ∧ s.1 ∈ W) =
      univ.filter fun s : Sd Q => Inn S W s := by
    ext s; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1.2.1, hcon s h.1 h.2⟩, fun h => ⟨h.mono hW, h.1⟩⟩
  rw [h6] at h4
  omega

/-! ### The ring passes straight -/

theorem nx_ne (s : Sd Q) : s.nx.nx ≠ s := by
  rcases s with ⟨q, i⟩
  simp only [Sd.nx, ne_eq, Prod.mk.injEq, true_and]
  revert i; decide

theorem even_nx (s : Sd Q) : s.nx.Even ↔ ¬ s.Even := by
  rcases s with ⟨q, i⟩
  simp only [Sd.nx, Sd.Even]
  revert i; decide

theorem mt_ne {s : Sd Q} (h : S.glue s ≠ none) : mt S s ≠ s := by
  intro h1; have := even_mt h; rw [h1] at this; tauto

/-- The two sides of a quad of the ring that are opposite and in the ring. -/
def Opp (S : QuadComplex Q) (Z : Finset Q) (q : Q) : Prop :=
  ∃ i, Inn S Z (q, i) ∧ Inn S Z (q, i + 2)

theorem fin4_cases (a b : Fin 4) : b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 := by
  revert a b; decide

theorem card3 : ∀ i j : Fin 4, (j ≠ i ∧ j ≠ i + 2) → ({i, i + 2, j} : Finset (Fin 4)).card = 3 := by
  decide

theorem no_loop : ∀ i j k : Fin 4, (j = i ∨ j = i + 2) → (k = i ∨ k = i + 2) → j ≠ k →
    ¬ ((j = 0 ∨ j = 2) ↔ ¬ (k = 0 ∨ k = 2)) := by decide

theorem IsRing.passed {Z K : Finset Q} (h : IsRing S Z) (hZK : Z ⊆ K) {q : Q} (hq : q ∈ Z)
    (ho : Opp S Z q) : S.PassedStraight K q := by
  obtain ⟨i, h1, h2⟩ := ho
  have hall : ∀ j, Inn S Z (q, j) → j = i ∨ j = i + 2 := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have h3 := h.two q hq
    have h4 : ({i, i + 2, j} : Finset (Fin 4)) ⊆ univ.filter fun i : Fin 4 => Inn S Z (q, i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      simp only [mem_filter, mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact hj
    have h5 := card_le_card h4
    have h6 := card3 i j hcon
    unfold dg at h3; omega
  -- no link from `q` to itself
  have hself : ∀ s : Sd Q, Inn S Z s → s.1 = q → (mt S s).1 ≠ q := by
    rintro ⟨q', j⟩ hj rfl hm
    have hj' := hj.mt
    have e : mt S (q', j) = (q', (mt S (q', j)).2) := by
      ext
      · exact hm
      · rfl
    rw [e] at hj'
    have h7 := even_mt hj.2.1
    have h8 := mt_ne hj.2.1
    rw [e] at h7 h8
    have a1 := hall j hj
    have a2 := hall _ hj'
    generalize (mt S (q', j)).2 = k at *
    have h9 : j ≠ k := by rintro rfl; exact h8 rfl
    simp only [Sd.Even] at h7
    exact no_loop i j k a1 a2 h9 h7
  let r : Q → Q → Prop := fun x y => S.Adj x y ∧ x ∈ K ∧ x ≠ q ∧ y ∈ K ∧ y ≠ q
  have e1 := hself _ h1 rfl
  have e2 := hself _ h2 rfl
  refine ⟨i, _, _, glue_mt h1.2.1, glue_mt h2.2.1, hZK h1.2.2, e1, hZK h2.2.2, e2, ?_⟩
  by_contra hcon
  let W : Finset Q := Z.filter fun x => x ≠ q ∧ Relation.ReflTransGen r (mt S (q, i)).1 x
  have hW : ∀ x, x ∈ W ↔ x ∈ Z ∧ x ≠ q ∧ Relation.ReflTransGen r (mt S (q, i)).1 x := by
    intro x; simp [W]
  have hWZ : W ⊆ Z := filter_subset _ _
  -- the only link out of `W` leads to `q`, through the side `i`
  have hout : ∀ s, Inn S Z s → s.1 ∈ W → (mt S s).1 ∉ W → s = mt S (q, i) := by
    intro s hs hs1 hs2
    obtain ⟨a1, a2, a3⟩ := (hW _).1 hs1
    have a4 : (mt S s).1 = q := by
      by_contra a4
      exact hs2 ((hW _).2 ⟨hs.2.2, a4, a3.tail ⟨⟨s, _, glue_mt hs.2.1, rfl, rfl⟩, hZK a1, a2,
        hZK hs.2.2, a4⟩⟩)
    have a5 := hs.mt
    have e : mt S s = (q, (mt S s).2) := by
      ext
      · exact a4
      · rfl
    rw [e] at a5
    rcases hall _ a5 with a6 | a6
    · rw [← mt_mt (S := S) s, e, a6]
    · exfalso
      apply hcon
      have : s = mt S (q, i + 2) := by rw [← mt_mt (S := S) s, e, a6]
      rw [← this]; exact a3
  have h3 : ∑ x ∈ W, dg S Z x = 2 * W.card := by
    rw [sum_congr rfl fun x hx => h.two x (hWZ hx)]; simp [mul_comm]
  rw [sum_dg hWZ] at h3
  have h4 : (univ.filter fun s : Sd Q => Inn S Z s ∧ s.1 ∈ W) =
      insert (mt S (q, i)) (univ.filter fun s : Sd Q => Inn S W s) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨a1, a2⟩
      by_cases a3 : (mt S s).1 ∈ W
      · exact .inr ⟨a2, a1.2.1, a3⟩
      · exact .inl (hout s a1 a2 a3)
    · rintro (rfl | a1)
      · exact ⟨h1.mt, (hW _).2 ⟨h1.2.2, e1, .refl⟩⟩
      · exact ⟨a1.mono hWZ, a1.1⟩
  rw [h4, card_insert_of_notMem, card_inn] at h3
  · omega
  · simp only [mem_filter, mem_univ, true_and]
    intro a1
    have := a1.2.2
    rw [mt_mt] at this
    exact ((hW _).1 this).2.1 rfl

end Rooms
