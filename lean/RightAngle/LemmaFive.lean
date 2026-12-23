module

public import RightAngle.Rooted

/-! # Lemma 5 (section 4)

A tree with blocks (no doubles, sizes at least 2, every node has the total 3) can be solved,
except for K4 and for K4 after one merge; for blocks of even size only K4 remains. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace Occ
variable {V ι β : Type*} {Adj : V → V → Prop} {D : Occ V ι β} {U : Finset V}

/-- K4 after one merge: a path of three nodes, one block of size 2 with the two ends and one of
size 3 with all nodes. -/
structure Exc3 (Adj : V → V → Prop) (D : Occ V ι β) (U : Finset V) : Prop where
  card : U.card = 3
  le : ∀ e ∈ D.E, D.bs (D.blk e) ≤ 3
  all : ∀ e ∈ D.E, D.bs (D.blk e) = 3 → ∀ u ∈ U, ∃ e' ∈ D.E, D.blk e' = D.blk e ∧ D.tr e' = u
  one : ∀ e ∈ D.E, ∀ e' ∈ D.E, D.bs (D.blk e) = 3 → D.bs (D.blk e') = 3 → D.blk e = D.blk e'
  pair : ∀ t ∈ U, ∀ u ∈ U, t ≠ u → ¬ Adj t u → ∃ e ∈ D.E, ∃ e' ∈ D.E, D.tr e = t ∧ D.tr e' = u ∧
    D.blk e = D.blk e' ∧ D.bs (D.blk e) = 2
  odd : ∃ e ∈ D.E, D.bs (D.blk e) = 3

/-- K4: four nodes, all blocks are pairs, every pair which does not cross is a block. -/
structure Exc4 (Adj : V → V → Prop) (D : Occ V ι β) (U : Finset V) : Prop where
  card : U.card = 4
  two : ∀ e ∈ D.E, D.bs (D.blk e) = 2
  pair : ∀ t ∈ U, ∀ u ∈ U, t ≠ u → ¬ Adj t u → ∃ e ∈ D.E, ∃ e' ∈ D.E, D.tr e = t ∧ D.tr e' = u ∧
    D.blk e = D.blk e'

namespace Cub

theorem exc3_of_path (h : Cub Adj D U ∅) {t p c : V} {e1 e2 f1 f2 g : ι}
    (L : D.Leaf Adj U t p e1 e2) (hct : c ≠ t) (hcp : c ≠ p) (hU : U = {t, p, c})
    (hAcp : Adj c p) (hf1 : f1 ∈ D.E) (hf2 : f2 ∈ D.E) (hg : g ∈ D.E)
    (hf1t : D.tr f1 = c) (hf2t : D.tr f2 = c) (hgt : D.tr g = p) (hf1b : D.blk f1 = D.blk e1)
    (hf2b : D.blk f2 = D.blk e2) (hgb : D.blk g = D.blk e2)
    (hall : ∀ e ∈ D.E, e = e1 ∨ e = e2 ∨ e = f1 ∨ e = f2 ∨ e = g) : Exc3 Adj D U := by
  have hb := L.blk
  have n1 : e1 ≠ f1 := by rintro rfl; exact hct (hf1t.symm.trans L.t1)
  have n2 : e2 ≠ f2 := by rintro rfl; exact hct (hf2t.symm.trans L.t2)
  have n3 : e2 ≠ g := by rintro rfl; exact L.hpt (hgt.symm.trans L.t2)
  have n4 : f2 ≠ g := by rintro rfl; exact hcp (hf2t.symm.trans hgt)
  have b1 : D.bs (D.blk e1) = 2 := by
    unfold bs
    rw [← card_pair n1]
    congr 1
    ext e
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hall e h1 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd h2.symm hb
      · exact Or.inr rfl
      · exact absurd (h2.symm.trans hf2b) hb
      · exact absurd (h2.symm.trans hgb) hb
    · rintro (rfl | rfl)
      · exact ⟨L.h1, rfl⟩
      · exact ⟨hf1, hf1b⟩
  have b2 : D.bs (D.blk e2) = 3 := by
    unfold bs
    have : ({e2, f2, g} : Finset ι).card = 3 := by
      rw [card_eq_three]; exact ⟨e2, f2, g, n2, n3, n4, rfl⟩
    rw [← this]
    congr 1
    ext e
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hall e h1 with rfl | rfl | rfl | rfl | rfl
      · exact absurd h2 hb
      · exact Or.inl rfl
      · exact absurd (hf1b.symm.trans h2) hb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨L.h2, rfl⟩
      · exact ⟨hf2, hf2b⟩
      · exact ⟨hg, hgb⟩
  have hblk : ∀ e ∈ D.E, D.blk e = D.blk e1 ∨ D.blk e = D.blk e2 := by
    intro e he
    rcases hall e he with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl hf1b
    · exact Or.inr hf2b
    · exact Or.inr hgb
  have h32 : ∀ e ∈ D.E, D.bs (D.blk e) = 3 → D.blk e = D.blk e2 := by
    intro e he h3
    rcases hblk e he with h4 | h4
    · rw [h4, b1] at h3; omega
    · exact h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨e2, L.h2, b2⟩⟩
  · rw [hU, card_eq_three]
    exact ⟨t, p, c, L.hpt.symm, hct.symm, hcp.symm, rfl⟩
  · intro e he
    rcases hblk e he with h4 | h4 <;> rw [h4]
    · omega
    · omega
  · intro e he h3 u hu
    rw [h32 e he h3]
    rw [hU] at hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨e2, L.h2, rfl, L.t2⟩
    · exact ⟨g, hg, hgb, hgt⟩
    · exact ⟨f2, hf2, hf2b, hf2t⟩
  · intro e he e' he' h3 h3'
    rw [h32 e he h3, h32 e' he' h3']
  · intro x hx u hu hxu hA
    rw [hU] at hx hu
    simp only [mem_insert, mem_singleton] at hx hu
    have h5 := L.adj
    have h6 := h.symm _ _ h5
    have h7 := h.symm _ _ hAcp
    rcases hx with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
    · exact absurd rfl hxu
    · exact absurd h5 hA
    · exact ⟨e1, L.h1, f1, hf1, L.t1, hf1t, hf1b.symm, b1⟩
    · exact absurd h6 hA
    · exact absurd rfl hxu
    · exact absurd h7 hA
    · exact ⟨f1, hf1, e1, L.h1, hf1t, L.t1, hf1b, by rw [hf1b]; exact b1⟩
    · exact absurd hAcp hA
    · exact absurd rfl hxu

theorem exc4_of_exc3 {R : Finset V} (h : Cub Adj D U R) {t p : V} {e1 e2 : ι}
    (L : D.Leaf Adj U t p e1 e2) (h3 : Exc3 Adj (D.merge e1 e2 p) (U.erase t)) :
    Exc4 Adj D U := by
  have hM : (D.merge e1 e2 p).blk e1 = D.blk e1 := L.blk_iff.2 (Or.inl rfl)
  have m1 := h3.le e1 L.e1_mem
  rw [hM] at m1
  have m2 := h.two_blk L
  have m3 := L.bs_merged
  have m4 := h.two_le_bs L.h1
  have m5 := h.two_le_bs L.h2
  have hM3 : (D.merge e1 e2 p).bs ((D.merge e1 e2 p).blk e1) = 3 := by rw [hM]; omega
  have hall := h3.all e1 L.e1_mem hM3
  rw [hM] at hall
  have key : ∀ u ∈ U, u ≠ t → u ≠ p →
      ∃ e ∈ D.E, ∃ e' ∈ D.E, D.tr e = t ∧ D.tr e' = u ∧ D.blk e = D.blk e' := by
    intro u hu hut hup
    obtain ⟨e', h4, h5, h6⟩ := hall u (mem_erase.2 ⟨hut, hu⟩)
    have h7 : e' ≠ e1 := by rintro rfl; exact hup (h6.symm.trans L.tr_e1)
    rw [L.tr_ne h7] at h6
    rcases L.blk_iff.1 h5 with h8 | h8
    · exact ⟨e1, L.h1, e', (L.mem_E.1 h4).2, L.t1, h6, h8.symm⟩
    · exact ⟨e2, L.h2, e', (L.mem_E.1 h4).2, L.t2, h6, h8.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · have := card_erase_add_one L.ht
    rw [h3.card] at this
    exact this.symm
  · intro e he
    by_cases hb1 : D.blk e = D.blk e1
    · rw [hb1]; omega
    by_cases hb2 : D.blk e = D.blk e2
    · rw [hb2]; omega
    have he' : e ∈ (D.merge e1 e2 p).E := L.mem_E.2 ⟨by rintro rfl; exact hb2 rfl, he⟩
    have h4 : (D.merge e1 e2 p).blk e = D.blk e := (L.blk_other hb1).2 ⟨rfl, hb2⟩
    have h5 := h3.le e he'
    have h6 := h3.one e he' e1 L.e1_mem
    rw [hM3] at h6
    rw [h4, L.bs_other hb1 hb2] at h5 h6
    have h7 := h.two_le_bs he
    by_contra h8
    exact hb1 ((h6 (by omega) rfl).trans hM)
  · intro x hx u hu hxu hA
    by_cases hxt : x = t
    · subst hxt
      exact key u hu hxu.symm (by rintro rfl; exact hA L.adj)
    by_cases hut : u = t
    · subst hut
      obtain ⟨e, he, e', he', h4, h5, h6⟩ := key x hx hxu
        (by rintro rfl; exact hA (h.symm _ _ L.adj))
      exact ⟨e', he', e, he, h5, h4, h6.symm⟩
    obtain ⟨e, he, e', he', h4, h5, h6, h7⟩ :=
      h3.pair x (mem_erase.2 ⟨hxt, hx⟩) u (mem_erase.2 ⟨hut, hu⟩) hxu hA
    have hb : (D.merge e1 e2 p).blk e ≠ D.blk e1 := by
      intro hb
      rw [hb, ← hM, hM3] at h7
      omega
    have n1 : e ≠ e1 := by rintro rfl; exact hb hM
    have n2 : e' ≠ e1 := by rintro rfl; exact hb (h6.trans hM)
    rw [L.tr_ne n1] at h4
    rw [L.tr_ne n2] at h5
    refine ⟨e, (L.mem_E.1 he).2, e', (L.mem_E.1 he').2, h4, h5, ?_⟩
    rw [((L.blk_other hb).1 rfl).1, ((L.blk_other hb).1 h6.symm).1]

/-- Lemma 5 for all systems, by induction. -/
theorem five_aux {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    ∀ (D : Occ V ι β) (U : Finset V), U.card = n → U.Nonempty → Cub Adj D U ∅ →
      (∃ phi, D.Sol Adj U ∅ a b phi) ∨ Exc3 Adj D U ∨ Exc4 Adj D U := by
  induction n with
  | zero => intro D U h1 h2; exact absurd h1 (card_pos.2 h2).ne'
  | succ n ih =>
    intro D U h1 h2 h
    obtain ⟨t, p, e1, e2, h3, L⟩ := h.exists_leaf (by
      rw [subset_empty]; exact h2.ne_empty)
    rcases h.merge_cases hab ha hb L h3 with h4 | h4 | ⟨_, h4⟩
    · have h5 := card_erase_add_one L.ht
      rcases ih _ _ (by omega) ⟨p, mem_erase.2 ⟨L.hpt, L.hp⟩⟩ h4 with ⟨phi, h6⟩ | h6 | h6
      · obtain ⟨c, h7⟩ := L.sol h.symm h3 h6
        exact Or.inl ⟨_, h7⟩
      · exact Or.inr (Or.inr (h.exc4_of_exc3 L h6))
      · have h7 := h6.two e1 L.e1_mem
        rw [L.blk_iff.2 (Or.inl rfl)] at h7
        have := h.two_blk L
        omega
    · exact Or.inl h4
    · obtain ⟨c, f1, f2, g, k1, k2, k3, k4, _, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := h4
      rcases k13 with k13 | k13
      · exact Or.inr (Or.inl (h.exc3_of_path L.swap k1 k2 k3 k4 k6 k5 k7 k9 k8 k10 k12 k11 k13
          (fun e he => by have := k14 e he; tauto)))
      · exact Or.inr (Or.inl (h.exc3_of_path L k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14))

/-- **Lemma 5.** Blocks of even size: a solution or K4. -/
theorem five {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) (h : Cub Adj D U ∅)
    (hne : U.Nonempty) (hev : ∀ e ∈ D.E, Even (D.bs (D.blk e))) :
    (∃ phi, D.Sol Adj U ∅ a b phi) ∨ Exc4 Adj D U := by
  rcases five_aux hab ha hb _ D U rfl hne h with h1 | h1 | h1
  · exact Or.inl h1
  · obtain ⟨e, he, h2⟩ := h1.odd
    have := hev e he
    rw [h2] at this
    exact absurd this (by decide)
  · exact Or.inr h1

/-- In the exceptional case every entry has one partner, on a track which does not cross. -/
theorem exc4_partner (h : Cub Adj D U ∅) (h4 : Exc4 Adj D U) {e : ι} (he : e ∈ D.E) :
    ∃ e' ∈ D.E, D.blk e' = D.blk e ∧ D.tr e' ≠ D.tr e ∧ ¬ Adj (D.tr e) (D.tr e') ∧
      ∀ x ∈ D.E, D.blk x = D.blk e → x = e ∨ x = e' := by
  have hpart : ∀ e ∈ D.E, ∀ e' ∈ D.E, e ≠ e' → D.blk e = D.blk e' →
      ∀ x ∈ D.E, D.blk x = D.blk e → x = e ∨ x = e' := by
    intro e he e' he' hne hb x hx hxb
    have h1 : ({e, e'} : Finset ι) = D.E.filter fun x => D.blk x = D.blk e := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact mem_filter.2 ⟨he, rfl⟩
        · rw [mem_singleton.1 hy]; exact mem_filter.2 ⟨he', hb.symm⟩
      · rw [card_pair hne]; exact (h4.two e he).le
    have h2 : x ∈ ({e, e'} : Finset ι) := by rw [h1]; exact mem_filter.2 ⟨hx, hxb⟩
    simpa using h2
  set t := D.tr e with ht
  have htU : t ∈ U := h.tr_mem e he
  -- the tracks which do not cross `t`
  let N := U.filter fun u => t ≠ u ∧ ¬ Adj t u
  have h5 : ∀ u ∈ N, ∃ x ∈ D.E, ∃ x' ∈ D.E, D.tr x = t ∧ D.tr x' = u ∧ D.blk x = D.blk x' :=
    fun u hu => h4.pair t htU u (mem_filter.1 hu).1 (mem_filter.1 hu).2.1 (mem_filter.1 hu).2.2
  have : Nonempty ι := ⟨e⟩
  choose! f hf f' hf' h6 h7 h8 using h5
  have h9 : N.card = (D.ends t).card := by
    have h10 := h.tot t htU (notMem_empty _)
    have h11 : N.card + (U.filter (Adj t)).card + 1 = 4 := by
      rw [← h4.card, ← card_erase_add_one htU, ← card_union_of_disjoint]
      · congr 2
        ext u
        simp only [N, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
          · exact ⟨h2.symm, h1⟩
          · exact ⟨by rintro rfl; exact h.irrefl _ h2, h1⟩
        · rintro ⟨h1, h2⟩
          by_cases h3 : Adj t u
          · exact Or.inr ⟨h2, h3⟩
          · exact Or.inl ⟨h2, h1.symm, h3⟩
      · rw [Finset.disjoint_left]
        intro u h1 h2
        exact (mem_filter.1 h1).2.2 (mem_filter.1 h2).2
    omega
  have hne : ∀ u ∈ N, f u ≠ f' u := by
    intro u hu h1
    have := h7 u hu
    rw [← h1, h6 u hu] at this
    exact (mem_filter.1 hu).2.1 this
  have h12 : Set.InjOn f (↑N : Set V) := by
    intro u hu v hv huv
    have h1 := hpart (f u) (hf u hu) (f' u) (hf' u hu) (hne u hu) (h8 u hu) (f' v) (hf' v hv)
      (by rw [huv]; exact (h8 v hv).symm)
    rcases h1 with h1 | h1
    · exact absurd (h1.trans huv).symm (hne v hv)
    · rw [← h7 u hu, ← h7 v hv, h1]
  have h13 : N.image f = D.ends t := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      exact D.mem_ends.2 ⟨hf u hu, h6 u hu⟩
    · rw [card_image_of_injOn h12, h9]
  have h14 : e ∈ N.image f := by rw [h13]; exact D.mem_ends.2 ⟨he, rfl⟩
  obtain ⟨u, hu, h15⟩ := mem_image.1 h14
  refine ⟨f' u, hf' u hu, ?_, ?_, ?_, ?_⟩
  · rw [← h8 u hu, h15]
  · rw [h7 u hu]; exact (mem_filter.1 hu).2.1.symm
  · rw [h7 u hu]; exact (mem_filter.1 hu).2.2
  · exact hpart e he (f' u) (hf' u hu) (h15 ▸ hne u hu) (h15 ▸ h8 u hu)

/-- Two entries of one track with partners on one track are equal. -/
theorem exc4_unique (h : Cub Adj D U ∅) (h4 : Exc4 Adj D U) {e f e' f' : ι} (he : e ∈ D.E)
    (hf : f ∈ D.E) (he' : e' ∈ D.E) (hf' : f' ∈ D.E) (h1 : D.tr e = D.tr f)
    (h2 : D.tr e' = D.tr f') (h3 : D.tr e ≠ D.tr e') (h5 : D.blk e = D.blk e')
    (h6 : D.blk f = D.blk f') : e = f := by
  by_contra hne
  -- the three other nodes: `tr e'`, and all neighbours; count the partners of the entries of `t`
  set t := D.tr e with ht
  have htU : t ∈ U := h.tr_mem e he
  have hp := fun x (hx : x ∈ D.E) => h.exc4_partner h4 hx
  have : Nonempty ι := ⟨e⟩
  choose! q hq q1 q2 q3 q4 using hp
  let N := U.filter fun u => t ≠ u ∧ ¬ Adj t u
  have hqe : q e = e' := by
    rcases q4 e he e' he' h5.symm with h7 | h7
    · rw [h7] at h3; exact absurd rfl h3
    · exact h7.symm
  have hqf : q f = f' := by
    rcases q4 f hf f' hf' h6.symm with h7 | h7
    · rw [h7, ← h1] at h2; exact absurd h2.symm h3
    · exact h7.symm
  -- `ends t -> N`, `x -> tr (q x)` is onto
  have h7 : N ⊆ ((D.ends t).erase f).image fun x => D.tr (q x) := by
    intro u hu
    obtain ⟨hu1, hu2, hu3⟩ := mem_filter.1 hu
    obtain ⟨x, hx, x', hx', h8, h9, h10⟩ := h4.pair t htU u hu1 hu2 hu3
    have h11 : q x = x' := by
      rcases q4 x hx x' hx' h10.symm with h12 | h12
      · rw [h12, h8] at h9; exact absurd h9 hu2
      · exact h12.symm
    by_cases hxf : x = f
    · refine mem_image.2 ⟨e, mem_erase.2 ⟨hne, D.mem_ends.2 ⟨he, rfl⟩⟩, ?_⟩
      show D.tr (q e) = u
      rw [hqe, h2, ← h9, ← h11, hxf, hqf]
    · refine mem_image.2 ⟨x, mem_erase.2 ⟨hxf, D.mem_ends.2 ⟨hx, h8⟩⟩, ?_⟩
      show D.tr (q x) = u
      rw [h11, h9]
  have h8 := (card_le_card h7).trans card_image_le
  have h9 := card_erase_add_one (D.mem_ends.2 ⟨hf, h1.symm⟩ : f ∈ D.ends t)
  have h10 := h.tot t htU (notMem_empty _)
  have h11 : N.card + (U.filter (Adj t)).card + 1 = 4 := by
    rw [← h4.card, ← card_erase_add_one htU, ← card_union_of_disjoint]
    · congr 2
      ext u
      simp only [N, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
        · exact ⟨h2.symm, h1⟩
        · exact ⟨by rintro rfl; exact h.irrefl _ h2, h1⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : Adj t u
        · exact Or.inr ⟨h2, h3⟩
        · exact Or.inl ⟨h2, h1.symm, h3⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      exact (mem_filter.1 h1).2.2 (mem_filter.1 h2).2
  omega

end Cub
end Occ
end RightAngle
