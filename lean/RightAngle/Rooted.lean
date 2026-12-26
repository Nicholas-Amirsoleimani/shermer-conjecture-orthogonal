module

public import RightAngle.Merge

/-! # Rooted systems: a double solves everything, and what one merge can give
(section 4, proof of Lemma 5, (i) and (ii); section 6.5, (i) and (ii)) -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

/-- Condition (E) as a sum. -/
theorem even_of_sum {V : Type*} {R : Finset V} {a b : Col} {phi : V → Col}
    (h : ∀ r ∈ R, phi r = a ∨ phi r = b)
    (hs : ∑ r ∈ R, phi r + (R.card • b + (a + b)) ≠ 0) :
    Even (R.filter fun r => phi r = a).card := by
  have h1 : ∑ r ∈ R, phi r + R.card • b = (R.filter fun r => phi r = a).card • (a + b) := by
    rw [← Finset.sum_const, ← Finset.sum_add_distrib, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    split_ifs with h2
    · rw [h2]
    · rw [(h r hr).resolve_left h2, col_add_self]
  rw [← add_assoc, h1, col_nsmul] at hs
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  rw [ite_eq_left hc, col_add_self] at hs
  exact hs rfl

namespace Occ
variable {V ι β : Type*}

/-- A rooted system, doubles allowed. -/
structure Pre (Adj : V → V → Prop) (D : Occ V ι β) (U R : Finset V) : Prop where
  symm : ∀ t u, Adj t u → Adj u t
  irrefl : ∀ t, ¬ Adj t t
  tr_mem : ∀ e ∈ D.E, D.tr e ∈ U
  RU : R ⊆ U
  tot : ∀ t ∈ U, t ∉ R → (U.filter (Adj t)).card + (D.ends t).card = 3
  totR : ∀ t ∈ R, (U.filter (Adj t)).card + (D.ends t).card = 1
  conn : ∀ Z ⊆ U, Z.Nonempty → Z ≠ U → Disjoint Z R → ∃ t ∈ Z, ∃ u ∈ U, u ∉ Z ∧ Adj t u
  sparse : ∀ Z ⊆ U, Z.Nonempty →
    ∑ t ∈ Z, (Z.filter (Adj t)).card + 2 * (Z ∩ R).card ≤ 2 * Z.card
  sparse1 : R = ∅ → ∀ Z ⊆ U, Z.Nonempty → ∑ t ∈ Z, (Z.filter (Adj t)).card + 2 ≤ 2 * Z.card

/-- A rooted system: no doubles, blocks of size at least 2. -/
structure Cub (Adj : V → V → Prop) (D : Occ V ι β) (U R : Finset V) : Prop
    extends Pre Adj D U R where
  nodbl : ∀ e ∈ D.E, ∀ e' ∈ D.E, D.tr e = D.tr e' → D.blk e = D.blk e' → e = e'
  size : ∀ e ∈ D.E, ∃ e' ∈ D.E, e' ≠ e ∧ D.blk e' = D.blk e

variable {Adj : V → V → Prop} {D : Occ V ι β} {U R : Finset V}

theorem rel_double {e e' : ι} (he : e ∈ D.E) (he' : e' ∈ D.E) (hne : e ≠ e')
    (ht : D.tr e = D.tr e') (hb : D.blk e = D.blk e') (Z : Finset V) :
    (D.rel (fun _ => .sum) Z (D.tr e)).card + 2 ≤ (D.ends (D.tr e)).card := by
  have h1 : D.rel (fun _ => .sum) Z (D.tr e) ⊆
      (((D.ends (D.tr e)).erase e).erase e').image D.blk := by
    intro b hbr
    have h2 : D.tr e ∈ D.supp b := (D.mem_rel.1 hbr).1
    rw [D.mem_supp] at h2
    obtain ⟨x, hx, hxe, hxe'⟩ : ∃ x ∈ D.E.filter (fun x => D.tr x = D.tr e ∧ D.blk x = b),
        x ≠ e ∧ x ≠ e' := by
      by_contra hc
      push Not at hc
      by_cases hbe : D.blk e = b
      · have h3 : D.E.filter (fun x => D.tr x = D.tr e ∧ D.blk x = b) = {e, e'} := by
          ext x
          simp only [mem_insert, mem_singleton]
          constructor
          · intro hx
            by_contra h4
            push Not at h4
            exact h4.2 (hc x hx h4.1)
          · rintro (rfl | rfl)
            · exact mem_filter.2 ⟨he, rfl, hbe⟩
            · exact mem_filter.2 ⟨he', ht.symm, hb ▸ hbe⟩
        unfold cnt at h2
        rw [h3, card_pair hne] at h2
        exact absurd h2 (by decide)
      · obtain ⟨x, hx, hx1, hx2⟩ := D.cnt_pos.1 h2.pos
        have h3 : x ≠ e := by rintro rfl; exact hbe hx2
        have h4 := hc x (mem_filter.2 ⟨hx, hx1, hx2⟩) h3
        subst h4
        exact hbe (hb.trans hx2)
    rw [mem_filter] at hx
    exact mem_image.2 ⟨x, mem_erase.2 ⟨hxe', mem_erase.2 ⟨hxe, D.mem_ends.2 ⟨hx.1, hx.2.1⟩⟩⟩,
      hx.2.2⟩
  have h2 := (card_le_card h1).trans card_image_le
  have h3 : e ∈ D.ends (D.tr e) := D.mem_ends.2 ⟨he, rfl⟩
  have h4 : e' ∈ (D.ends (D.tr e)).erase e := mem_erase.2 ⟨hne.symm, D.mem_ends.2 ⟨he', ht.symm⟩⟩
  have h5 := card_erase_add_one h3
  have h6 := card_erase_add_one h4
  omega

namespace Pre
variable (h : Pre Adj D U R)
include h

/-- **A double solves the system** if every block has a non-empty support. -/
theorem solve {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) {e e' : ι} (he : e ∈ D.E)
    (he' : e' ∈ D.E) (hne : e ≠ e') (ht : D.tr e = D.tr e') (hbl : D.blk e = D.blk e')
    (hs : ∀ e ∈ D.E, (D.supp (D.blk e)).Nonempty) : ∃ phi, D.Sol Adj U R a b phi := by
  set κ : Col := R.card • b + (a + b) with hκ
  suffices H : ∀ Z ⊆ U, ∃ phi, D.GoodOn Adj (fun _ => .sum) Z phi ∧
      (∀ r ∈ R, r ∈ Z → phi r ≠ a + b) ∧ (R ⊆ Z → ∑ r ∈ R, phi r + κ ≠ 0) by
    obtain ⟨phi, h1, h2, h3⟩ := H U Subset.rfl
    have h4 : ∀ r ∈ R, phi r = a ∨ phi r = b := fun r hr =>
      col_two a b _ hab ha hb (h1.ne0 r (h.RU hr)) (h2 r hr (h.RU hr))
    exact ⟨phi, h1.ne0, h1.prop, fun e he =>
      h1.sum_ne rfl (hs e he) (supp_subset h.tr_mem _), h4, even_of_sum h4 (h3 h.RU)⟩
  intro Z
  induction Z using Finset.strongInduction with
  | H Z ih =>
  intro hZU
  by_cases hZ : Z.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hZ
    subst hZ
    refine ⟨0, D.goodOn_empty _ _ _, by simp, fun hR => ?_⟩
    rw [subset_empty] at hR
    simp only [hκ, hR, Finset.sum_empty, card_empty, zero_smul, zero_add]
    exact col_add_ne_zero.2 hab
  -- the extra colours which are forbidden for a root
  let X : (V → Col) → V → Finset Col := fun phi t =>
    if t ∈ R then (if R ⊆ Z then {a + b, ∑ r ∈ R.erase t, phi r + κ} else {a + b}) else ∅
  have hX : ∀ phi t, (X phi t).card ≤ if t ∈ R then (if R ⊆ Z then 2 else 1) else 0 := by
    intro phi t
    simp only [X]
    split_ifs
    · exact card_le_two
    · simp
    · simp
  have hle : ∀ t, (Z.filter (Adj t)).card ≤ (U.filter (Adj t)).card := fun t =>
    card_le_card (filter_subset_filter _ hZU)
  have hlt : ∀ t, ∀ u ∈ U, u ∉ Z → Adj t u → (Z.filter (Adj t)).card < (U.filter (Adj t)).card :=
    fun t u hu huZ htu => card_lt_card ((ssubset_iff_of_subset (filter_subset_filter _ hZU)).2
      ⟨u, mem_filter.2 ⟨hu, htu⟩, fun h => huZ (mem_filter.1 h).1⟩)
  have hrel := fun t => D.rel_card_le (fun _ => .sum) Z t
  obtain ⟨t, htZ, htk⟩ : ∃ t ∈ Z, (Z.filter (Adj t)).card +
      (D.rel (fun _ => .sum) Z t).card + (if t ∈ R then (if R ⊆ Z then 2 else 1) else 0) ≤ 2 := by
    by_cases hZeq : Z = U
    · have h1 := rel_double he he' hne ht hbl Z
      have h2 : D.tr e ∉ R := fun hR => by have := h.totR _ hR; omega
      have h3 := h.tot _ (h.tr_mem e he) h2
      refine ⟨D.tr e, hZeq ▸ h.tr_mem e he, ?_⟩
      rw [ite_eq_right h2, hZeq] at *
      omega
    by_cases hd : Disjoint Z R
    · obtain ⟨t, h1, u, h2, h3, h4⟩ := h.conn Z hZU hZ hZeq hd
      have h5 : t ∉ R := fun hR => (Finset.disjoint_left.1 hd) h1 hR
      have h6 := h.tot t (hZU h1) h5
      have h7 := hlt t u h2 h3 h4
      have h8 := hrel t
      exact ⟨t, h1, by rw [ite_eq_right h5]; omega⟩
    by_cases hRZ : R ⊆ Z
    · obtain ⟨u, h1, t, h2, h3, h4⟩ := h.conn (U \ Z) sdiff_subset
        (by rw [sdiff_nonempty]; exact fun h' => hZeq (Subset.antisymm hZU h'))
        (by
          intro h'
          obtain ⟨z, hz⟩ := hZ
          have : z ∈ U \ Z := by rw [h']; exact hZU hz
          exact (mem_sdiff.1 this).2 hz)
        (by
          rw [Finset.disjoint_left]
          intro x hx hxR
          exact (mem_sdiff.1 hx).2 (hRZ hxR))
      have h5 : t ∈ Z := by
        by_contra h5
        exact h3 (mem_sdiff.2 ⟨h2, h5⟩)
      have h6 := mem_sdiff.1 h1
      have h7 := hlt t u h6.1 h6.2 (h.symm _ _ h4)
      have h8 := hrel t
      refine ⟨t, h5, ?_⟩
      by_cases htR : t ∈ R
      · have := h.totR t htR
        rw [ite_eq_left htR, ite_eq_left hRZ]
        omega
      · have := h.tot t h2 htR
        rw [ite_eq_right htR]
        omega
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨t, h1, h2⟩ := hd
      have h3 := h.totR t h2
      have h4 := hle t
      have h5 := hrel t
      refine ⟨t, h1, ?_⟩
      rw [ite_eq_left h2, ite_eq_right hRZ]
      omega
  obtain ⟨phi, h1, h2, h3⟩ := ih (Z.erase t) (erase_ssubset htZ) ((erase_subset _ _).trans hZU)
  obtain ⟨c, h4, h5⟩ := D.step h.symm h.irrefl htZ (X phi t) h1
    ((Nat.add_le_add_left (hX phi t) _).trans htk)
  refine ⟨_, h5, ?_, ?_⟩
  · intro r hr hrZ
    by_cases hrt : r = t
    · subst hrt
      rw [Function.update_self]
      rintro rfl
      apply h4
      simp only [X, hr, ite_true]
      split_ifs <;> simp
    · rw [Function.update_of_ne hrt]
      exact h2 r hr (mem_erase.2 ⟨hrt, hrZ⟩)
  · intro hRZ
    by_cases htR : t ∈ R
    · have hsum : ∑ r ∈ R.erase t, Function.update phi t c r = ∑ r ∈ R.erase t, phi r :=
        Finset.sum_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)]
      rw [← Finset.add_sum_erase _ _ htR, Function.update_self, hsum, add_assoc, col_add_ne_zero]
      rintro rfl
      apply h4
      simp only [X, htR, hRZ, ite_true]
      simp
    · have hsum : ∑ r ∈ R, Function.update phi t c r = ∑ r ∈ R, phi r :=
        Finset.sum_congr rfl fun r hr => by
          rw [Function.update_of_ne]
          rintro rfl
          exact htR hr
      rw [hsum]
      exact h3 (subset_erase.2 ⟨hRZ, htR⟩)

/-- Merging keeps the system. -/
theorem merge {t p : V} {e1 e2 : ι} (L : D.Leaf Adj U t p e1 e2) (htR : t ∉ R) :
    Pre Adj (D.merge e1 e2 p) (U.erase t) R := by
  have hq : ∀ q ∈ U, q ≠ t → q ≠ p → ((U.erase t).filter (Adj q)).card +
      ((D.merge e1 e2 p).ends q).card = (U.filter (Adj q)).card + (D.ends q).card := by
    intro q hq hqt hqp
    congr 2
    · ext u
      simp only [mem_filter, mem_erase]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, h1⟩, h2⟩
        rintro rfl
        exact hqp (L.only q hq (h.symm _ _ h2))
    · ext e
      simp only [mem_ends, L.mem_E]
      by_cases he : e = e1
      · subst he
        simp [L.tr_e1, L.t1, hqt.symm, hqp.symm]
      · rw [L.tr_ne he]
        constructor
        · tauto
        · rintro ⟨h1, rfl⟩
          refine ⟨⟨?_, h1⟩, rfl⟩
          rintro rfl
          exact hqt L.t2
  have hp : ((U.erase t).filter (Adj p)).card + ((D.merge e1 e2 p).ends p).card =
      (U.filter (Adj p)).card + (D.ends p).card := by
    have h1 : (U.erase t).filter (Adj p) = (U.filter (Adj p)).erase t := by
      ext u
      simp only [mem_filter, mem_erase]
      tauto
    have h2 : (D.merge e1 e2 p).ends p = insert e1 (D.ends p) := by
      ext e
      simp only [mem_ends, L.mem_E, mem_insert]
      by_cases he : e = e1
      · subst he
        simp [L.tr_e1, L.h12, L.h1]
      · rw [L.tr_ne he]
        simp only [he, false_or]
        constructor
        · tauto
        · rintro ⟨h1, h2⟩
          refine ⟨⟨?_, h1⟩, h2⟩
          rintro rfl
          exact L.hpt (h2.symm.trans L.t2)
    have h3 := card_erase_add_one (mem_filter.2 ⟨L.ht, h.symm _ _ L.adj⟩ : t ∈ U.filter (Adj p))
    rw [h1, h2, card_insert_of_notMem]
    · omega
    · rw [mem_ends, L.t1]
      exact fun h => L.hpt h.2.symm
  have hRt : ∀ r ∈ R, r ≠ t := fun r hr h => htR (h ▸ hr)
  refine ⟨h.symm, h.irrefl, ?_, fun r hr => mem_erase.2 ⟨hRt r hr, h.RU hr⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [L.mem_E] at he
    by_cases h1 : e = e1
    · subst h1
      rw [L.tr_e1]
      exact mem_erase.2 ⟨L.hpt, L.hp⟩
    · rw [L.tr_ne h1]
      exact mem_erase.2 ⟨L.tr_ne_t he.2 h1 he.1, h.tr_mem e he.2⟩
  · intro q hqU hqR
    rw [mem_erase] at hqU
    by_cases hqp : q = p
    · subst hqp; rw [hp]; exact h.tot q hqU.2 hqR
    · rw [hq q hqU.2 hqU.1 hqp]; exact h.tot q hqU.2 hqR
  · intro q hqR
    by_cases hqp : q = p
    · subst hqp; rw [hp]; exact h.totR q hqR
    · rw [hq q (h.RU hqR) (hRt q hqR) hqp]; exact h.totR q hqR
  · intro Z hZ hne hZU hd
    by_cases hpZ : p ∈ Z
    · obtain ⟨x, hx, u, hu, huZ, hxu⟩ := h.conn (insert t Z)
        (insert_subset L.ht (hZ.trans (erase_subset _ _))) (insert_nonempty _ _)
        (by
          intro h1
          apply hZU
          rw [← h1, erase_insert]
          exact fun h2 => (mem_erase.1 (hZ h2)).1 rfl)
        (by rw [disjoint_insert_left]; exact ⟨htR, hd⟩)
      rw [mem_insert, not_or] at huZ
      rcases mem_insert.1 hx with rfl | hx
      · exact absurd (L.only u hu hxu ▸ hpZ) huZ.2
      · exact ⟨x, hx, u, mem_erase.2 ⟨huZ.1, hu⟩, huZ.2, hxu⟩
    · obtain ⟨x, hx, u, hu, huZ, hxu⟩ := h.conn Z (hZ.trans (erase_subset _ _)) hne
        (by rintro rfl; exact (mem_erase.1 (hZ L.ht)).1 rfl) hd
      refine ⟨x, hx, u, mem_erase.2 ⟨?_, hu⟩, huZ, hxu⟩
      rintro rfl
      exact hpZ (L.only x (mem_of_mem_erase (hZ hx)) (h.symm _ _ hxu) ▸ hx)
  · exact fun Z hZ hne => h.sparse Z (hZ.trans (erase_subset _ _)) hne
  · exact fun hR Z hZ hne => h.sparse1 hR Z (hZ.trans (erase_subset _ _)) hne

end Pre

namespace Cub
variable (h : Cub Adj D U R)
include h

theorem two_le_bs {e : ι} (he : e ∈ D.E) : 2 ≤ D.bs (D.blk e) := by
  obtain ⟨e', he', h1, h2⟩ := h.size e he
  calc 2 = ({e, e'} : Finset ι).card := (card_pair h1.symm).symm
    _ ≤ _ := by
      refine card_le_card ?_
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨he, rfl⟩
      · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨he', h2⟩

theorem cnt_le_one (b : β) (q : V) : D.cnt b q ≤ 1 := by
  unfold cnt
  rw [card_le_one]
  intro x hx y hy
  rw [mem_filter] at hx hy
  exact h.nodbl x hx.1 y hy.1 (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm)

theorem cnt_eq_one {e : ι} (he : e ∈ D.E) : D.cnt (D.blk e) (D.tr e) = 1 :=
  le_antisymm (h.cnt_le_one _ _) (D.cnt_pos.2 ⟨e, he, rfl, rfl⟩)

/-- `U` is not a single node (if that is no root). -/
theorem ne_singleton {t : V} (ht : t ∈ U) (htR : t ∉ R) : ({t} : Finset V) ≠ U := by
  intro hU
  have h1 := h.tot t ht htR
  have h2 : U.filter (Adj t) = ∅ := by
    rw [← hU, filter_eq_empty_iff]
    intro x hx
    rw [mem_singleton.1 hx]
    exact h.irrefl t
  rw [h2, card_empty, zero_add] at h1
  obtain ⟨e, he⟩ : (D.ends t).Nonempty := by rw [← card_pos]; omega
  rw [mem_ends] at he
  obtain ⟨e', he', h3, h4⟩ := h.size e he.1
  have h5 := h.tr_mem e' he'
  rw [← hU, mem_singleton] at h5
  exact h3 (h.nodbl e' he' e he.1 (h5.trans he.2.symm) h4)

/-- A node with at most one neighbour is a leaf with two entries. -/
theorem leaf_of {t : V} (ht : t ∈ U) (htR : t ∉ R) (hd : (U.filter (Adj t)).card ≤ 1) :
    ∃ p e1 e2, D.Leaf Adj U t p e1 e2 := by
  obtain ⟨x, hx, p, hp, h1, h2⟩ := h.conn {t} (singleton_subset_iff.2 ht) (singleton_nonempty t)
    (h.ne_singleton ht htR) (by rwa [disjoint_singleton_left])
  rw [mem_singleton] at hx h1
  subst hx
  have h3 := h.tot x ht htR
  have h4 : p ∈ U.filter (Adj x) := mem_filter.2 ⟨hp, h2⟩
  have h5 : 0 < (U.filter (Adj x)).card := card_pos.2 ⟨p, h4⟩
  obtain ⟨e1, e2, h6, h7⟩ := card_eq_two.1 (by omega : (D.ends x).card = 2)
  have h8 : e1 ∈ D.E ∧ D.tr e1 = x := D.mem_ends.1 (by rw [h7]; simp)
  have h9 : e2 ∈ D.E ∧ D.tr e2 = x := D.mem_ends.1 (by rw [h7]; simp)
  refine ⟨p, e1, e2, ht, hp, h1, h2, fun u hu hxu => ?_, h8.1, h9.1, h6, h8.2, h9.2, ?_, ?_⟩
  · exact card_le_one.1 hd u (mem_filter.2 ⟨hu, hxu⟩) p h4
  · intro e he hex
    have : e ∈ D.ends x := D.mem_ends.2 ⟨he, hex⟩
    rw [h7] at this
    simpa using this
  · intro h10
    exact h6 (h.nodbl e1 h8.1 e2 h9.1 (h8.2.trans h9.2.symm) h10)

/-- There is a leaf that is no root. -/
theorem exists_leaf (hUR : ¬ U ⊆ R) : ∃ t p e1 e2, t ∉ R ∧ D.Leaf Adj U t p e1 e2 := by
  suffices H : ∃ t ∈ U, t ∉ R ∧ (U.filter (Adj t)).card ≤ 1 by
    obtain ⟨t, h1, h2, h3⟩ := H
    obtain ⟨p, e1, e2, h4⟩ := h.leaf_of h1 h2 h3
    exact ⟨t, p, e1, e2, h2, h4⟩
  by_contra hc
  push Not at hc
  have hne : (U \ R).Nonempty := sdiff_nonempty.2 hUR
  have hU : U.Nonempty := hne.mono sdiff_subset
  have h1 : ∑ t ∈ U \ R, 2 ≤ ∑ t ∈ U \ R, (U.filter (Adj t)).card :=
    Finset.sum_le_sum fun t ht => hc t (mem_sdiff.1 ht).1 (mem_sdiff.1 ht).2
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 := Finset.sum_sdiff h.RU (f := fun t => (U.filter (Adj t)).card)
  have h3 := card_sdiff_add_card_eq_card h.RU
  by_cases hR : R = ∅
  · have h4 := h.sparse1 hR U Subset.rfl hU
    have h5 : R.card = 0 := by rw [hR]; rfl
    omega
  · have h4 := h.sparse U Subset.rfl hU
    rw [inter_eq_right.2 h.RU] at h4
    obtain ⟨x, hx, r, hr, h5, h6⟩ := h.conn (U \ R) sdiff_subset hne
      (by
        intro h5
        obtain ⟨r, hr⟩ := nonempty_of_ne_empty hR
        have : r ∈ U \ R := by rw [h5]; exact h.RU hr
        exact (mem_sdiff.1 this).2 hr) sdiff_disjoint
    have h7 : r ∈ R := by
      by_contra h7
      exact h5 (mem_sdiff.2 ⟨hr, h7⟩)
    have h8 : 0 < (U.filter (Adj r)).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨(mem_sdiff.1 hx).1, h.symm _ _ h6⟩⟩
    have h9 := Finset.single_le_sum (f := fun t => (U.filter (Adj t)).card)
      (fun _ _ => Nat.zero_le _) h7
    omega

theorem two_blk {t p : V} {e1 e2 : ι} (L : D.Leaf Adj U t p e1 e2) :
    3 ≤ (D.merge e1 e2 p).bs (D.blk e1) := by
  have h1 := L.bs_merged
  have h2 := h.two_le_bs L.h1
  have h3 := h.two_le_bs L.h2
  omega

/-- After a merge a block which is not the merged one has a non-empty support. -/
theorem supp_other {t p : V} {e1 e2 : ι} (L : D.Leaf Adj U t p e1 e2) {e : ι}
    (he : e ∈ (D.merge e1 e2 p).E) (hb : (D.merge e1 e2 p).blk e ≠ D.blk e1) :
    ((D.merge e1 e2 p).supp ((D.merge e1 e2 p).blk e)).Nonempty := by
  obtain ⟨h1, h2⟩ := (L.blk_other hb).1 rfl
  refine ⟨D.tr e, ?_⟩
  rw [mem_supp, L.cnt_other hb h2, ← h1, h.cnt_eq_one (L.mem_E.1 he).2]
  decide

theorem merge_cub {t p : V} {e1 e2 : ι} (L : D.Leaf Adj U t p e1 e2) (htR : t ∉ R)
    (hn : ∀ e ∈ (D.merge e1 e2 p).E, ∀ e' ∈ (D.merge e1 e2 p).E,
      (D.merge e1 e2 p).tr e = (D.merge e1 e2 p).tr e' →
      (D.merge e1 e2 p).blk e = (D.merge e1 e2 p).blk e' → e = e') :
    Cub Adj (D.merge e1 e2 p) (U.erase t) R := by
  refine ⟨h.toPre.merge L htR, hn, fun e he => ?_⟩
  by_cases hb : (D.merge e1 e2 p).blk e = D.blk e1
  · have h1 := h.two_blk L
    obtain ⟨e', h2, h3⟩ := exists_mem_ne (by unfold bs at h1; omega : 1 <
      ((D.merge e1 e2 p).E.filter fun e => (D.merge e1 e2 p).blk e = D.blk e1).card) e
    rw [mem_filter] at h2
    exact ⟨e', h2.1, h3, h2.2.trans hb.symm⟩
  · obtain ⟨h1, h2⟩ := (L.blk_other hb).1 rfl
    obtain ⟨e', h3, h4, h5⟩ := h.size e (L.mem_E.1 he).2
    refine ⟨e', L.mem_E.2 ⟨?_, h3⟩, h4, (L.blk_other hb).2 ⟨h5.trans h1, h2⟩⟩
    rintro rfl
    exact h2 (h1.symm.trans h5.symm)

/-- The exceptional path `t - p - c`, with two blocks: `t, c` in both, `p` in one. -/
def ExcPath (Adj : V → V → Prop) (D : Occ V ι β) (U : Finset V) (t p : V) (e1 e2 : ι) : Prop :=
  ∃ c f1 f2 g, c ≠ t ∧ c ≠ p ∧ U = {t, p, c} ∧ Adj c p ∧ ¬ Adj t c ∧
    f1 ∈ D.E ∧ f2 ∈ D.E ∧ g ∈ D.E ∧ D.tr f1 = c ∧ D.tr f2 = c ∧ D.tr g = p ∧
    D.blk f1 = D.blk e1 ∧ D.blk f2 = D.blk e2 ∧ (D.blk g = D.blk e1 ∨ D.blk g = D.blk e2) ∧
    ∀ e ∈ D.E, e = e1 ∨ e = e2 ∨ e = f1 ∨ e = f2 ∨ e = g

/-- Part (ii) of the proof of `merge_cases`: if the merged block has an empty support, then `U` is the
exceptional path, or there is a further leaf `c` with entries in the same two blocks, and `p` lies in the
support of the block merged at `c`. -/
theorem supp_empty_aux {t p : V} {e1 e2 : ι} (L : D.Leaf Adj U t p e1 e2) (htR : t ∉ R)
    (hM : ¬ ((D.merge e1 e2 p).supp (D.blk e1)).Nonempty) :
    (R = ∅ ∧ ExcPath Adj D U t p e1 e2) ∨
      ∃ c z f1 f2, c ≠ t ∧ c ∉ R ∧ D.Leaf Adj U c z f1 f2 ∧ D.blk f1 = D.blk e1 ∧ D.blk f2 = D.blk e2 ∧
        ((D.merge f1 f2 z).supp (D.blk f1)).Nonempty := by
  have hpar : ∀ q, q ≠ t → Even (D.cnt (D.blk e1) q + D.cnt (D.blk e2) q +
      if q = p then 1 else 0) := by
    intro q hq
    rw [← L.cnt_merged hq, ← Nat.not_odd_iff_even, ← mem_supp]
    exact fun hh => hM ⟨q, hh⟩
  have hp1 : D.cnt (D.blk e1) p + D.cnt (D.blk e2) p = 1 := by
    have h4 := hpar p L.hpt
    rw [ite_eq_left rfl] at h4
    have h5 := h.cnt_le_one (D.blk e1) p
    have h6 := h.cnt_le_one (D.blk e2) p
    obtain ⟨k, hk⟩ := h4
    omega
  have hc12 : ∀ q, q ≠ t → q ≠ p → D.cnt (D.blk e1) q = D.cnt (D.blk e2) q := by
    intro q hq hqp
    have h4 := hpar q hq
    rw [ite_eq_right hqp] at h4
    have h5 := h.cnt_le_one (D.blk e1) q
    have h6 := h.cnt_le_one (D.blk e2) q
    obtain ⟨k, hk⟩ := h4
    omega
  -- a further node `c` in both blocks
  obtain ⟨c, hct, hcp, hc⟩ : ∃ c, c ≠ t ∧ c ≠ p ∧ 0 < D.cnt (D.blk e1) c := by
    rcases (by omega : D.cnt (D.blk e1) p = 0 ∨ D.cnt (D.blk e2) p = 0) with h4 | h4
    · obtain ⟨x, h5, h6, h7⟩ := h.size e1 L.h1
      have h8 : D.tr x ≠ p := by
        intro h8
        have := D.cnt_pos.2 ⟨x, h5, h8, h7⟩
        omega
      refine ⟨D.tr x, L.tr_ne_t h5 h6 ?_, h8, D.cnt_pos.2 ⟨x, h5, rfl, h7⟩⟩
      rintro rfl
      exact L.blk h7.symm
    · obtain ⟨x, h5, h6, h7⟩ := h.size e2 L.h2
      have h8 : D.tr x ≠ p := by
        intro h8
        have := D.cnt_pos.2 ⟨x, h5, h8, h7⟩
        omega
      have h9 : D.tr x ≠ t := by
        refine L.tr_ne_t h5 ?_ h6
        rintro rfl
        exact L.blk h7
      refine ⟨D.tr x, h9, h8, ?_⟩
      rw [hc12 _ h9 h8]
      exact D.cnt_pos.2 ⟨x, h5, rfl, h7⟩
  obtain ⟨f1, hf1, hf1t, hf1b⟩ := D.cnt_pos.1 hc
  obtain ⟨f2, hf2, hf2t, hf2b⟩ := D.cnt_pos.1 (hc12 c hct hcp ▸ hc)
  have hf12 : f1 ≠ f2 := by rintro rfl; exact L.blk (hf1b.symm.trans hf2b)
  have hcU : c ∈ U := hf1t ▸ h.tr_mem f1 hf1
  have hc2 : 2 ≤ (D.ends c).card := by
    rw [← card_pair hf12]
    refine card_le_card ?_
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact D.mem_ends.2 ⟨hf1, hf1t⟩
    · rw [mem_singleton.1 hx]; exact D.mem_ends.2 ⟨hf2, hf2t⟩
  have hcR : c ∉ R := fun hR => by have := h.totR c hR; omega
  have hctot := h.tot c hcU hcR
  obtain ⟨z, g1, g2, L'⟩ := h.leaf_of hcU hcR (by omega)
  have hLc : D.Leaf Adj U c z f1 f2 := by
    refine ⟨L'.ht, L'.hp, L'.hpt, L'.adj, L'.only, hf1, hf2, hf12, hf1t, hf2t, ?_, ?_⟩
    · intro x hx hxc
      have h4 := L'.ends x hx hxc
      have h5 := L'.ends f1 hf1 hf1t
      have h6 := L'.ends f2 hf2 hf2t
      rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;> tauto
    · rw [hf1b, hf2b]; exact L.blk
  by_cases hzp : z = p
  · -- `U` is the path
    left
    subst hzp
    obtain ⟨g, hg, hgt, hgb⟩ : ∃ g ∈ D.E, D.tr g = z ∧ (D.blk g = D.blk e1 ∨ D.blk g = D.blk e2) := by
      rcases (by omega : 0 < D.cnt (D.blk e1) z ∨ 0 < D.cnt (D.blk e2) z) with h4 | h4
      · obtain ⟨g, h5, h6, h7⟩ := D.cnt_pos.1 h4
        exact ⟨g, h5, h6, Or.inl h7⟩
      · obtain ⟨g, h5, h6, h7⟩ := D.cnt_pos.1 h4
        exact ⟨g, h5, h6, Or.inr h7⟩
    have hz2 : {t, c} ⊆ U.filter (Adj z) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨L.ht, h.symm _ _ L.adj⟩
      · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨hcU, h.symm _ _ hLc.adj⟩
    have hz3 : 2 ≤ (U.filter (Adj z)).card := by
      rw [← card_pair hct.symm]; exact card_le_card hz2
    have hz4 : 1 ≤ (D.ends z).card := card_pos.2 ⟨g, D.mem_ends.2 ⟨hg, hgt⟩⟩
    have hzR : z ∉ R := fun hR => by have := h.totR z hR; omega
    have hz5 := h.tot z L.hp hzR
    have hz6 : U.filter (Adj z) = {t, c} :=
      (eq_of_subset_of_card_le hz2 (by rw [card_pair hct.symm]; omega)).symm
    have hz7 : D.ends z = {g} := by
      refine (eq_of_subset_of_card_le ?_ (by rw [card_singleton]; omega)).symm
      rw [singleton_subset_iff]
      exact D.mem_ends.2 ⟨hg, hgt⟩
    have hU : ({t, z, c} : Finset V) = U := by
      by_contra hU
      obtain ⟨x, hx, u, hu, h4, h5⟩ := h.conn {t, z, c} (by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact L.ht
          · exact L.hp
          · exact hcU) (insert_nonempty _ _) hU (by
          simp only [disjoint_insert_left, disjoint_singleton_left]
          exact ⟨htR, hzR, hcR⟩)
      simp only [mem_insert, mem_singleton, not_or] at hx h4
      rcases hx with rfl | rfl | rfl
      · exact h4.2.1 (L.only u hu h5)
      · have : u ∈ U.filter (Adj x) := mem_filter.2 ⟨hu, h5⟩
        rw [hz6] at this
        simp only [mem_insert, mem_singleton] at this
        tauto
      · exact h4.2.1 (hLc.only u hu h5)
    refine ⟨?_, c, f1, f2, g, hct, hcp, hU.symm, hLc.adj, ?_, hf1, hf2, hg, hf1t, hf2t, hgt,
      hf1b, hf2b, hgb, ?_⟩
    · rw [eq_empty_iff_forall_notMem]
      intro r hr
      have := h.RU hr
      rw [← hU] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact htR hr
      · exact hzR hr
      · exact hcR hr
    · exact fun h4 => hcp (L.only c hcU h4)
    · intro x hx
      have := h.tr_mem x hx
      rw [← hU] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h4 | h4 | h4
      · have := L.ends x hx h4; tauto
      · have : x ∈ D.ends z := D.mem_ends.2 ⟨hx, h4⟩
        rw [hz7, mem_singleton] at this
        tauto
      · have := hLc.ends x hx h4; tauto
  · -- `p` is in the support of the block merged at `c`
    right
    refine ⟨c, z, f1, f2, hct, hcR, hLc, hf1b, hf2b, p, ?_⟩
    rw [mem_supp, hLc.cnt_merged hcp.symm, hf1b, hf2b, ite_eq_right (Ne.symm hzp), hp1]
    decide

/-- If the block merged at a leaf has an empty support, then `U` is the exceptional path, or merging at
another leaf gives a block with a non-empty support. -/
theorem supp_empty {t p : V} {e1 e2 : ι} (L : D.Leaf Adj U t p e1 e2) (htR : t ∉ R)
    (hM : ¬ ((D.merge e1 e2 p).supp (D.blk e1)).Nonempty) :
    (R = ∅ ∧ ExcPath Adj D U t p e1 e2) ∨
      ∃ c z f1 f2, c ∉ R ∧ D.Leaf Adj U c z f1 f2 ∧ ((D.merge f1 f2 z).supp (D.blk f1)).Nonempty :=
  (h.supp_empty_aux L htR hM).imp_right fun ⟨c, z, f1, f2, _, h1, h2, _, _, h3⟩ =>
    ⟨c, z, f1, f2, h1, h2, h3⟩

/-- **What one merge can give.** -/
theorem merge_cases {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) {t p : V} {e1 e2 : ι}
    (L : D.Leaf Adj U t p e1 e2) (htR : t ∉ R) :
    Cub Adj (D.merge e1 e2 p) (U.erase t) R ∨ (∃ phi, D.Sol Adj U R a b phi) ∨
      (R = ∅ ∧ ExcPath Adj D U t p e1 e2) := by
  by_cases hn : ∀ e ∈ (D.merge e1 e2 p).E, ∀ e' ∈ (D.merge e1 e2 p).E,
      (D.merge e1 e2 p).tr e = (D.merge e1 e2 p).tr e' →
      (D.merge e1 e2 p).blk e = (D.merge e1 e2 p).blk e' → e = e'
  · exact Or.inl (h.merge_cub L htR hn)
  right
  push Not at hn
  obtain ⟨e, he, e', he', h1, h2, h3⟩ := hn
  by_cases hM : ((D.merge e1 e2 p).supp (D.blk e1)).Nonempty
  · -- (i)
    left
    obtain ⟨phi, h4⟩ := (h.toPre.merge L htR).solve hab ha hb he he' h3 h1 h2 (fun x hx => by
      by_cases hx1 : (D.merge e1 e2 p).blk x = D.blk e1
      · rw [hx1]; exact hM
      · exact h.supp_other L hx hx1)
    obtain ⟨c, h5⟩ := L.sol h.symm htR h4
    exact ⟨_, h5⟩
  -- (ii)
  rcases h.supp_empty_aux L htR hM with h4 | ⟨c, z, f1, f2, hct, hcR, hLc, hf1b, hf2b, hs⟩
  · exact Or.inr h4
  · -- merge `c` instead of `t`
    left
    have hf1t : D.tr f1 = c := hLc.t1
    have hf2t : D.tr f2 = c := hLc.t2
    have m1 : e1 ∈ (D.merge f1 f2 z).E :=
      hLc.mem_E.2 ⟨by rintro rfl; exact hct (hf2t.symm.trans L.t1), L.h1⟩
    have m2 : e2 ∈ (D.merge f1 f2 z).E :=
      hLc.mem_E.2 ⟨by rintro rfl; exact hct (hf2t.symm.trans L.t2), L.h2⟩
    have n1 : e1 ≠ f1 := by rintro rfl; exact hct (hf1t.symm.trans L.t1)
    have n2 : e2 ≠ f1 := by rintro rfl; exact hct (hf1t.symm.trans L.t2)
    obtain ⟨phi, h4⟩ := (h.toPre.merge hLc hcR).solve hab ha hb m1 m2 L.h12
      (by rw [hLc.tr_ne n1, hLc.tr_ne n2, L.t1, L.t2])
      (by rw [hLc.blk_iff.2 (Or.inl hf1b.symm), hLc.blk_iff.2 (Or.inr hf2b.symm)]) (fun x hx => by
        by_cases hx1 : (D.merge f1 f2 z).blk x = D.blk f1
        · rw [hx1]; exact hs
        · exact h.supp_other hLc hx hx1)
    obtain ⟨c', h5⟩ := hLc.sol h.symm hcR h4
    exact ⟨_, h5⟩

end Cub
end Occ
end RightAngle
