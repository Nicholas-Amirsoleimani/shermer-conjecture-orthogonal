module

public import RightAngle.LemmaFive

/-! # What a stuck set looks like (section 5) -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

theorem even_sum_iff {α : Type*} (s : Finset α) (f : α → ℕ) :
    Even (∑ i ∈ s, f i) ↔ Even (s.filter fun i => Odd (f i)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp [ha]), Nat.even_add, ih, Nat.even_add_one]
      have := Nat.not_even_iff_odd.2 h
      tauto
    · rw [Nat.not_odd_iff_even] at h
      rw [Nat.even_add, ih]
      tauto

namespace Occ
variable {V ι β : Type*} (D : Occ V ι β)

/-- The entries on the tracks of `Z`. -/
def sub (Z : Finset V) : Occ V ι β := ⟨D.E.filter fun e => D.tr e ∈ Z, D.tr, D.blk⟩

/-- Every entry of a track of `Z` lies in a block whose support contains the track and is
contained in `Z`. -/
def Sat (Z : Finset V) : Prop :=
  ∀ e ∈ D.E, D.tr e ∈ Z → D.tr e ∈ D.supp (D.blk e) ∧ D.supp (D.blk e) ⊆ Z

variable {D}

theorem mem_sub {Z : Finset V} {e : ι} : e ∈ (D.sub Z).E ↔ e ∈ D.E ∧ D.tr e ∈ Z := mem_filter

theorem sub_ends {Z : Finset V} {t : V} (ht : t ∈ Z) : (D.sub Z).ends t = D.ends t := by
  ext e
  rw [mem_ends, mem_ends, mem_sub]
  show (e ∈ D.E ∧ D.tr e ∈ Z) ∧ D.tr e = t ↔ _
  constructor
  · tauto
  · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, ht⟩, rfl⟩

theorem sub_cnt {Z : Finset V} {t : V} (ht : t ∈ Z) (b : β) : (D.sub Z).cnt b t = D.cnt b t := by
  unfold cnt
  congr 1
  ext e
  simp only [mem_filter, mem_sub]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by rw [h2]; exact ht⟩, h2, h3⟩

theorem supp_sub {Z : Finset V} {b : β} (hb : D.supp b ⊆ Z) : (D.sub Z).supp b = D.supp b := by
  ext t
  constructor
  · intro ht
    obtain ⟨e, he, h1, _⟩ := (D.sub Z).exists_of_mem_supp ht
    have h2 : t ∈ Z := h1 ▸ (mem_sub.1 he).2
    rw [mem_supp, sub_cnt h2] at ht
    exact D.mem_supp.2 ht
  · intro ht
    rw [mem_supp, sub_cnt (hb ht)]
    exact D.mem_supp.1 ht

theorem supp_even {b : β} (h : Even (D.bs b)) : Even (D.supp b).card := by
  have h1 : D.bs b = ∑ t ∈ D.E.image D.tr, D.cnt b t := by
    unfold bs
    rw [card_eq_sum_card_fiberwise (f := D.tr) (t := D.E.image D.tr)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      unfold cnt
      rw [filter_filter]
      congr 1
      ext e
      simp only [mem_filter]
      tauto
    · intro e he
      exact mem_image_of_mem _ (mem_filter.1 he).1
  rw [h1, even_sum_iff] at h
  exact h

theorem cnt_one_of_supp (h2 : ∀ t, (D.ends t).card ≤ 2) {b : β} {t : V} (ht : t ∈ D.supp b) :
    D.cnt b t = 1 := by
  have h3 := cnt_le b (h2 t)
  have h4 := D.mem_supp.1 ht
  obtain ⟨k, hk⟩ := h4
  omega

theorem eq_of_supp (h2 : ∀ t, (D.ends t).card ≤ 2) {e e' : ι} (he : e ∈ D.E) (he' : e' ∈ D.E)
    (ht : D.tr e = D.tr e') (hb : D.blk e = D.blk e') (hs : D.tr e ∈ D.supp (D.blk e)) :
    e = e' := by
  have h3 := cnt_one_of_supp h2 hs
  unfold cnt at h3
  exact card_le_one.1 h3.le e (mem_filter.2 ⟨he, rfl, rfl⟩) e' (mem_filter.2 ⟨he', ht.symm, hb.symm⟩)

section Sat
variable {Z : Finset V} (h : D.Sat Z) (h2 : ∀ t, (D.ends t).card ≤ 2)
include h h2

theorem Sat.image {b : β} (hb : D.supp b ⊆ Z) :
    ((D.sub Z).E.filter fun e => D.blk e = b).image D.tr = D.supp b := by
  ext t
  simp only [mem_image, mem_filter, mem_sub]
  constructor
  · rintro ⟨e, ⟨⟨h3, h4⟩, rfl⟩, rfl⟩
    exact (h e h3 h4).1
  · intro ht
    obtain ⟨e, he, rfl, rfl⟩ := D.exists_of_mem_supp ht
    exact ⟨e, ⟨⟨he, hb ht⟩, rfl⟩, rfl⟩

theorem Sat.injOn (b : β) :
    Set.InjOn D.tr (↑((D.sub Z).E.filter fun e => D.blk e = b) : Set ι) := by
  intro e he e' he' ht
  simp only [mem_coe, mem_filter, mem_sub] at he he'
  exact eq_of_supp h2 he.1.1 he'.1.1 ht (he.2.trans he'.2.symm) (h e he.1.1 he.1.2).1

theorem Sat.S_eq (phi : V → Col) {b : β} (hb : D.supp b ⊆ Z) :
    (D.sub Z).S phi b = ∑ t ∈ D.supp b, phi t := by
  rw [← h.image h2 hb, Finset.sum_image (h.injOn h2 b)]
  rfl

theorem Sat.bs_eq {b : β} (hb : D.supp b ⊆ Z) : (D.sub Z).bs b = (D.supp b).card := by
  rw [← h.image h2 hb, card_image_of_injOn (h.injOn h2 b)]
  rfl

theorem Sat.even (hev : ∀ b, Even (D.bs b)) {e : ι} (he : e ∈ (D.sub Z).E) :
    Even ((D.sub Z).bs (D.blk e)) := by
  rw [mem_sub] at he
  rw [h.bs_eq h2 (h e he.1 he.2).2]
  exact supp_even (hev _)

theorem Sat.nodbl : ∀ e ∈ (D.sub Z).E, ∀ e' ∈ (D.sub Z).E, (D.sub Z).tr e = (D.sub Z).tr e' →
    (D.sub Z).blk e = (D.sub Z).blk e' → e = e' := by
  intro e he e' he' ht hb
  rw [mem_sub] at he he'
  exact eq_of_supp h2 he.1 he'.1 ht hb (h e he.1 he.2).1

theorem Sat.size (hev : ∀ b, Even (D.bs b)) : ∀ e ∈ (D.sub Z).E, ∃ e' ∈ (D.sub Z).E,
    e' ≠ e ∧ (D.sub Z).blk e' = (D.sub Z).blk e := by
  intro e he
  have h3 : Even ((D.sub Z).E.filter fun x => D.blk x = D.blk e).card := h.even h2 hev he
  have h4 : 0 < ((D.sub Z).E.filter fun x => D.blk x = D.blk e).card :=
    card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
  obtain ⟨k, hk⟩ := h3
  obtain ⟨e', h5, h6⟩ := exists_mem_ne (by omega :
    1 < ((D.sub Z).E.filter fun x => D.blk x = D.blk e).card) e
  rw [mem_filter] at h5
  exact ⟨e', h5.1, h6, h5.2⟩

/-- No track of a saturated set lies twice in a block. -/
theorem Sat.dbl_empty (b : β) : D.dbl b ∩ Z = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_inter] at ht
  obtain ⟨e, he, rfl, rfl⟩ := D.exists_of_mem_dbl ht.1
  have h3 := cnt_one_of_supp h2 (h e he ht.2).1
  rw [D.mem_dbl.1 ht.1] at h3
  omega

/-- A solution of the system on a saturated set `Z` is good for `Z`, with the first choice of what is
asked of the blocks. -/
theorem Sat.good_of_sol {Adj : V → V → Prop} {R : Finset V} {a b : Col} {phi : V → Col}
    (hs : (D.sub Z).Sol Adj Z R a b phi) : D.GoodOn Adj D.kind0 Z phi := by
  refine ⟨hs.ne0, hs.prop, fun b => ?_⟩
  unfold Occ.kind0
  split_ifs with hb
  · intro _ hbU
    rw [← h.S_eq h2 phi hbU]
    obtain ⟨t, htb⟩ := hb
    obtain ⟨e, he, rfl, rfl⟩ := D.exists_of_mem_supp htb
    exact hs.bl e (Occ.mem_sub.2 ⟨he, hbU htb⟩)
  · intro hb'
    rw [h.dbl_empty h2] at hb'
    simp at hb'

/-- The same for a coloring of the system on `Z` that is good for "all blocks sum". -/
theorem Sat.good_of_sum {Adj : V → V → Prop} {phi : V → Col}
    (hs : (D.sub Z).GoodOn Adj (fun _ => .sum) Z phi) : D.GoodOn Adj D.kind0 Z phi := by
  refine ⟨hs.ne0, hs.prop, fun b => ?_⟩
  unfold Occ.kind0
  split_ifs with hb
  · intro _ hbU
    have h3 := supp_sub hbU
    have h4 := hs.bc b (by rw [h3]; exact hb) (by rw [h3]; exact hbU)
    rwa [h3] at h4
  · intro hb'
    rw [h.dbl_empty h2] at hb'
    simp at hb'

end Sat

/-- If the blocks ask as much as `t` has ends, every end lies in a block of kind `sum` whose
support contains `t`. -/
theorem asks_all {k : β → Kind} {Z : Finset V} {t : V}
    (h : (D.ends t).card ≤ (D.rel k Z t).card) {e : ι} (he : e ∈ D.E) (ht : D.tr e = t) :
    k (D.blk e) = .sum ∧ t ∈ D.supp (D.blk e) ∧ D.supp (D.blk e) ⊆ Z := by
  have h1 : D.rel k Z t ⊆ (D.ends t).image D.blk := filter_subset _ _
  have h2 : ((D.ends t).image D.blk).card ≤ (D.ends t).card := card_image_le
  have h3 : D.rel k Z t = (D.ends t).image D.blk := eq_of_subset_of_card_le h1 (h2.trans h)
  have h4 : Set.InjOn D.blk (↑(D.ends t) : Set ι) := by
    rw [← card_image_iff]
    exact le_antisymm h2 (by rw [← h3]; exact h)
  have h5 : D.blk e ∈ D.rel k Z t := by
    rw [h3]; exact mem_image_of_mem _ (D.mem_ends.2 ⟨he, ht⟩)
  have h6 := D.mem_rel.1 h5
  cases hk : k (D.blk e) with
  | sum => rw [hk] at h6; exact ⟨rfl, h6⟩
  | uni a =>
    rw [hk] at h6
    have h7 : D.cnt (D.blk e) t = 2 := D.mem_dbl.1 h6
    unfold cnt at h7
    obtain ⟨x, y, hxy, h8⟩ := card_eq_two.1 h7
    have hx : x ∈ D.E.filter fun x => D.tr x = t ∧ D.blk x = D.blk e := by rw [h8]; simp
    have hy : y ∈ D.E.filter fun x => D.tr x = t ∧ D.blk x = D.blk e := by rw [h8]; simp
    rw [mem_filter] at hx hy
    exact absurd (h4 (D.mem_ends.2 ⟨hx.1, hx.2.1⟩) (D.mem_ends.2 ⟨hy.1, hy.2.1⟩)
      (hx.2.2.trans hy.2.2.symm)) hxy
  | skip => rw [hk] at h6; exact h6.elim

end Occ

namespace Sys
variable {V ι β : Type*} (S : Sys V ι) (blk : ι → β)

/-- The exceptional set of section 5. -/
structure Stuck (U : Finset V) : Prop where
  tight : S.Tight U
  w3 : ∀ t ∈ U, S.w U t = 3
  sat : (S.occ blk).Sat U
  cub : Occ.Cub S.Adj ((S.occ blk).sub U) U ∅
  exc : Occ.Exc4 S.Adj ((S.occ blk).sub U) U

variable {S} {blk}

/-- If every track of `U` has at least three conditions in `U`, then `U` is tight and saturated, and the
system on `U` is a rooted one without roots. -/
theorem stuck_of_three (hev : ∀ b, Even ((S.occ blk).bs b)) {U : Finset V} (hUT : U ⊆ S.T)
    (hne : U.Nonempty)
    (hk : ∀ t ∈ U, 3 ≤ S.dg U t + ((S.occ blk).rel (S.occ blk).kind0 U t).card) :
    S.Tight U ∧ (∀ t ∈ U, S.w U t = 3) ∧ (S.occ blk).Sat U ∧
      Occ.Cub S.Adj ((S.occ blk).sub U) U ∅ := by
  set D := S.occ blk with hD
  have h2 : ∀ t, (D.ends t).card ≤ 2 := S.ends_card_le blk
  have hrel : ∀ t, (D.rel D.kind0 U t).card ≤ S.o t := D.rel_card_le _ U
  have hw : ∀ t ∈ U, 3 ≤ S.w U t := fun t ht => (hk t ht).trans (Nat.add_le_add_left (hrel t) _)
  have ht := tight_of_forall hUT hne hw
  have hw3 : ∀ t ∈ U, S.w U t = 3 := fun t h => ht.w_eq hw h
  have hsat : D.Sat U := by
    intro e he heU
    have h3 := hk _ heU
    have h4 := hw3 _ heU
    unfold w at h4
    have h5 : (D.ends (D.tr e)).card ≤ (D.rel D.kind0 U (D.tr e)).card := by
      show S.o _ ≤ _; omega
    exact (Occ.asks_all h5 he rfl).2
  have hcub : Occ.Cub S.Adj (D.sub U) U ∅ := by
    refine ⟨⟨S.symm, S.irrefl, fun e he => (Occ.mem_sub.1 he).2, empty_subset _, ?_, by simp, ?_,
      ?_, ?_⟩, hsat.nodbl h2, hsat.size h2 hev⟩
    · intro t htU _
      rw [Occ.sub_ends htU]
      exact hw3 t htU
    · intro Z hZ hZne hZU _
      exact ht.conn hZ hZne hZU
    · intro Z hZ hZne
      have := S.sparse Z (hZ.trans hUT) hZne
      rw [inter_empty, card_empty]
      omega
    · intro _ Z hZ hZne
      exact S.sparse Z (hZ.trans hUT) hZne
  exact ⟨ht, hw3, hsat, hcub⟩

/-- **Section 5.** All tracks can be coloured, or there is a stuck set of four tracks with
three pairs. -/
theorem good_or_stuck (hev : ∀ b, Even ((S.occ blk).bs b)) :
    (∃ phi, (S.occ blk).GoodOn S.Adj (S.occ blk).kind0 S.T phi) ∨ ∃ U, S.Stuck blk U := by
  set D := S.occ blk with hD
  have h2 : ∀ t, (D.ends t).card ≤ 2 := S.ends_card_le blk
  by_cases hT : ∃ phi, D.GoodOn S.Adj D.kind0 S.T phi
  · exact Or.inl hT
  right
  -- a smallest set which cannot be coloured
  obtain ⟨U, hU, hmin⟩ := exists_min_image
    (S.T.powerset.filter fun U => ¬ ∃ phi, D.GoodOn S.Adj D.kind0 U phi) card
    ⟨S.T, mem_filter.2 ⟨mem_powerset_self _, hT⟩⟩
  obtain ⟨hUT, hUn⟩ := mem_filter.1 hU
  rw [mem_powerset] at hUT
  have hne : U.Nonempty := by
    by_contra hU0
    rw [not_nonempty_iff_eq_empty] at hU0
    subst hU0
    exact hUn ⟨0, D.goodOn_empty _ _ _⟩
  have hk : ∀ t ∈ U, 3 ≤ S.dg U t + (D.rel D.kind0 U t).card := by
    intro t ht
    by_contra hc
    have h3 : ∃ phi, D.GoodOn S.Adj D.kind0 (U.erase t) phi := by
      by_contra h3
      have := hmin (U.erase t) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hUT), h3⟩)
      have := card_erase_lt_of_mem ht
      omega
    obtain ⟨phi, h3⟩ := h3
    obtain ⟨c, _, h4⟩ := D.step S.symm S.irrefl ht ∅ h3 (by
      rw [card_empty, add_zero]
      unfold Sys.dg at hc
      omega)
    exact hUn ⟨_, h4⟩
  obtain ⟨ht, hw3, hsat, hcub⟩ := stuck_of_three hev hUT hne hk
  refine ⟨U, ht, hw3, hsat, hcub, ?_⟩
  rcases hcub.five (a := (1, 0)) (b := (0, 1)) (by decide) (by decide) (by decide) hne
    (fun e he => hsat.even h2 hev he) with ⟨phi, h3⟩ | h3
  · exfalso
    exact hUn ⟨phi, hsat.good_of_sol h2 h3⟩
  · exact h3

end Sys
end RightAngle
