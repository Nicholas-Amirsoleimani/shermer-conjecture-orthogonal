module

public import RightAngle.Rooted

/-! # Merging inside the arms (section 6.5)

A rooted system with at least one root has a solution, except when every arm is only its root,
all blocks are even and their number is odd. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

theorem nsmul_ne {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℕ}
    (h : Odd i ∨ Odd (i + j)) : i • a + j • b ≠ 0 := by
  rw [col_nsmul, col_nsmul]
  by_cases h1 : Odd i <;> by_cases h2 : Odd j
  · rw [ite_eq_left h1, ite_eq_left h2]; exact col_add_ne_zero.2 hab
  · rw [ite_eq_left h1, ite_eq_right h2, add_zero]; exact ha
  · rw [ite_eq_right h1, ite_eq_left h2, zero_add]; exact hb
  · rw [Nat.not_odd_iff_even] at h1 h2
    rcases h with h | h
    · exact absurd h (Nat.not_odd_iff_even.2 h1)
    · exact absurd h (Nat.not_odd_iff_even.2 (h1.add h2))

namespace Occ
variable {V ι β : Type*} {Adj : V → V → Prop} {D : Occ V ι β} {U R : Finset V}

theorem S_roots {a b : Col} {phi : V → Col} {A : Finset ι}
    (h : ∀ e ∈ D.E, phi (D.tr e) = if e ∈ A then a else b) (hA : A ⊆ D.E) (c : β) :
    D.S phi c = (A.filter fun e => D.blk e = c).card • a +
      ((D.E.filter fun e => D.blk e = c).filter fun e => e ∉ A).card • b := by
  unfold S
  rw [Finset.sum_congr rfl fun e he => h e (mem_filter.1 he).1, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const]
  congr 3
  ext e
  simp only [mem_filter]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hA h1, h2⟩, h1⟩

theorem bs_split {A : Finset ι} (hA : A ⊆ D.E) (c : β) :
    (A.filter fun e => D.blk e = c).card +
      ((D.E.filter fun e => D.blk e = c).filter fun e => e ∉ A).card = D.bs c := by
  unfold bs
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact ⟨hA h1, h2⟩
      · exact h1
    · intro h1
      by_cases h2 : e ∈ A
      · exact Or.inl ⟨h2, h1.2⟩
      · exact Or.inr ⟨h1, h2⟩
  · rw [Finset.disjoint_left]
    intro e h1 h2
    exact (mem_filter.1 h2).2 (mem_filter.1 h1).1

/-- Representatives of blocks. -/
theorem exists_reps (D : Occ V ι β) (B : Finset β) (hB : B ⊆ D.E.image D.blk) :
    ∃ A ⊆ D.E, A.card = B.card ∧ (∀ e ∈ A, D.blk e ∈ B) ∧
      ∀ c ∈ B, (A.filter fun e => D.blk e = c).card = 1 := by
  by_cases hne : B = ∅
  · subst hne
    exact ⟨∅, empty_subset _, rfl, by simp, by simp⟩
  obtain ⟨c0, hc0⟩ := nonempty_of_ne_empty hne
  obtain ⟨e0, _⟩ := mem_image.1 (hB hc0)
  have : Nonempty ι := ⟨e0⟩
  have h1 : ∀ c ∈ B, ∃ e ∈ D.E, D.blk e = c := fun c hc => by
    simpa using mem_image.1 (hB hc)
  choose! f hf hfb using h1
  refine ⟨B.image f, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.1 he
    exact hf c hc
  · refine card_image_of_injOn ?_
    intro c hc c' hc' h2
    rw [← hfb c hc, ← hfb c' hc', h2]
  · intro e he
    obtain ⟨c, hc, rfl⟩ := mem_image.1 he
    rw [hfb c hc]; exact hc
  · intro c hc
    rw [card_eq_one]
    refine ⟨f c, ?_⟩
    ext e
    simp only [mem_filter, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨c', hc', rfl⟩, h2⟩
      rw [hfb c' hc'] at h2
      rw [h2]
    · rintro rfl
      exact ⟨⟨c, hc, rfl⟩, hfb c hc⟩

namespace Cub
variable (h : Cub Adj D U R)
include h

/-- Two roots do not cross. -/
theorem root_not_adj {r r' : V} (hr : r ∈ R) (hr' : r' ∈ R) : ¬ Adj r r' := by
  intro hA
  have hne : r ≠ r' := by rintro rfl; exact h.irrefl _ hA
  have hs : ({r, r'} : Finset V) ⊆ R := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hr
    · rw [mem_singleton.1 hx]; exact hr'
  have h1 := h.sparse {r, r'} (hs.trans h.RU) (insert_nonempty _ _)
  rw [inter_eq_left.2 hs, card_pair hne, Finset.sum_pair hne] at h1
  have h2 : 0 < (({r, r'} : Finset V).filter (Adj r)).card :=
    card_pos.2 ⟨r', mem_filter.2 ⟨by simp, hA⟩⟩
  omega

/-- All nodes are roots: every node has exactly one entry. -/
theorem tr_inj (hU : U = R) {e e' : ι} (he : e ∈ D.E) (he' : e' ∈ D.E)
    (ht : D.tr e = D.tr e') : e = e' := by
  have h1 := h.totR (D.tr e) (hU ▸ h.tr_mem e he)
  exact card_le_one.1 (by omega) e (D.mem_ends.2 ⟨he, rfl⟩) e' (D.mem_ends.2 ⟨he', ht.symm⟩)

/-- Colour the roots: `a` on the entries of `A`, `b` on the others. -/
theorem roots_colour {a b : Col} (hab : a ≠ b) (hU : U = R) {A : Finset ι} (hA : A ⊆ D.E)
    (hev : Even A.card) : ∃ phi : V → Col, (∀ e ∈ D.E, phi (D.tr e) = if e ∈ A then a else b) ∧
      (∀ r ∈ R, phi r = a ∨ phi r = b) ∧ Even (R.filter fun r => phi r = a).card := by
  let phi : V → Col := fun t => if ∃ e ∈ A, D.tr e = t then a else b
  have h1 : ∀ t, phi t = a ↔ ∃ e ∈ A, D.tr e = t := by
    intro t
    simp only [phi]
    split_ifs with h2
    · simp [h2]
    · simp [h2, hab.symm]
  refine ⟨phi, ?_, ?_, ?_⟩
  · intro e he
    by_cases h2 : e ∈ A
    · rw [ite_eq_left h2]; exact (h1 _).2 ⟨e, h2, rfl⟩
    · rw [ite_eq_right h2]
      have : ¬ ∃ e' ∈ A, D.tr e' = D.tr e := by
        rintro ⟨e', h3, h4⟩
        exact h2 (h.tr_inj hU (hA h3) he h4 ▸ h3)
      simp only [phi]
      rw [ite_eq_right this]
  · intro r _
    simp only [phi]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h2 : (R.filter fun r => phi r = a) = A.image D.tr := by
      ext r
      rw [mem_filter, h1, mem_image]
      constructor
      · exact fun h => h.2
      · rintro ⟨e, he, rfl⟩
        exact ⟨hU ▸ h.tr_mem e (hA he), e, he, rfl⟩
    rw [h2, card_image_of_injOn]
    · exact hev
    · intro e he e' he' h3
      exact h.tr_inj hU (hA he) (hA he') h3

/-- (iii), first dot: only roots, and not the exceptional case. -/
theorem roots_sol {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) (hU : U = R)
    (hx : ¬ ((∀ e ∈ D.E, Even (D.bs (D.blk e))) ∧ Odd (D.E.image D.blk).card)) :
    ∃ phi, D.Sol Adj U R a b phi := by
  obtain ⟨B, hB, hBev, hBo⟩ : ∃ B ⊆ D.E.image D.blk, Even B.card ∧
      ∀ e ∈ D.E, D.blk e ∈ B ∨ Odd (D.bs (D.blk e)) := by
    by_cases h1 : Even (D.E.image D.blk).card
    · exact ⟨_, Subset.rfl, h1, fun e he => Or.inl (mem_image_of_mem _ he)⟩
    · rw [Nat.not_even_iff_odd] at h1
      simp only [h1, and_true] at hx
      push Not at hx
      obtain ⟨e0, h2, h3⟩ := hx
      refine ⟨(D.E.image D.blk).erase (D.blk e0), erase_subset _ _, ?_, fun e he => ?_⟩
      · rw [card_erase_of_mem (mem_image_of_mem _ h2)]
        exact Nat.Odd.sub_odd h1 odd_one
      · by_cases h4 : D.blk e = D.blk e0
        · right; rw [h4]; exact h3
        · exact Or.inl (mem_erase.2 ⟨h4, mem_image_of_mem _ he⟩)
  obtain ⟨A, hA, hAc, _, hA1⟩ := D.exists_reps B hB
  obtain ⟨phi, h1, h2, h3⟩ := h.roots_colour hab hU hA (hAc ▸ hBev)
  refine ⟨phi, ⟨?_, ?_, ?_, h2, h3⟩⟩
  · intro t ht
    rcases h2 t (hU ▸ ht) with h4 | h4 <;> rw [h4] <;> assumption
  · intro t ht u hu htu
    exact absurd htu (h.root_not_adj (hU ▸ ht) (hU ▸ hu))
  · intro e he
    rw [S_roots h1 hA]
    refine nsmul_ne hab ha hb ?_
    rw [bs_split hA]
    rcases hBo e he with h4 | h4
    · left; rw [hA1 _ h4]; exact odd_one
    · exact Or.inr h4

/-- (iii), second dot: after the last merge the exceptional case. -/
theorem last_merge {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) {t p : V} {e1 e2 : ι}
    (L : D.Leaf Adj U t p e1 e2) (htR : t ∉ R) (h' : Cub Adj (D.merge e1 e2 p) (U.erase t) R)
    (hU : U.erase t = R) (hev : Even ((D.merge e1 e2 p).bs (D.blk e1)))
    (hodd : Odd ((D.merge e1 e2 p).E.image (D.merge e1 e2 p).blk).card) :
    ∃ phi, D.Sol Adj U R a b phi := by
  set D' := D.merge e1 e2 p with hD'
  have hM : D'.blk e1 = D.blk e1 := L.blk_iff.2 (Or.inl rfl)
  have hMm : D.blk e1 ∈ D'.E.image D'.blk := mem_image.2 ⟨e1, L.e1_mem, hM⟩
  obtain ⟨A0, hA0, hAc, hAB, hA1⟩ := D'.exists_reps ((D'.E.image D'.blk).erase (D.blk e1))
    (erase_subset _ _)
  -- `a` on the whole block `M` and once on every other block
  let A := A0 ∪ D'.E.filter fun e => D'.blk e = D.blk e1
  have hA : A ⊆ D'.E := union_subset hA0 (filter_subset _ _)
  have hdis : Disjoint A0 (D'.E.filter fun e => D'.blk e = D.blk e1) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (mem_erase.1 (hAB e h1)).1 (mem_filter.1 h2).2
  have hAev : Even A.card := by
    have : A.card = A0.card + D'.bs (D.blk e1) := card_union_of_disjoint hdis
    rw [this, hAc, card_erase_of_mem hMm]
    exact (Nat.Odd.sub_odd hodd odd_one).add hev
  obtain ⟨phi, h1, h2, h3⟩ := h'.roots_colour hab hU hA hAev
  have hRne : ∀ r ∈ R, r ≠ t := fun r hr h => htR (h ▸ hr)
  have hMa : ∀ e ∈ D'.E, D'.blk e = D.blk e1 → phi (D'.tr e) = a := fun e he hbe => by
    rw [h1 e he, ite_eq_left]
    exact mem_union_right _ (mem_filter.2 ⟨he, hbe⟩)
  have hpa : phi p = a := by
    have := hMa e1 L.e1_mem hM
    rwa [L.tr_e1] at this
  have hsum : ∀ (s : Finset ι), (∀ e ∈ s, phi (D.tr e) = a) →
      b + ∑ e ∈ s, phi (D.tr e) ≠ 0 := by
    intro s hs
    rw [Finset.sum_congr rfl hs, Finset.sum_const, add_comm]
    have := nsmul_ne hab ha hb (i := s.card) (j := 1) (by
      rcases Nat.even_or_odd s.card with h5 | h5
      · exact Or.inr h5.add_one
      · exact Or.inl h5)
    rwa [one_smul] at this
  have hmem : ∀ u ∈ U, u ≠ t → u ∈ R := fun u hu hut => hU ▸ mem_erase.2 ⟨hut, hu⟩
  refine ⟨Function.update phi t b, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    by_cases hut : u = t
    · subst hut; rwa [Function.update_self]
    · rw [Function.update_of_ne hut]
      rcases h2 u (hmem u hu hut) with h4 | h4 <;> rw [h4] <;> assumption
  · intro u hu v hv huv
    by_cases hut : u = t
    · subst hut
      rw [L.only v hv huv, Function.update_self, Function.update_of_ne L.hpt, hpa]
      exact hab.symm
    · by_cases hvt : v = t
      · subst hvt
        rw [L.only u hu (h.symm _ _ huv), Function.update_self, Function.update_of_ne L.hpt, hpa]
        exact hab
      · exact absurd huv (h.root_not_adj (hmem u hu hut) (hmem v hv hvt))
  · intro e he
    by_cases hb1 : D.blk e = D.blk e1
    · rw [hb1, L.S_split]
      refine hsum _ fun x hx => ?_
      obtain ⟨h4, h5⟩ := mem_erase.1 hx
      obtain ⟨h5, h6⟩ := mem_filter.1 h5
      have h7 : x ≠ e2 := by rintro rfl; exact L.blk h6.symm
      rw [← L.tr_ne h4]
      exact hMa x (L.mem_E.2 ⟨h7, h5⟩) (L.blk_iff.2 (Or.inl h6))
    · by_cases hb2 : D.blk e = D.blk e2
      · rw [hb2, L.swap.S_split]
        refine hsum _ fun x hx => ?_
        obtain ⟨h4, h5⟩ := mem_erase.1 hx
        obtain ⟨h5, h6⟩ := mem_filter.1 h5
        have h7 : x ≠ e1 := by rintro rfl; exact L.blk h6
        rw [← L.tr_ne h7]
        exact hMa x (L.mem_E.2 ⟨h4, h5⟩) (L.blk_iff.2 (Or.inr h6))
      · rw [L.S_other hb1 hb2]
        have h4 : e ∈ D'.E := L.mem_E.2 ⟨by rintro rfl; exact hb2 rfl, he⟩
        have h5 : D'.blk e = D.blk e := (L.blk_other hb1).2 ⟨rfl, hb2⟩
        have h6 : D.blk e ∈ (D'.E.image D'.blk).erase (D.blk e1) :=
          mem_erase.2 ⟨hb1, mem_image.2 ⟨e, h4, h5⟩⟩
        rw [← hD', S_roots h1 hA]
        refine nsmul_ne hab ha hb (Or.inl ?_)
        have h7 : A.filter (fun x => D'.blk x = D.blk e) =
            A0.filter fun x => D'.blk x = D.blk e := by
          ext x
          simp only [A, mem_filter, mem_union]
          constructor
          · rintro ⟨h8 | ⟨_, h8⟩, h9⟩
            · exact ⟨h8, h9⟩
            · exact absurd (h9.symm.trans h8) hb1
          · tauto
        rw [h7, hA1 _ h6]
        exact odd_one
  · intro r hr
    rw [Function.update_of_ne (hRne r hr)]
    exact h2 r hr
  · have : (R.filter fun r => Function.update phi t b r = a) = R.filter fun r => phi r = a :=
      filter_congr fun r hr => by rw [Function.update_of_ne (hRne r hr)]
    rw [this]
    exact h3

omit h in
theorem arms_aux {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0)
    {R : Finset V} (hR : R.Nonempty) (n : ℕ) : ∀ (D : Occ V ι β) (U : Finset V), U.card = n →
      Cub Adj D U R → (∃ phi, D.Sol Adj U R a b phi) ∨
        (U = R ∧ (∀ e ∈ D.E, Even (D.bs (D.blk e))) ∧ Odd (D.E.image D.blk).card) := by
  induction n with
  | zero =>
    intro D U h1 h
    rw [card_eq_zero] at h1
    obtain ⟨r, hr⟩ := hR
    have := h.RU hr
    rw [h1] at this
    simp at this
  | succ n ih =>
    intro D U h1 h
    by_cases hU : U ⊆ R
    · have hU := Subset.antisymm hU h.RU
      by_cases hx : (∀ e ∈ D.E, Even (D.bs (D.blk e))) ∧ Odd (D.E.image D.blk).card
      · exact Or.inr ⟨hU, hx⟩
      · exact Or.inl (h.roots_sol hab ha hb hU hx)
    · left
      obtain ⟨t, p, e1, e2, htR, L⟩ := h.exists_leaf hU
      rcases h.merge_cases hab ha hb L htR with h2 | h2 | ⟨h2, _⟩
      · have h3 := card_erase_add_one L.ht
        rcases ih _ _ (by omega) h2 with ⟨phi, h4⟩ | ⟨h4, h5, h6⟩
        · obtain ⟨c, h5⟩ := L.sol h.symm htR h4
          exact ⟨_, h5⟩
        · refine h.last_merge hab ha hb L htR h2 h4 ?_ h6
          have := h5 e1 L.e1_mem
          rwa [L.blk_iff.2 (Or.inl rfl)] at this
      · exact h2
      · exact absurd h2 hR.ne_empty

/-- **Section 6.5.** -/
theorem arms {a b : Col} (hab : a ≠ b) (ha : a ≠ 0) (hb : b ≠ 0) (hR : R.Nonempty) :
    (∃ phi, D.Sol Adj U R a b phi) ∨
      (U = R ∧ (∀ e ∈ D.E, Even (D.bs (D.blk e))) ∧ Odd (D.E.image D.blk).card) :=
  arms_aux hab ha hb hR _ D U rfl h

end Cub
end Occ
end RightAngle
