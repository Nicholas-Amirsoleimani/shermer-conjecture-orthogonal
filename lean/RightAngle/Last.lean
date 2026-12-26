module

public import RightAngle.Extend

/-! # The last case (section 6.6) and the theorem for the tracks

`W - U = R`: every track of `R` has exactly one open end; the blocks which meet these ends divide
`R` into an odd number of sets of even size. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
variable {V ι β : Type*}

/-- An odd number of blocks: one entry set `A` which meets all but the block `B` an odd number of
times, and `B` an even number of times, is even. -/
theorem even_of_blocks {A : Finset ι} {blk : ι → β} {BR : Finset β} {B : β} (hB : B ∈ BR)
    (hA : ∀ e ∈ A, blk e ∈ BR) (hodd : Odd BR.card)
    (h1 : ∀ c ∈ BR, c ≠ B → Odd (A.filter fun e => blk e = c).card)
    (h2 : Even (A.filter fun e => blk e = B).card) : Even A.card := by
  rw [card_eq_sum_card_fiberwise (f := blk) (t := BR) hA, even_sum_iff]
  have : (BR.filter fun c => Odd (A.filter fun e => blk e = c).card) = BR.erase B := by
    ext c
    rw [mem_filter, mem_erase]
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨?_, h3⟩
      rintro rfl
      exact Nat.not_odd_iff_even.2 h2 h4
    · rintro ⟨h3, h4⟩
      exact ⟨h4, h1 c h4 h3⟩
  rw [this, card_erase_of_mem hB]
  exact Nat.Odd.sub_odd hodd odd_one

namespace Conf
variable {S : Sys V ι} {blk : ι → β} {U : Finset V} {s s' t1 t2 : V} {p p' : ι}
  {sp : Spine S blk s} (C : Conf S blk U s s' t1 t2 p p' sp)
include C

/-- The common end of both cases of 6.6: `B` is the block which is treated by beta. -/
theorem last_finish (h0 : (S.occ blk).dbl (blk p) = ∅) (hev : ∀ b, Even ((S.occ blk).bs b))
    {W : Finset V} (H : StuckW S blk U (R S sp s' t1) W s) (hWR : W \ U = R S sp s' t1)
    (hodd : Odd (((S.occ blk).sub (W \ U)).E.image blk).card) {x : Kind}
    (hx : x = .skip ∨ ∃ a, x = .uni a) {B : β}
    (hB : B ∈ ((S.occ blk).sub (W \ U)).E.image blk) {A : Finset ι}
    (hA : A ⊆ ((S.occ blk).sub (W \ U)).E)
    (h1 : ∀ c ∈ ((S.occ blk).sub (W \ U)).E.image blk, c ≠ B →
      Odd (A.filter fun e => blk e = c).card)
    (h2 : Even (A.filter fun e => blk e = B).card)
    (hgood : ∀ (psi : V → Col) (k : β → Kind) (Rt : ι → ι → Prop),
      (S.occ blk).GoodOn S.Adj k S.T psi → k B = x →
      (∀ e ∈ ((S.occ blk).sub (W \ U)).E, psi (S.tr e) = if e ∈ A then cA else cB) →
      (∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) → sp.SignRule psi Rt →
      (S.occ blk).GoodB Rt psi B) : S.Concl blk sp := by
  have hcub := C.cubW hev H
  have hAe : Even A.card := even_of_blocks hB (fun e he => mem_image_of_mem _ (hA he)) hodd h1 h2
  obtain ⟨phi, h3, h4, h5⟩ := hcub.roots_colour cAB hWR hA hAe
  -- `B` is not `P1`
  have hBp : B ≠ blk p := by
    rintro rfl
    obtain ⟨e, he, heb⟩ := mem_image.1 hB
    obtain ⟨he1, he2⟩ := Occ.mem_sub.1 he
    exact (mem_sdiff.1 he2).2 (C.supp_P1 (heb ▸ (H.sat e he1 he2).1))
  let k : β → Kind := fun c => if c = blk p then .skip else if c = B then x else
    (S.occ blk).kind0 c
  have hkB : k B = x := by simp [k, hBp]
  have hW := C.combine (phi := phi) (k := k) H (by
      intro c
      by_cases hc : c = blk p
      · right; left; simp [k, hc]
      by_cases hcB : c = B
      · subst hcB
        rw [hkB]
        right
        rcases hx with rfl | ⟨a, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, rfl⟩
      · left; simp [k, kind1, hc, hcB]) (by
      intro t ht
      rw [hWR] at ht
      rcases h4 t ht with h6 | h6 <;> rw [h6]
      · exact cA0
      · exact cB0) (by
      intro t ht u hu htu
      rw [hWR] at ht hu
      exact absurd htu (hcub.root_not_adj ht hu)) h4 (by
      intro e he hke
      have h6 : blk e ≠ B := by
        intro h6
        rw [h6, hkB] at hke
        rcases hx with rfl | ⟨a, rfl⟩ <;> cases hke
      rw [Occ.S_roots h3 hA]
      exact nsmul_ne cAB cA0 cB0 (Or.inl (h1 _ (mem_image_of_mem _ he) h6)))
  obtain ⟨psi, h6, h7⟩ := H.tight.extend blk hW
  have h8 : ∀ t ∈ U, psi t = phi0 s t2 t := fun t ht => by
    rw [h7 t (H.UW ht)]; simp only [ht, ite_true]
  have h9 : ∀ t ∈ W \ U, psi t = phi t := fun t ht => by
    rw [h7 t (mem_sdiff.1 ht).1]; simp only [(mem_sdiff.1 ht).2, ite_false]
  refine ⟨psi, h6.ne0, h6.prop, fun Rt hRt hs c hc => ?_⟩
  by_cases hcp : c = blk p
  · subst hcp
    refine C.good_P1 h0 h8 ?_ hs
    have : ((R S sp s' t1).filter fun r => psi r = cA) =
        (R S sp s' t1).filter fun r => phi r = cA :=
      filter_congr fun r hr => by rw [h9 r (hWR ▸ hr)]
    rw [this]
    exact h5
  by_cases hcB : c = B
  · subst hcB
    exact hgood psi k Rt h6 hkB (fun e he =>
      (h9 _ (Occ.mem_sub.1 he).2).trans (h3 e he)) hRt hs
  · exact Occ.goodB_of_kind0 h6 S.tr_mem (S.ends_card_le blk) hRt (by simp [k, hcp, hcB]) hc

/-- 6.6, first case: one of the blocks contains both ends of some track. -/
theorem last_dbl (h0 : (S.occ blk).dbl (blk p) = ∅) (hev : ∀ b, Even ((S.occ blk).bs b))
    {W : Finset V} (H : StuckW S blk U (R S sp s' t1) W s) (hWR : W \ U = R S sp s' t1)
    (hodd : Odd (((S.occ blk).sub (W \ U)).E.image blk).card) {B : β}
    (hB : B ∈ ((S.occ blk).sub (W \ U)).E.image blk) (hd : ((S.occ blk).dbl B).Nonempty) :
    S.Concl blk sp := by
  have h2 := S.ends_card_le blk
  obtain ⟨e0, he0, heB⟩ := mem_image.1 hB
  obtain ⟨m1, m2⟩ := Occ.mem_sub.1 he0
  have hsupp : (S.occ blk).supp B ⊆ W \ U := heB ▸ (H.sat e0 m1 m2).2
  obtain ⟨A0, hA0, _, hAB, hA1⟩ := ((S.occ blk).sub (W \ U)).exists_reps
    ((((S.occ blk).sub (W \ U)).E.image blk).erase B) (erase_subset _ _)
  let A := A0 ∪ ((S.occ blk).sub (W \ U)).E.filter fun e => blk e = B
  have hAf : ∀ c, c ≠ B → A.filter (fun e => blk e = c) = A0.filter fun e => blk e = c := by
    intro c hc
    ext e
    simp only [A, mem_filter, mem_union]
    constructor
    · rintro ⟨h3 | ⟨_, h3⟩, h4⟩
      · exact ⟨h3, h4⟩
      · exact absurd (h4.symm.trans h3) hc
    · tauto
  have hAfB : A.filter (fun e => blk e = B) =
      ((S.occ blk).sub (W \ U)).E.filter fun e => blk e = B := by
    ext e
    simp only [A, mem_filter, mem_union]
    constructor
    · rintro ⟨h3 | h3, h4⟩
      · exact ⟨hA0 h3, h4⟩
      · exact h3
    · tauto
  refine C.last_finish h0 hev H hWR hodd (x := .uni cA) (Or.inr ⟨_, rfl⟩) hB (A := A)
    (union_subset hA0 (filter_subset _ _)) ?_ ?_ ?_
  · intro c hc hcB
    rw [hAf c hcB]
    have := hA1 c (mem_erase.2 ⟨hcB, hc⟩)
    have h3 : (A0.filter fun e => blk e = c).card = 1 := this
    rw [h3]; exact odd_one
  · rw [hAfB]
    have := H.sat.even h2 hev he0
    rw [← heB]
    exact this
  · intro psi k Rt h3 hkB h4 hRt _
    refine Occ.goodB_of_uni h3 S.tr_mem h2 hRt hkB hd fun t ht => ?_
    obtain ⟨e, he, rfl, heb⟩ := (S.occ blk).exists_of_mem_supp ht
    have h5 : e ∈ ((S.occ blk).sub (W \ U)).E := Occ.mem_sub.2 ⟨he, hsupp ht⟩
    have h6 : e ∈ A := mem_union_right _ (mem_filter.2 ⟨h5, heb⟩)
    have h7 := h4 e h5
    rw [ite_eq_left h6] at h7
    exact h7

/-- 6.6, second case: every one of these blocks has one exit for every track of its support. -/
theorem last_simple (h0 : (S.occ blk).dbl (blk p) = ∅) (hev : ∀ b, Even ((S.occ blk).bs b))
    {W : Finset V} (H : StuckW S blk U (R S sp s' t1) W s) (hWR : W \ U = R S sp s' t1)
    (hodd : Odd (((S.occ blk).sub (W \ U)).E.image blk).card)
    (hd : ∀ B ∈ ((S.occ blk).sub (W \ U)).E.image blk, (S.occ blk).dbl B = ∅) :
    S.Concl blk sp := by
  have h2 := S.ends_card_le blk
  have hcub := C.cubW hev H
  set D' := (S.occ blk).sub (W \ U) with hD'
  have hmem : ∀ {e}, e ∈ D'.E ↔ e ∈ S.E ∧ S.tr e ∈ W \ U := Occ.mem_sub
  have hRm : ∀ {e}, e ∈ D'.E → S.tr e ∈ R S sp s' t1 := fun he => hWR ▸ (hmem.1 he).2
  have hinj : ∀ {e e' : ι}, e ∈ D'.E → e' ∈ D'.E → S.tr e = S.tr e' → e = e' := fun he he' ht =>
    hcub.tr_inj hWR he he' ht
  have hposinj : ∀ {e e' : ι}, e ∈ D'.E → e' ∈ D'.E → sp.pos (S.tr e) = sp.pos (S.tr e') →
      e = e' := fun he he' h => hinj he he'
    (sp.pos_inj _ _ (C.mem_R.1 (hRm he)).2.1 (C.mem_R.1 (hRm he')).2.1 h)
  -- all entries of these blocks are on `R`
  have hall : ∀ {e x : ι}, e ∈ D'.E → x ∈ S.E → blk x = blk e → x ∈ D'.E := by
    intro e x he hx hxe
    have h3 := Sys.tr_mem_supp (hd _ (mem_image_of_mem _ he)) hx hxe
    exact hmem.2 ⟨hx, (H.sat e (hmem.1 he).1 (hmem.1 he).2).2 h3⟩
  -- every block lies on one side
  have hside : ∀ {e e' : ι}, e ∈ D'.E → e' ∈ D'.E → blk e = blk e' → sp.side e = sp.side e' := by
    intro e e' he he' hb
    by_contra hne
    obtain ⟨_, a1, a2⟩ := C.mem_R.1 (hRm he)
    obtain ⟨_, a3, a4⟩ := C.mem_R.1 (hRm he')
    have hpe : blk p ≠ blk e := by
      intro h3
      have h4 := C.supp_P1 (Sys.tr_mem_supp h0 (hmem.1 he).1 h3.symm)
      exact (mem_sdiff.1 (hmem.1 he).2).2 h4
    have H4 := sp.noalt4 (p := p) (p' := p') (q := e) (q' := e')
      ⟨C.hp, by rw [C.hpt]; exact (Sys.adj_ne C.adj1).symm⟩
      ⟨C.hp', by rw [C.hpt']; exact (Sys.adj_ne C.hss).symm⟩
      ⟨(hmem.1 he).1, (Sys.adj_ne a1).symm⟩ ⟨(hmem.1 he').1, (Sys.adj_ne a3).symm⟩ C.hb hb hpe
    have d1 : sp.dep p = sp.pos t1 := by rw [sp.dep_eq p C.hp (C.hpt ▸ C.adj1), C.hpt]
    have d2 : sp.dep p' = sp.pos s' := by rw [sp.dep_eq p' C.hp' (C.hpt' ▸ C.hss), C.hpt']
    have d3 := sp.dep_eq e (hmem.1 he).1 a1
    have d4 := sp.dep_eq e' (hmem.1 he').1 a3
    have l1 := sp.dep_lt p C.hp
    have l2 := sp.dep_lt p' C.hp'
    have hs := C.side
    cases k1 : sp.side p <;> cases k2 : sp.side p' <;> cases k3 : sp.side e <;>
      cases k4 : sp.side e' <;>
      simp only [k1, k2, k3, k4, reduceCtorEq, not_true_eq_false] at hne hs <;>
      simp only [Spine.key, k1, k2, k3, k4, d1, d2, d3, d4, ite_true, Bool.false_eq_true,
        ite_false] at H4 <;> omega
  -- two tracks of one block, as near to each other as possible
  obtain ⟨⟨e, e'⟩, hee, hmin⟩ := exists_min_image ((D'.E ×ˢ D'.E).filter fun x =>
      blk x.1 = blk x.2 ∧ sp.pos (S.tr x.1) < sp.pos (S.tr x.2))
      (fun x => sp.pos (S.tr x.2) - sp.pos (S.tr x.1)) (by
    obtain ⟨c, hc⟩ := card_pos.1 hodd.pos
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    obtain ⟨y, hy, hyx, hyb⟩ := hcub.size x hx
    have hyb : blk y = blk x := hyb
    rcases Nat.lt_trichotomy (sp.pos (S.tr x)) (sp.pos (S.tr y)) with h3 | h3 | h3
    · exact ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, hyb.symm, h3⟩⟩
    · exact absurd (hposinj hx hy h3).symm hyx
    · exact ⟨(y, x), mem_filter.2 ⟨mem_product.2 ⟨hy, hx⟩, hyb, h3⟩⟩)
  obtain ⟨hee1, hbb, hlt⟩ := mem_filter.1 hee
  obtain ⟨he, he'⟩ := mem_product.1 hee1
  simp only at hbb hlt he he' hmin
  have hne : e ≠ e' := by rintro rfl; exact lt_irrefl _ hlt
  let Btw := D'.E.filter fun x => sp.pos (S.tr e) < sp.pos (S.tr x) ∧
    sp.pos (S.tr x) < sp.pos (S.tr e')
  have m1 : ∀ x ∈ Btw, blk x ≠ blk e := by
    intro x hx hxb
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 hx
    have := hmin (e, x) (mem_filter.2 ⟨mem_product.2 ⟨he, h3⟩, hxb.symm, h4⟩)
    simp only at this
    omega
  have m2 : ∀ x ∈ Btw, ∀ y ∈ Btw, blk x = blk y → x = y := by
    intro x hx y hy hxy
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 hx
    obtain ⟨h6, h7, h8⟩ := mem_filter.1 hy
    rcases Nat.lt_trichotomy (sp.pos (S.tr x)) (sp.pos (S.tr y)) with h9 | h9 | h9
    · have := hmin (x, y) (mem_filter.2 ⟨mem_product.2 ⟨h3, h6⟩, hxy, h9⟩)
      simp only at this
      omega
    · exact hposinj h3 h6 h9
    · have := hmin (y, x) (mem_filter.2 ⟨mem_product.2 ⟨h6, h3⟩, hxy.symm, h9⟩)
      simp only at this
      omega
  -- where the colour `a` goes
  obtain ⟨A, hA, hAB, hA1, hAe⟩ : ∃ A ⊆ D'.E, (A.filter fun x => blk x = blk e) = {e, e'} ∧
      (∀ c ∈ D'.E.image blk, c ≠ blk e → Odd (A.filter fun x => blk x = c).card) ∧
      Even (Btw.filter fun x => x ∈ A).card := by
    obtain ⟨A0, hA0, _, hAB0, hA10⟩ := D'.exists_reps ((D'.E.image blk).erase (blk e))
      (erase_subset _ _)
    have hAB0 : ∀ x ∈ A0, blk x ≠ blk e := fun x hx => (mem_erase.1 (hAB0 x hx)).1
    have hA10 : ∀ c ∈ D'.E.image blk, c ≠ blk e → (A0.filter fun x => blk x = c).card = 1 :=
      fun c hc hce => hA10 c (mem_erase.2 ⟨hce, hc⟩)
    have hpair : ({e, e'} : Finset ι) ⊆ D'.E := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact he
      · rw [mem_singleton.1 hx]; exact he'
    have hnb : ∀ x ∈ Btw, x ≠ e ∧ x ≠ e' := fun x hx =>
      ⟨fun h => m1 x hx (by rw [h]), fun h => m1 x hx (by rw [h, hbb])⟩
    by_cases hev0 : Even (Btw.filter fun x => x ∈ A0).card
    · refine ⟨{e, e'} ∪ A0, union_subset hpair hA0, ?_, ?_, ?_⟩
      · ext x
        simp only [mem_filter, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h3 | h3, h4⟩
          · exact h3
          · exact absurd h4 (hAB0 x h3)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), rfl⟩
          · exact ⟨Or.inl (Or.inr rfl), hbb.symm⟩
      · intro c hc hce
        have : (({e, e'} ∪ A0).filter fun x => blk x = c) = A0.filter fun x => blk x = c := by
          ext x
          simp only [mem_filter, mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ⟨(rfl | rfl) | h3, h4⟩
            · exact absurd h4.symm hce
            · exact absurd (h4.symm.trans hbb.symm) hce
            · exact ⟨h3, h4⟩
          · tauto
        rw [this, hA10 c hc hce]; exact odd_one
      · have : (Btw.filter fun x => x ∈ ({e, e'} : Finset ι) ∪ A0) =
            Btw.filter fun x => x ∈ A0 := by
          refine filter_congr fun x hx => ?_
          have := hnb x hx
          simp only [mem_union, mem_insert, mem_singleton]
          tauto
        rw [this]; exact hev0
    · rw [Nat.not_even_iff_odd] at hev0
      obtain ⟨x, hx⟩ := card_pos.1 hev0.pos
      obtain ⟨hxB, hxA⟩ := mem_filter.1 hx
      have hxE := hA0 hxA
      -- exchange `a` and `b` on the block of `x`
      have hcx : ∀ y ∈ A0, blk y = blk x → y = x := by
        intro y hy hyx
        have h3 := hA10 (blk x) (mem_image_of_mem _ hxE) (m1 x hxB)
        exact card_le_one.1 h3.le y (mem_filter.2 ⟨hy, hyx⟩) x (mem_filter.2 ⟨hxA, rfl⟩)
      refine ⟨{e, e'} ∪ (A0.erase x ∪ (D'.E.filter fun y => blk y = blk x).erase x),
        union_subset hpair (union_subset ((erase_subset _ _).trans hA0)
          ((erase_subset _ _).trans (filter_subset _ _))), ?_, ?_, ?_⟩
      · ext y
        simp only [mem_filter, mem_union, mem_insert, mem_singleton, mem_erase]
        constructor
        · rintro ⟨h3 | ⟨_, h3⟩ | ⟨_, _, h3⟩, h4⟩
          · exact h3
          · exact absurd h4 (hAB0 y h3)
          · exact absurd (h3.symm.trans h4) (m1 x hxB)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl (Or.inl rfl), rfl⟩
          · exact ⟨Or.inl (Or.inr rfl), hbb.symm⟩
      · intro c hc hce
        by_cases hcx' : c = blk x
        · subst hcx'
          have h3 : (({e, e'} ∪ (A0.erase x ∪ (D'.E.filter fun y => blk y = blk x).erase x)).filter
              fun y => blk y = blk x) = (D'.E.filter fun y => blk y = blk x).erase x := by
            ext y
            simp only [mem_filter, mem_union, mem_insert, mem_singleton, mem_erase]
            constructor
            · rintro ⟨(rfl | rfl) | ⟨h3, h5⟩ | h3, h4⟩
              · exact absurd h4.symm hce
              · exact absurd (h4.symm.trans hbb.symm) hce
              · exact absurd (hcx y h5 h4) h3
              · exact h3
            · tauto
          have h6 : x ∈ D'.E.filter fun y => blk y = blk x := mem_filter.2 ⟨hxE, rfl⟩
          rw [h3, card_erase_of_mem h6]
          have h4 : Even (D'.E.filter fun y => blk y = blk x).card := H.sat.even h2 hev hxE
          have h5 : 0 < (D'.E.filter fun y => blk y = blk x).card :=
            card_pos.2 ⟨x, mem_filter.2 ⟨hxE, rfl⟩⟩
          exact Nat.Even.sub_odd h5 h4 odd_one
        · have h3 : (({e, e'} ∪ (A0.erase x ∪ (D'.E.filter fun y => blk y = blk x).erase x)).filter
              fun y => blk y = c) = A0.filter fun y => blk y = c := by
            ext y
            simp only [mem_filter, mem_union, mem_insert, mem_singleton, mem_erase]
            constructor
            · rintro ⟨(rfl | rfl) | ⟨h3, h5⟩ | ⟨_, _, h3⟩, h4⟩
              · exact absurd h4.symm hce
              · exact absurd (h4.symm.trans hbb.symm) hce
              · exact ⟨h5, h4⟩
              · exact absurd (h4.symm.trans h3) hcx'
            · rintro ⟨h3, h4⟩
              refine ⟨Or.inr (Or.inl ⟨?_, h3⟩), h4⟩
              rintro rfl
              exact hcx' h4.symm
          rw [h3, hA10 c hc hce]; exact odd_one
      · have h3 : (Btw.filter fun y => y ∈ ({e, e'} : Finset ι) ∪
            (A0.erase x ∪ (D'.E.filter fun y => blk y = blk x).erase x)) =
            (Btw.filter fun y => y ∈ A0).erase x := by
          ext y
          simp only [mem_filter, mem_union, mem_insert, mem_singleton, mem_erase]
          constructor
          · rintro ⟨h3, h4 | ⟨h4, h5⟩ | ⟨h4, _, h5⟩⟩
            · have := hnb y h3; tauto
            · exact ⟨h4, h3, h5⟩
            · exact absurd (m2 y h3 x hxB h5) h4
          · tauto
        rw [h3, card_erase_of_mem hx]
        exact Nat.Odd.sub_odd hev0 odd_one
  refine C.last_finish h0 hev H hWR hodd (x := .skip) (Or.inl rfl)
    (B := blk e) (mem_image_of_mem _ he) (A := A) hA hA1 (by rw [hAB, card_pair hne]; decide) ?_
  intro psi k Rt h3 _ h4 _ hs
  have hin : ∀ x, x ∈ A ∧ blk x = blk e ↔ x = e ∨ x = e' := by
    intro x
    have : x ∈ (A.filter fun x => blk x = blk e) ↔ x ∈ ({e, e'} : Finset ι) := by rw [hAB]
    simpa using this
  have q1 : psi (S.tr e) = cA := by
    rw [h4 e he, ite_eq_left ((hin e).2 (Or.inl rfl)).1]
  have q2 : psi (S.tr e') = cA := by
    rw [h4 e' he', ite_eq_left ((hin e').2 (Or.inr rfl)).1]
  obtain ⟨_, a1, a2⟩ := C.mem_R.1 (hRm he)
  obtain ⟨_, a3, a4⟩ := C.mem_R.1 (hRm he')
  right
  refine ⟨e, (hmem.1 he).1, e', (hmem.1 he').1, hne, rfl, hbb.symm, q1.trans q2.symm, ?_, ?_⟩
  · intro x hx hxb hxc
    have hxE := hall he hx hxb
    have h5 : psi (S.tr x) = cA := hxc.trans q1
    rw [h4 x hxE] at h5
    by_cases hxA : x ∈ A
    · exact (hin x).1 ⟨hxA, hxb⟩
    · rw [ite_eq_right hxA] at h5
      exact absurd h5.symm cAB
  · refine hs e (hmem.1 he).1 e' (hmem.1 he').1 a1 a3 (hside he he' hbb) hlt (q1.trans q2.symm) ?_
    have h5 : (S.T.filter fun r => S.Adj s r ∧ sp.pos (S.tr e) < sp.pos r ∧
        sp.pos r < sp.pos (S.tr e') ∧ psi r = psi (S.tr e)) =
        (Btw.filter fun x => x ∈ A).image S.tr := by
      ext r
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨b1, b2, b3, b4, b5⟩
        have hrR : r ∈ R S sp s' t1 := C.mem_R.2 ⟨b1, b2, by omega⟩
        have h6 := hcub.totR r hrR
        have h7 : (W \ U).filter (S.Adj r) = ∅ := by
          rw [filter_eq_empty_iff]
          intro y hy
          rw [hWR] at hy
          exact hcub.root_not_adj hrR hy
        rw [h7, card_empty, zero_add] at h6
        obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (D'.ends r).card)
        obtain ⟨hx1, hx2⟩ := D'.mem_ends.1 hx
        have hx2 : S.tr x = r := hx2
        subst hx2
        refine ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨hx1, b3, b4⟩, ?_⟩, rfl⟩
        by_contra hxA
        rw [q1, h4 x hx1, ite_eq_right hxA] at b5
        exact cAB b5.symm
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        obtain ⟨hx3, hx4, hx5⟩ := mem_filter.1 hx1
        obtain ⟨b1, b2, _⟩ := C.mem_R.1 (hRm hx3)
        exact ⟨b1, b2, hx4, hx5, by rw [q1, h4 x hx3, ite_eq_left hx2]⟩
    rw [h5, card_image_of_injOn]
    · exact hAe
    · intro x hx y hy hxy
      exact hinj (mem_filter.1 (mem_filter.1 hx).1).1 (mem_filter.1 (mem_filter.1 hy).1).1 hxy

/-- **Section 6**, all together. -/
theorem concl (hev : ∀ b, Even ((S.occ blk).bs b)) : S.Concl blk sp := by
  by_cases h0 : ((S.occ blk).dbl (blk p)).Nonempty
  · exact C.easy h0
  rw [not_nonempty_iff_eq_empty] at h0
  rcases C.ext_or_last hev with h1 | ⟨W, H, hWR, hodd⟩
  · exact C.concl_of_ext h0 h1
  · by_cases hd : ∃ B ∈ ((S.occ blk).sub (W \ U)).E.image blk, ((S.occ blk).dbl B).Nonempty
    · obtain ⟨B, hB, hd⟩ := hd
      exact C.last_dbl h0 hev H hWR hodd hB hd
    · push Not at hd
      exact C.last_simple h0 hev H hWR hodd fun B hB => by simpa using hd B hB

end Conf

/-- The names of section 6.1 for a stuck set: the exceptional case of section 6. -/
theorem Sys.Stuck.exists_conf {S : Sys V ι} {blk : ι → β} {U : Finset V} (h : S.Stuck blk U)
    (sp : ∀ s, Spine S blk s) :
    ∃ s s' t1 t2 p p', Conf S blk U s s' t1 t2 p p' (sp s) := by
  obtain ⟨s, s', t1, t2, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.names
  have mt1 : t1 ∈ U := by rw [h4]; simp
  have ms' : s' ∈ U := by rw [h4]; simp
  obtain ⟨p, hp, p', hp', q1, q2, q3, q4⟩ := h.pair mt1 ms' (Ne.symm h5)
    (fun h => h3 (S.symm _ _ h))
  obtain ⟨h10, h11⟩ := h.same_side (sp s) h1 h2 h3 h4 h5 h6 h7 h8 h9 hp hp' q1 q2 q3 q4
  exact ⟨s, s', t1, t2, p, p',
    ⟨h, h1, h2, h3, h4, h5, h6, h7, h8, hp, hp', q1, q2, q3, q4, h10, h11⟩⟩

/-- **Theorem 1 for the tracks.** If every track `s` has a `Spine`, then some proper colouring of
the tracks makes all blocks good, for every relation `Rt` with the rule (2.1) and the sign rules. -/
theorem Sys.main (S : Sys V ι) (blk : ι → β) (hev : ∀ b, Even ((S.occ blk).bs b))
    (sp : ∀ s, Spine S blk s) :
    ∃ phi : V → Col, (∀ t ∈ S.T, phi t ≠ 0) ∧
      (∀ t ∈ S.T, ∀ u ∈ S.T, S.Adj t u → phi t ≠ phi u) ∧
      ∀ Rt : ι → ι → Prop, (∀ p ∈ S.E, ∀ q ∈ S.E, p ≠ q → S.tr p = S.tr q → Rt p q) →
        (∀ s, (sp s).SignRule phi Rt) → ∀ b, (∃ e ∈ S.E, blk e = b) →
          (S.occ blk).GoodB Rt phi b := by
  rcases S.good_or_stuck (blk := blk) hev with ⟨phi, h1⟩ | ⟨U, h⟩
  · exact ⟨phi, h1.ne0, h1.prop, fun Rt hRt _ b hb =>
      Occ.goodB_of_kind0 h1 S.tr_mem (S.ends_card_le blk) hRt rfl hb⟩
  · obtain ⟨s, s', t1, t2, p, p', C⟩ := h.exists_conf sp
    obtain ⟨phi, a1, a2, a3⟩ := C.concl hev
    exact ⟨phi, a1, a2, fun Rt hRt hs b hb => a3 Rt hRt (hs s) b hb⟩

end RightAngle
