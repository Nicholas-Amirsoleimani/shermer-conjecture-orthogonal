module

public import RightAngle.RingK4

/-! # The three sealed sets are disjoint; their colourings together, extended to all tracks

`mixed`: some level can be coloured, or there is a colouring at level 0 in which the ring tracks
through `a 0`, `a 1`, `a 2` have the three different axes. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
open Body (Trk)

/-- a colouring of sides that is constant on tracks, as a colouring of tracks -/
theorem exists_lift {Q : Type*} [Fintype Q] {B : Body Q} (χ : Sd Q → Col) {V : Finset (Sd Q)}
    (hV : B.Sat V) (h1 : ∀ s ∈ V, χ (op s) = χ s) (h2 : ∀ s ∈ V, χ (B.lk s) = χ s) :
    ∃ Φ : Trk Q → Col, ∀ s ∈ V, Φ (B.tr s) = χ s := by
  have key : ∀ s ∈ V, ∀ t ∈ B.tk s, χ t = χ s := by
    intro s hs t ht
    have h := Body.mem_tk.1 ht
    induction h with
    | refl => rfl
    | tail _ h4 ih =>
      rename_i b c h3
      have hb := Body.mem_tk.2 h3
      have hbV := hV.tk_sub hs hb
      rcases h4 with rfl | rfl
      · rw [h1 _ hbV]; exact ih hb
      · rw [h2 _ hbV]; exact ih hb
  refine ⟨fun t => if h : ∃ s ∈ V, B.tr s = t then χ h.choose else 0, fun s hs => ?_⟩
  have h : ∃ x ∈ V, B.tr x = B.tr s := ⟨s, hs, rfl⟩
  have h3 : (if h : ∃ x ∈ V, B.tr x = B.tr s then χ h.choose else 0) = χ h.choose := dite_eq_left h
  exact h3.trans (key s hs _ (Body.tr_eq.1 h.choose_spec.2))

namespace Ring
variable {Q β : Type*} [Fintype Q] {R : Ring Q} {blk : Sd Q → β}

/-- Outside a set in which the support of `b` lies, `b` has an even number of exits. -/
theorem even_out {j : Fin 3} {W Y : Finset (Sd Q)} (hW : (R.L j).Sat W) (hY : (R.L j).Sat Y)
    (hd : ∀ s ∈ W, s ∉ Y) {b : β} (hb : (R.D blk j).supp b ⊆ (R.L j).tks Y) :
    Even (R.ex.filter fun x => x ∈ W ∧ blk x = b).card := by
  rw [card_eq_sum_card_fiberwise (f := (R.L j).tr) (t := (R.L j).tks W) fun x hx =>
    mem_image_of_mem _ (mem_filter.1 hx).2.1]
  refine Finset.even_sum _ fun t ht => ?_
  have h1 : ((R.ex.filter fun x => x ∈ W ∧ blk x = b).filter fun x => (R.L j).tr x = t).card =
      (R.D blk j).cnt b t := by
    unfold Occ.cnt
    congr 1
    ext x
    rw [mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : (R.L j).tr x = t := h2
      exact ⟨⟨h1, hW.mem_tks.1 (h4 ▸ ht), h3⟩, h4⟩
  rw [h1]
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  have h2 := hb ((R.D blk j).mem_supp.2 hc)
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
  exact hd s hs (hY.mem_tks.1 h2)

namespace Sealed

/-- a closed side in a sealed set has its quad in the set -/
theorem closed_in {i : Fin 3} {X : Finset (Sd Q)} (S : R.Sealed blk i X) {z : Sd Q} (hz : z ∈ X)
    (hc : R.Cl z) : z.nx ∈ X := by
  by_contra h
  have := card_pos.2 ⟨z, R.mem_xt.2 ⟨hz, hc, h⟩⟩
  rw [S.xt] at this
  exact absurd this (lt_irrefl _)

/-- **The sealed sets are disjoint.** -/
theorem disj {i j : Fin 3} {X Y : Finset (Sd Q)} (S : R.Sealed blk i X) (T : R.Sealed blk j Y)
    (hij : i ≠ j) (hb : R.a i ∉ Y) : ∀ s ∈ X, s ∉ Y := by
  intro s0 h0 h0'
  have hsat : R.B.Sat (X ∩ Y) := S.fl.satB.inter T.fl.satB
  have hs := R.sat_L i hsat
  have n1 : R.a i ∉ X ∩ Y := fun h => hb (mem_inter.1 h).2
  have n2 : R.B.lk (R.a i) ∉ X ∩ Y := fun h => n1 (hsat.lk_iff.1 h)
  have n3 : (R.a i).nx ∉ X ∩ Y := fun h => T.fl.no_arm hij.symm _ (mem_inter.1 h).2 (R.armn i)
  -- only one track in the intersection
  have one : ∀ s ∈ X ∩ Y, ∀ t ∈ X ∩ Y, (R.L i).tr s = (R.L i).tr t := by
    intro s hs1 t ht1
    have key : ∀ x ∈ X ∩ Y, ∀ y, y ∉ X ∩ Y → (R.L i).tr x ≠ (R.L i).tr y := fun x hx y hy h =>
      hy (hs.mem_tks.1 (h ▸ mem_image_of_mem _ hx))
    exact two_out S.exc.card S.c1U S.c2U S.rU S.fl.loop S.rr_c1.symm (rr_ne i).symm
      (mem_image_of_mem _ (mem_inter.1 hs1).1) (mem_image_of_mem _ (mem_inter.1 ht1).1)
      (key s hs1 _ n1) (key s hs1 _ n2) (key s hs1 _ n3) (key t ht1 _ n1) (key t ht1 _ n2)
      (key t ht1 _ n3)
  -- no exit in the intersection
  have noex : R.E (X ∩ Y) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨h1, h2⟩ := R.mem_E.1 he
    obtain ⟨h3, h4⟩ := mem_inter.1 h1
    obtain ⟨e', k1, k2, k3, k4, _, k6⟩ := S.partner h3 h2
    have k7 : e' ∉ Y := fun h => k4 (one e' (mem_inter.2 ⟨k1, h⟩) e h1)
    have h5 := even_out (blk := blk) (R.sat_L j (S.fl.satB.sdiff T.fl.satB)) T.fl.sat
      (fun s hs => (mem_sdiff.1 hs).2) (T.srv h4 h2).2.2
    have h6 : (R.ex.filter fun x => x ∈ X \ Y ∧ blk x = blk e) = {e'} := by
      ext x
      rw [mem_filter, mem_singleton, mem_sdiff]
      constructor
      · rintro ⟨m1, ⟨m2, m3⟩, m4⟩
        rcases k6 x m2 m1 m4 with rfl | rfl
        · exact absurd h4 m3
        · rfl
      · rintro rfl
        exact ⟨k2, ⟨k1, k7⟩, k3⟩
    rw [h6, card_singleton] at h5
    exact absurd h5 (by decide)
  have h1 := R.sp0 i hsat ⟨s0, mem_inter.2 ⟨h0, h0'⟩⟩ n1
  rw [noex, card_empty] at h1
  obtain ⟨z, hz⟩ : (R.Z (X ∩ Y)).Nonempty := by rw [← card_pos]; omega
  obtain ⟨h2, h3⟩ := R.mem_Z.1 hz
  obtain ⟨h4, h5⟩ := mem_inter.1 h2
  have h6 := one z h2 z.nx (mem_inter.2 ⟨S.closed_in h4 h3, T.closed_in h5 h3⟩)
  exact (R.tree i).irrefl _ ⟨z, (hsat z h2).1, rfl, h6.symm⟩

end Sealed

/-- the three axes -/
def dd (i : Fin 3) : Col := if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)

theorem dd_ne0 : ∀ i, dd i ≠ 0 := by decide
theorem dd_ne : ∀ i, dd i ≠ dd (i + 1) ∧ dd i ≠ dd (i + 2) ∧ dd (i + 1) ≠ dd (i + 2) := by decide

/-- **All three levels fail: the common colouring.** -/
theorem common {X : Fin 3 → Finset (Sd Q)} (h : ∀ i, R.Fl blk i (X i)) :
    ∃ Φ : Trk Q → Col, (R.D blk 0).GoodOn (R.L 0).Adj (R.kd blk 0) ((R.L 0).tks R.all) Φ ∧
      Φ (R.c2 0) = dd 0 ∧ ∀ i, Φ ((R.L 0).tr (R.a i)) = dd i := by
  have S := fun i => sealed_of h i
  have hdis : ∀ i j, i ≠ j → ∀ s ∈ X i, s ∉ X j := fun i j hij =>
    (S i).disj (S j) hij (sealed_a h hij.symm)
  choose φ f1 f2 f3 f4 f5 using fun i =>
    (S i).four (dd_ne0 i) (dd_ne0 _) (dd_ne0 _) (dd_ne i).1 (dd_ne i).2.1 (dd_ne i).2.2
  let ψ : Sd Q → Col := fun s =>
    if h : ∃ i, s ∈ X i then φ h.choose ((R.L h.choose).tr s) else 0
  have hψ : ∀ i, ∀ s ∈ X i, ψ s = φ i ((R.L i).tr s) := by
    intro i s hs
    have h1 : ∃ i, s ∈ X i := ⟨i, hs⟩
    have h2 : ψ s = φ h1.choose ((R.L h1.choose).tr s) := dite_eq_left h1
    have key : ∀ j, s ∈ X j → φ j ((R.L j).tr s) = φ i ((R.L i).tr s) := by
      intro j hj
      have : j = i := by by_contra hne; exact hdis j i hne s hj hs
      subst this; rfl
    rw [h2]; exact key _ h1.choose_spec
  let V : Finset (Sd Q) := univ.filter fun s => ∃ i, s ∈ X i
  have mV : ∀ s, s ∈ V ↔ ∃ i, s ∈ X i := fun s => by simp [V]
  have hV : R.B.Sat V := by
    intro s hs
    obtain ⟨i, hi⟩ := (mV s).1 hs
    obtain ⟨h1, h2, h3⟩ := (h i).satB s hi
    exact ⟨h1, (mV _).2 ⟨i, h2⟩, (mV _).2 ⟨i, h3⟩⟩
  have hV0 := R.sat_L 0 hV
  have lkφ : ∀ i s, φ i ((R.L i).tr (R.B.lk s)) = φ i ((R.L i).tr s) := by
    intro i s
    by_cases hs : s = R.a i ∨ s = R.B.lk (R.a i)
    · rcases hs with rfl | rfl
      · exact (f2 i).trans (f1 i).symm
      · rw [R.B.inv]; exact (f1 i).trans (f2 i).symm
    · have h1 := Body.tr_lk (B := R.L i) s
      rw [L_lk, ite_eq_right hs] at h1
      rw [h1]
  have hop : ∀ s ∈ V, ψ (op s) = ψ s := by
    intro s hs
    obtain ⟨i, hi⟩ := (mV s).1 hs
    rw [hψ i _ ((h i).sat s hi).2.1, hψ i s hi, Body.tr_op]
  have hlk : ∀ s ∈ V, ψ (R.B.lk s) = ψ s := by
    intro s hs
    obtain ⟨i, hi⟩ := (mV s).1 hs
    rw [hψ i _ ((h i).satB s hi).2.2, hψ i s hi, lkφ]
  obtain ⟨Φ0, hΦ0⟩ := exists_lift (B := R.L 0) ψ hV0 hop (by
    intro s hs
    rw [L_lk]
    split_ifs
    · rfl
    · exact hlk s hs)
  have aV : ∀ i, R.a i ∈ V := fun i => (mV _).2 ⟨i, (h i).mem3.1⟩
  have ψa : ∀ i, ψ (R.a i) = dd i := fun i => (hψ i _ (h i).mem3.1).trans (f1 i)
  have ψa' : ψ (R.B.lk (R.a 0)) = dd 0 := (hψ 0 _ (h 0).mem3.2.1).trans (f2 0)
  -- the sum of the colours of a block that has an exit in one of the sets
  have hsum : ∀ Φ : Trk Q → Col, (∀ s ∈ V, Φ ((R.L 0).tr s) = ψ s) → ∀ x ∈ V, x ∈ R.ex →
      (R.D blk 0).S Φ (blk x) ≠ 0 := by
    intro Φ hΦ x hx hxe
    obtain ⟨i, hi⟩ := (mV x).1 hx
    obtain ⟨Φi, h1⟩ := exists_lift (B := R.L i) (fun s => Φ ((R.L 0).tr s)) (sat_all i)
      (fun s _ => by rw [Body.tr_op]) (by
        intro s _
        rw [L_lk]
        split_ifs
        · rfl
        · by_cases hs : s = R.a 0 ∨ s = R.B.lk (R.a 0)
          · have e1 := hΦ _ (aV 0)
            have e2 := hΦ _ (hV _ (aV 0)).2.2
            rcases hs with rfl | rfl
            · rw [e1, e2, ψa, ψa']
            · rw [R.B.inv, e1, e2, ψa, ψa']
          · have h1 := Body.tr_lk (B := R.L 0) s
            rw [L_lk, ite_eq_right hs] at h1
            rw [h1])
    have h2 : (R.D blk 0).S Φ (blk x) = (R.D blk i).S Φi (blk x) := by
      unfold Occ.S
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy1 : y ∈ R.ex := (mem_filter.1 hy).1
      exact (h1 y (mem_filter.2 ⟨mem_univ _, (R.hex y hy1).2⟩)).symm
    rw [h2, Occ.S_eq]
    have h3 : ∑ t ∈ (R.D blk i).supp (blk x), Φi t = ∑ t ∈ (R.D blk i).supp (blk x), φ i t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨s, hs, rfl⟩ := mem_image.1 (((S i).srv hi hxe).2.2 ht)
      rw [h1 s (mem_filter.2 ⟨mem_univ _, ((h i).sat s hs).1⟩), hΦ s ((mV s).2 ⟨i, hs⟩), hψ i s hs]
    rw [h3]
    exact f5 i x hi hxe
  have hsub : (R.L 0).tks V ⊆ (R.L 0).tks R.all := image_subset_image fun s hs =>
    mem_filter.2 ⟨mem_univ _, (hV s hs).1⟩
  -- the colouring of the three sets
  have good0 : (R.D blk 0).GoodOn (R.L 0).Adj (R.kd blk 0) ((R.L 0).tks V) Φ0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      obtain ⟨i, hi⟩ := (mV s).1 hs
      rw [hΦ0 s hs, hψ i s hi]
      exact f3 i _ (mem_image_of_mem _ hi)
    · intro t ht u hu htu
      obtain ⟨s, hs, rfl, rfl⟩ := htu
      have h1 := hV0.mem_tks.1 ht
      have h2 := hV0.mem_tks.1 hu
      rw [hΦ0 s h1, hΦ0 _ h2]
      obtain ⟨i, hi⟩ := (mV s).1 h1
      obtain ⟨j, hj⟩ := (mV _).1 h2
      have hij : i = j := by
        by_contra hne
        obtain ⟨z, hz, hz1⟩ := R.cs s.1 hs
        rcases same_dir (s := s) (t := z) hz with (h3 | h3) | (h3 | h3)
        · have h4 := (S i).closed_in (h3 ▸ hi) hz1
          rw [h3] at h4
          exact hdis i j hne _ h4 hj
        · have h4 := (S i).closed_in (h3 ▸ (h i).sat.op_iff.2 hi) hz1
          rw [h3, ← op_nx] at h4
          exact hdis i j hne _ ((h i).sat.op_iff.1 h4) hj
        · have h4 := (S j).closed_in (h3 ▸ hj) hz1
          rw [h3, nx_nx] at h4
          exact hdis i j hne _ hi ((h j).sat.op_iff.1 h4)
        · have h4 := (S j).closed_in (h3 ▸ (h j).sat.op_iff.2 hj) hz1
          rw [h3, ← op_nx, nx_nx, op_op] at h4
          exact hdis i j hne _ hi h4
      subst hij
      rw [hψ i s hi, hψ i _ hj]
      exact f4 i _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) ⟨s, hs, rfl, rfl⟩
    · intro b
      by_cases hsk : R.kd blk 0 b = .skip
      · rw [hsk]; trivial
      have hkd : R.kd blk 0 b = (R.D blk 0).kind0 b := by
        unfold kd; rw [ite_eq_left (kd_even hsk)]
      rw [hkd]
      unfold Occ.kind0
      by_cases hs : ((R.D blk 0).supp b).Nonempty
      · rw [ite_eq_left hs]
        intro _ h2
        obtain ⟨t, ht⟩ := hs
        obtain ⟨x, k1, k2, k3⟩ := (R.D blk 0).exists_of_mem_supp ht
        have k4 : (R.L 0).tr x = t := k2
        have k3 : blk x = b := k3
        have := hsum Φ0 hΦ0 x (hV0.mem_tks.1 (k4 ▸ h2 ht)) k1
        rwa [k3, Occ.S_eq] at this
      · rw [ite_eq_right hs]
        rintro ⟨t, ht⟩
        exfalso
        obtain ⟨h1, h2⟩ := mem_inter.1 ht
        obtain ⟨x, k1, k2, k3⟩ := (R.D blk 0).exists_of_mem_dbl h1
        have k4 : (R.L 0).tr x = t := k2
        have k3 : blk x = b := k3
        have := hsum Φ0 hΦ0 x (hV0.mem_tks.1 (k4 ▸ h2)) k1
        rw [k3, Occ.S_eq, not_nonempty_iff_eq_empty.1 hs] at this
        exact this Finset.sum_empty
  obtain ⟨Φ, g1, g2⟩ := (R.D blk 0).greedy (fun t u h => h.symm) (Body.Tree.irrefl (B := R.L 0) (R.tree 0)) hsub good0 (by
    intro Z hZ1 hZ2 hne
    by_contra hc
    push Not at hc
    obtain ⟨W, hWa, hW, rfl⟩ := Body.exists_sides (sat_all (R := R) 0) hZ2
    have hVW : V ⊆ W := fun s hs => hW.mem_tks.1 (hZ1 (mem_image_of_mem _ hs))
    have a0 : R.a 0 ∉ W \ V := fun h => (mem_sdiff.1 h).2 (aV 0)
    have hB : R.B.Sat (W \ V) := R.sat_of_L 0 (hW.sdiff hV0)
      ⟨fun h => absurd h a0, fun h => absurd (hV _ (aV 0)).2.2 (mem_sdiff.1 h).2⟩
    have hne' : (W \ V).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hne (subset_antisymm (image_subset_image h) hZ1)
    have g := gl (blk := blk) 0 hB hW sdiff_subset hne' a0
      (fun h1 => (mem_sdiff.1 h1).2 ((mV _).2 ⟨0, (h 0).mem3.2.2⟩)) (by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
        have h3 := hc _ (mem_image_of_mem _ h1) fun h4 => h2 (hV0.mem_tks.1 h4)
        have h4 : (((R.L 0).tks W).filter ((R.L 0).Adj ((R.L 0).tr s))).card ≤
            (((R.L 0).tks W).filter (R.AdjP 0 ((R.L 0).tr s))).card :=
          card_le_card fun u hu => mem_filter.2 ⟨(mem_filter.1 hu).1, Or.inl (mem_filter.1 hu).2⟩
        unfold kk rl
        omega)
    have g3 : (R.bd (W \ V) W).card = 0 := R.bd_empty fun s hs hs1 hs2 => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
      have h3 : s.nx ∈ V := by by_contra h3; exact hs2 (mem_sdiff.2 ⟨hs1, h3⟩)
      obtain ⟨z, hz, hz1⟩ := R.cs s.1 (hB s hs).1
      refine ⟨z, hz, hz1, ?_⟩
      obtain ⟨j, hj⟩ := (mV _).1 h3
      rcases same_dir (s := s) (t := z) hz with (h3 | h3) | (h3 | h3)
      · rw [h3]; exact hs
      · rw [h3]; exact hB.op_iff.2 hs
      · have h4 := (S j).closed_in (h3 ▸ hj) hz1
        rw [h3, nx_nx] at h4
        exact absurd ((mV _).2 ⟨j, (h j).sat.op_iff.1 h4⟩) h2
      · have h4 := (S j).closed_in (h3 ▸ (h j).sat.op_iff.2 hj) hz1
        rw [h3, ← op_nx, nx_nx, op_op] at h4
        exact absurd ((mV _).2 ⟨j, h4⟩) h2
    omega)
  have g4 : ∀ s ∈ V, Φ ((R.L 0).tr s) = ψ s := fun s hs => by
    rw [g2 _ (mem_image_of_mem _ hs), hΦ0 s hs]
  exact ⟨Φ, g1, (g4 _ (hV _ (aV 0)).2.2).trans ψa', fun i => (g4 _ (aV i)).trans (ψa i)⟩

/-- **The colouring part of Proposition R.** -/
theorem mixed (hl : ∀ i, R.c1 i ≠ R.c2 i) :
    (∃ i φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks R.all) φ) ∨
    ∃ Φ : Trk Q → Col, (R.D blk 0).GoodOn (R.L 0).Adj (R.kd blk 0) ((R.L 0).tks R.all) Φ ∧
      Φ (R.c2 0) = dd 0 ∧ ∀ i, Φ ((R.L 0).tr (R.a i)) = dd i := by
  by_cases h : ∃ i φ, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks R.all) φ
  · exact Or.inl h
  right
  push Not at h
  choose X hX using fun i => exists_fl (blk := blk) (hl i) (by push Not; exact h i)
  exact common hX

/-- Without the further edges every level can be coloured. -/
theorem plain (i : Fin 3) :
    ∃ φ, (R.D blk i).GoodOn (R.L i).Adj (R.kd blk i) ((R.L i).tks R.all) φ := by
  obtain ⟨φ, h, _⟩ := (R.D blk i).greedy (k := R.kd blk i) (fun t u h => h.symm) (Body.Tree.irrefl (B := R.L i) (R.tree i))
    (empty_subset ((R.L i).tks R.all)) ((R.D blk i).goodOn_empty _ _ 0) (by
    intro Z _ hZ hne
    by_contra hc
    push Not at hc
    obtain ⟨W, hWa, hW, rfl⟩ := Body.exists_sides (sat_all (R := R) i) hZ
    have hne' : W.Nonempty := by
      rw [← ne_empty_iff_nonempty]; rintro rfl; exact hne rfl
    have h1 := Finset.sum_le_sum fun t ht => Nat.succ_le_of_lt (hc t ht (notMem_empty _))
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h1
    have h2 := Body.sum_dg hW hW
    have h3 := rel_sum' (blk := blk) i hW W
    unfold rl at h3
    have h4 := Body.ends_le (B := R.L i) W
    rw [en_L] at h4
    have h5 := R.sp i hW hne'
    have h6 := R.zb hW.ops hW.ops Subset.rfl fun s hs => (hW s hs).1
    have h7 : (R.bd W W).card = 0 := R.bd_empty fun s _ h1 h2 => absurd h1 h2
    omega)
  exact ⟨φ, h⟩

end Ring
end RightAngle
