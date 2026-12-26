module

public import RightAngle.RingK4

/-! # The three sealed sets are disjoint; their colourings together, extended to all tracks

`Fail3`: all three levels fail; then every colouring with the explicit axes `ax3` on the three sets is
good (`Fail3.good`) and goes on to all tracks (`Fail3.hk`). `mixed`: some level can be coloured, or there
is a colouring at level 0 in which the ring tracks through `a 0`, `a 1`, `a 2` have the three axes. -/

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
theorem disj {i j : Fin 3} {X Y : Finset (Sd Q)} (S : R.Sealed blk i X)
    (hE : Occ.Exc4 (R.Hh i) (R.D4 blk i X) ((R.L i).tks X)) (T : R.Sealed blk j Y)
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
    exact two_out hE.card S.c1U S.c2U S.rU S.fl.loop S.rr_c1.symm (rr_ne i).symm
      (mem_image_of_mem _ (mem_inter.1 hs1).1) (mem_image_of_mem _ (mem_inter.1 ht1).1)
      (key s hs1 _ n1) (key s hs1 _ n2) (key s hs1 _ n3) (key t ht1 _ n1) (key t ht1 _ n2)
      (key t ht1 _ n3)
  -- no exit in the intersection
  have noex : R.E (X ∩ Y) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨h1, h2⟩ := R.mem_E.1 he
    obtain ⟨h3, h4⟩ := mem_inter.1 h1
    obtain ⟨e', k1, k2, k3, k4, _, k6⟩ := S.partner hE h3 h2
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

variable (R) in
/-- the axis of the side `s` of the `i`-th set: `dd i` on both halves of the ring track, the next one on
the track of the third side, the last one on the fourth track -/
def ax3 (i : Fin 3) (s : Sd Q) : Col := R.phi4 i (dd i) (dd (i + 1)) (dd (i + 2)) ((R.L i).tr s)

theorem ax3_a (i : Fin 3) : R.ax3 i (R.a i) = dd i := phi4_c1 i _ _ _
theorem ax3_lk (i : Fin 3) : R.ax3 i (R.B.lk (R.a i)) = dd i := phi4_c2 i _ _ _

/-- the sides of the three sets -/
def un3 (X : Fin 3 → Finset (Sd Q)) : Finset (Sd Q) := univ.filter fun s => ∃ i, s ∈ X i

theorem mem_un3 {X : Fin 3 → Finset (Sd Q)} {s : Sd Q} : s ∈ un3 X ↔ ∃ i, s ∈ X i := by simp [un3]

/-- all three levels fail -/
structure Fail3 (R : Ring Q) (blk : Sd Q → β) (X : Fin 3 → Finset (Sd Q)) : Prop where
  fl : ∀ i, R.Fl blk i (X i)
  exc : ∀ i, Occ.Exc4 (R.Hh i) (R.D4 blk i (X i)) ((R.L i).tks (X i))

namespace Fail3
variable {X : Fin 3 → Finset (Sd Q)} (F : R.Fail3 blk X)
include F

theorem sld (i : Fin 3) : R.Sealed blk i (X i) := sealed_of F.fl i

theorem dis {i j : Fin 3} (hij : i ≠ j) : ∀ s ∈ X i, s ∉ X j :=
  (F.sld i).disj (F.exc i) (F.sld j) hij (sealed_a F.fl hij.symm)

/-- the axes on the tracks of one set -/
theorem four (i : Fin 3) :
    (∀ t ∈ (R.L i).tks (X i), R.phi4 i (dd i) (dd (i + 1)) (dd (i + 2)) t ≠ 0) ∧
      (∀ t ∈ (R.L i).tks (X i), ∀ u ∈ (R.L i).tks (X i), (R.L i).Adj t u →
        R.phi4 i (dd i) (dd (i + 1)) (dd (i + 2)) t ≠ R.phi4 i (dd i) (dd (i + 1)) (dd (i + 2)) u) ∧
      ∀ x ∈ X i, x ∈ R.ex →
        ∑ t ∈ (R.D blk i).supp (blk x), R.phi4 i (dd i) (dd (i + 1)) (dd (i + 2)) t ≠ 0 :=
  (F.sld i).four (F.exc i) (dd_ne0 i) (dd_ne0 _) (dd_ne0 _) (dd_ne i).1 (dd_ne i).2.1 (dd_ne i).2.2

theorem sat : R.B.Sat (un3 X) := by
  intro s hs
  obtain ⟨i, hi⟩ := mem_un3.1 hs
  obtain ⟨h1, h2, h3⟩ := (F.fl i).satB s hi
  exact ⟨h1, mem_un3.2 ⟨i, h2⟩, mem_un3.2 ⟨i, h3⟩⟩

theorem tks_sub (j : Fin 3) : (R.L j).tks (un3 X) ⊆ (R.L j).tks R.all := image_subset_image fun s hs =>
  mem_filter.2 ⟨mem_univ _, (F.sat s hs).1⟩

theorem aV (i : Fin 3) : R.a i ∈ un3 X := mem_un3.2 ⟨i, (F.fl i).mem3.1⟩

theorem ax_lk {i : Fin 3} (s : Sd Q) : R.ax3 i (R.B.lk s) = R.ax3 i s := by
  by_cases hs : s = R.a i ∨ s = R.B.lk (R.a i)
  · rcases hs with rfl | rfl
    · exact (ax3_lk i).trans (ax3_a i).symm
    · rw [R.B.inv]; exact (ax3_a i).trans (ax3_lk i).symm
  · have h1 := Body.tr_lk (B := R.L i) s
    rw [L_lk, ite_eq_right hs] at h1
    unfold ax3
    rw [h1]

/-- the axes of the three sets are constant on the tracks of level 0 -/
theorem lift : ∃ Φ : Trk Q → Col, ∀ i, ∀ s ∈ X i, Φ ((R.L 0).tr s) = R.ax3 i s := by
  let ψ : Sd Q → Col := fun s => if h : ∃ i, s ∈ X i then R.ax3 h.choose s else 0
  have hψ : ∀ i, ∀ s ∈ X i, ψ s = R.ax3 i s := by
    intro i s hs
    have h1 : ∃ i, s ∈ X i := ⟨i, hs⟩
    have h2 : ψ s = R.ax3 h1.choose s := dite_eq_left h1
    have key : ∀ j, s ∈ X j → R.ax3 j s = R.ax3 i s := by
      intro j hj
      have : j = i := by by_contra hne; exact F.dis hne s hj hs
      rw [this]
    rw [h2]; exact key _ h1.choose_spec
  have hop : ∀ s ∈ un3 X, ψ (op s) = ψ s := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_un3.1 hs
    rw [hψ i _ ((F.fl i).sat s hi).2.1, hψ i s hi]
    unfold ax3
    rw [Body.tr_op]
  have hlk : ∀ s ∈ un3 X, ψ (R.B.lk s) = ψ s := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_un3.1 hs
    rw [hψ i _ ((F.fl i).satB s hi).2.2, hψ i s hi, F.ax_lk]
  obtain ⟨Φ, hΦ⟩ := exists_lift (B := R.L 0) ψ (R.sat_L 0 F.sat) hop (by
    intro s hs
    rw [L_lk]
    split_ifs
    · rfl
    · exact hlk s hs)
  exact ⟨Φ, fun i s hs => (hΦ s (mem_un3.2 ⟨i, hs⟩)).trans (hψ i s hs)⟩

/-- two sides on one track of level 0 have one axis -/
theorem same {i j : Fin 3} {s t : Sd Q} (hs : s ∈ X i) (ht : t ∈ X j)
    (h : (R.L 0).tr s = (R.L 0).tr t) : R.ax3 i s = R.ax3 j t := by
  obtain ⟨Φ, hΦ⟩ := F.lift
  rw [← hΦ i s hs, ← hΦ j t ht, h]

section
variable {Φ : Trk Q → Col} (hΦ : ∀ i, ∀ s ∈ X i, Φ ((R.L 0).tr s) = R.ax3 i s)
include hΦ

/-- the axis of the ring track at `a i` -/
theorem at_a (i : Fin 3) : Φ ((R.L 0).tr (R.a i)) = dd i :=
  (hΦ i _ (F.fl i).mem3.1).trans (ax3_a i)

theorem at_c2 : Φ (R.c2 0) = dd 0 := (hΦ 0 _ (F.fl 0).mem3.2.1).trans (ax3_lk 0)

/-- The sum of the colours of a block that has an exit in one of the sets is not 0. -/
theorem sum_ne {x : Sd Q} (hx : x ∈ un3 X) (hxe : x ∈ R.ex) : (R.D blk 0).S Φ (blk x) ≠ 0 := by
  obtain ⟨i, hi⟩ := mem_un3.1 hx
  obtain ⟨Φi, h1⟩ := exists_lift (B := R.L i) (fun s => Φ ((R.L 0).tr s)) (sat_all i)
    (fun s _ => by rw [Body.tr_op]) (by
      intro s _
      rw [L_lk]
      split_ifs
      · rfl
      · by_cases hs : s = R.a 0 ∨ s = R.B.lk (R.a 0)
        · have e1 : Φ ((R.L 0).tr (R.a 0)) = Φ ((R.L 0).tr (R.B.lk (R.a 0))) :=
            (F.at_a hΦ 0).trans (F.at_c2 hΦ).symm
          rcases hs with rfl | rfl
          · exact e1.symm
          · rw [R.B.inv]; exact e1
        · have h1 := Body.tr_lk (B := R.L 0) s
          rw [L_lk, ite_eq_right hs] at h1
          rw [h1])
  have h2 : (R.D blk 0).S Φ (blk x) = (R.D blk i).S Φi (blk x) := by
    unfold Occ.S
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy1 : y ∈ R.ex := (mem_filter.1 hy).1
    exact (h1 y (mem_filter.2 ⟨mem_univ _, (R.hex y hy1).2⟩)).symm
  rw [h2, Occ.S_eq]
  have h3 : ∑ t ∈ (R.D blk i).supp (blk x), Φi t =
      ∑ t ∈ (R.D blk i).supp (blk x), R.phi4 i (dd i) (dd (i + 1)) (dd (i + 2)) t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (((F.sld i).srv hi hxe).2.2 ht)
    rw [h1 s (mem_filter.2 ⟨mem_univ _, ((F.fl i).sat s hs).1⟩), hΦ i s hs]
    rfl
  rw [h3]
  exact (F.four i).2.2 x hi hxe

/-- **The axes of the three sets are a good colouring** of their tracks at level 0. -/
theorem good : (R.D blk 0).GoodOn (R.L 0).Adj (R.kd blk 0) ((R.L 0).tks (un3 X)) Φ := by
  have hV0 := R.sat_L 0 F.sat
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    obtain ⟨i, hi⟩ := mem_un3.1 hs
    rw [hΦ i s hi]
    exact (F.four i).1 _ (mem_image_of_mem _ hi)
  · intro t ht u hu htu
    obtain ⟨s, hs, rfl, rfl⟩ := htu
    have h1 := hV0.mem_tks.1 ht
    have h2 := hV0.mem_tks.1 hu
    obtain ⟨i, hi⟩ := mem_un3.1 h1
    obtain ⟨j, hj⟩ := mem_un3.1 h2
    have hij : i = j := by
      by_contra hne
      obtain ⟨z, hz, hz1⟩ := R.cs s.1 hs
      rcases same_dir (s := s) (t := z) hz with (h3 | h3) | (h3 | h3)
      · have h4 := (F.sld i).closed_in (h3 ▸ hi) hz1
        rw [h3] at h4
        exact F.dis hne _ h4 hj
      · have h4 := (F.sld i).closed_in (h3 ▸ (F.fl i).sat.op_iff.2 hi) hz1
        rw [h3, ← op_nx] at h4
        exact F.dis hne _ ((F.fl i).sat.op_iff.1 h4) hj
      · have h4 := (F.sld j).closed_in (h3 ▸ hj) hz1
        rw [h3, nx_nx] at h4
        exact F.dis hne _ hi ((F.fl j).sat.op_iff.1 h4)
      · have h4 := (F.sld j).closed_in (h3 ▸ (F.fl j).sat.op_iff.2 hj) hz1
        rw [h3, ← op_nx, nx_nx, op_op] at h4
        exact F.dis hne _ hi h4
    subst hij
    rw [hΦ i s hi, hΦ i _ hj]
    exact (F.four i).2.1 _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) ⟨s, hs, rfl, rfl⟩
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
      have := F.sum_ne hΦ (x := x) (hV0.mem_tks.1 (k4 ▸ h2 ht)) k1
      rwa [k3, Occ.S_eq] at this
    · rw [ite_eq_right hs]
      rintro ⟨t, ht⟩
      exfalso
      obtain ⟨h1, h2⟩ := mem_inter.1 ht
      obtain ⟨x, k1, k2, k3⟩ := (R.D blk 0).exists_of_mem_dbl h1
      have k4 : (R.L 0).tr x = t := k2
      have k3 : blk x = b := k3
      have := F.sum_ne hΦ (x := x) (hV0.mem_tks.1 (k4 ▸ h2)) k1
      rw [k3, Occ.S_eq, not_nonempty_iff_eq_empty.1 hs] at this
      exact this Finset.sum_empty

end

/-- **The condition for the refill**: outside the three sets some track has at most two conditions. -/
theorem hk (Z : Finset (Trk Q)) (hZ1 : (R.L 0).tks (un3 X) ⊆ Z) (hZ2 : Z ⊆ (R.L 0).tks R.all)
    (hne : Z ≠ (R.L 0).tks (un3 X)) : ∃ t ∈ Z, t ∉ (R.L 0).tks (un3 X) ∧
      (Z.filter ((R.L 0).Adj t)).card + ((R.D blk 0).rel (R.kd blk 0) Z t).card ≤ 2 := by
  have hV := F.sat
  have hV0 := R.sat_L 0 hV
  by_contra hc
  push Not at hc
  obtain ⟨W, hWa, hW, rfl⟩ := Body.exists_sides (sat_all (R := R) 0) hZ2
  have hVW : un3 X ⊆ W := fun s hs => hW.mem_tks.1 (hZ1 (mem_image_of_mem _ hs))
  have a0 : R.a 0 ∉ W \ un3 X := fun h => (mem_sdiff.1 h).2 (F.aV 0)
  have hB : R.B.Sat (W \ un3 X) := R.sat_of_L 0 (hW.sdiff hV0)
    ⟨fun h => absurd h a0, fun h => absurd (hV _ (F.aV 0)).2.2 (mem_sdiff.1 h).2⟩
  have hne' : (W \ un3 X).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => hne (subset_antisymm (image_subset_image h) hZ1)
  have g := gl (blk := blk) 0 hB hW sdiff_subset hne' a0
    (fun h1 => (mem_sdiff.1 h1).2 (mem_un3.2 ⟨0, (F.fl 0).mem3.2.2⟩)) (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
      have h3 := hc _ (mem_image_of_mem _ h1) fun h4 => h2 (hV0.mem_tks.1 h4)
      have h4 : (((R.L 0).tks W).filter ((R.L 0).Adj ((R.L 0).tr s))).card ≤
          (((R.L 0).tks W).filter (R.AdjP 0 ((R.L 0).tr s))).card :=
        card_le_card fun u hu => mem_filter.2 ⟨(mem_filter.1 hu).1, Or.inl (mem_filter.1 hu).2⟩
      unfold kk rl
      omega)
  have g3 : (R.bd (W \ un3 X) W).card = 0 := R.bd_empty fun s hs hs1 hs2 => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
    have h3 : s.nx ∈ un3 X := by by_contra h3; exact hs2 (mem_sdiff.2 ⟨hs1, h3⟩)
    obtain ⟨z, hz, hz1⟩ := R.cs s.1 (hB s hs).1
    refine ⟨z, hz, hz1, ?_⟩
    obtain ⟨j, hj⟩ := mem_un3.1 h3
    rcases same_dir (s := s) (t := z) hz with (h3 | h3) | (h3 | h3)
    · rw [h3]; exact hs
    · rw [h3]; exact hB.op_iff.2 hs
    · have h4 := (F.sld j).closed_in (h3 ▸ hj) hz1
      rw [h3, nx_nx] at h4
      exact absurd (mem_un3.2 ⟨j, (F.fl j).sat.op_iff.1 h4⟩) h2
    · have h4 := (F.sld j).closed_in (h3 ▸ (F.fl j).sat.op_iff.2 hj) hz1
      rw [h3, ← op_nx, nx_nx, op_op] at h4
      exact absurd (mem_un3.2 ⟨j, h4⟩) h2
  omega

end Fail3

/-- **All three levels fail: the common colouring.** -/
theorem common {X : Fin 3 → Finset (Sd Q)} (F : R.Fail3 blk X) :
    ∃ Φ : Trk Q → Col, (R.D blk 0).GoodOn (R.L 0).Adj (R.kd blk 0) ((R.L 0).tks R.all) Φ ∧
      Φ (R.c2 0) = dd 0 ∧ ∀ i, Φ ((R.L 0).tr (R.a i)) = dd i := by
  obtain ⟨Φ0, h0⟩ := F.lift
  obtain ⟨Φ, g1, g2⟩ := (R.D blk 0).greedy (fun t u h => h.symm)
    (Body.Tree.irrefl (B := R.L 0) (R.tree 0)) (F.tks_sub 0) (F.good h0) F.hk
  have h1 : ∀ i, ∀ s ∈ X i, Φ ((R.L 0).tr s) = R.ax3 i s := fun i s hs => by
    rw [g2 _ (mem_image_of_mem _ (mem_un3.2 ⟨i, hs⟩)), h0 i s hs]
  exact ⟨Φ, g1, F.at_c2 h1, F.at_a h1⟩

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
  have hF : ∀ i, R.Fl blk i (X i) := fun i => (hX i).toFl
  exact common ⟨hF, fun i => (sealed_of hF i).exc_of (hX i).no⟩

/-- Without the further edges some track of every set has at most two conditions. -/
theorem plain_hk (i : Fin 3) (Z : Finset (Trk Q)) (_ : ∅ ⊆ Z) (hZ : Z ⊆ (R.L i).tks R.all) (hne : Z ≠ ∅) :
    ∃ t ∈ Z, t ∉ (∅ : Finset (Trk Q)) ∧
      (Z.filter ((R.L i).Adj t)).card + ((R.D blk i).rel (R.kd blk i) Z t).card ≤ 2 := by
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
  omega

/-- Without the further edges every level can be coloured. -/
theorem plain (i : Fin 3) :
    ∃ φ, (R.D blk i).GoodOn (R.L i).Adj (R.kd blk i) ((R.L i).tks R.all) φ := by
  obtain ⟨φ, h, _⟩ := (R.D blk i).greedy (k := R.kd blk i) (fun t u h => h.symm)
    (Body.Tree.irrefl (B := R.L i) (R.tree i)) (empty_subset ((R.L i).tks R.all))
    ((R.D blk i).goodOn_empty _ _ 0) (plain_hk i)
  exact ⟨φ, h⟩

end Ring
end RightAngle
