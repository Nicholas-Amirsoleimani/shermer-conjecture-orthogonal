module

public import RightAngle.RingLink

/-! # If all three levels fail, the three sets are sealed

`Fl.sealed`: no `X i` contains another `a j`; nothing is lost; no closed side of `X i` has its other
direction outside. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace Ring
open Body (Trk)
variable {Q β : Type*} [Fintype Q] {R : Ring Q} {blk : Sd Q → β}

/-- A track inside a set without `a j`, `a k` is the same at the levels `j` and `k`. -/
theorem tk_le {j k : Fin 3} {Y : Finset (Sd Q)} (hY : R.B.Sat Y) (hj : R.a j ∉ Y) (hk : R.a k ∉ Y)
    {o : Sd Q} (ho : o ∈ Y) : (R.L k).tk o ⊆ (R.L j).tk o := by
  have h1 : (R.L k).Sat (Y ∩ (R.L j).tk o) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
    have h2 := Body.sat_tk (B := R.L j) (s := o) (hY o ho).1 x hx2
    have e1 : ∀ m, R.a m ∉ Y → (R.L m).lk x = R.B.lk x := by
      intro m hm
      rw [L_lk, ite_eq_right]
      rintro (rfl | rfl)
      · exact hm hx1
      · exact hm (hY.lk_iff.1 hx1)
    refine ⟨h2.1, mem_inter.2 ⟨(hY x hx1).2.1, h2.2.1⟩, mem_inter.2 ⟨?_, ?_⟩⟩
    · rw [e1 k hk]; exact (hY x hx1).2.2
    · rw [e1 k hk, ← e1 j hj]; exact h2.2.2
  exact (h1.tk_sub (mem_inter.2 ⟨ho, Body.self_tk o⟩)).trans inter_subset_right

theorem tk_congr {j k : Fin 3} {Y : Finset (Sd Q)} (hY : R.B.Sat Y) (hj : R.a j ∉ Y)
    (hk : R.a k ∉ Y) {o : Sd Q} (ho : o ∈ Y) : (R.L k).tk o = (R.L j).tk o :=
  subset_antisymm (tk_le hY hj hk ho) (tk_le hY hk hj ho)

theorem supp_congr {j k : Fin 3} {Y : Finset (Sd Q)} (hY : R.B.Sat Y) (hj : R.a j ∉ Y)
    (hk : R.a k ∉ Y) {o : Sd Q} (ho : o ∈ Y) (b : β) :
    (R.L k).tr o ∈ (R.D blk k).supp b ↔ (R.L j).tr o ∈ (R.D blk j).supp b := by
  rw [Occ.mem_supp, Occ.mem_supp]
  have h1 : (R.D blk k).cnt b ((R.L k).tr o) = (R.D blk j).cnt b ((R.L j).tr o) := by
    unfold Occ.cnt
    congr 1
    refine filter_congr fun e _ => ?_
    have h2 : (R.L k).tr e = (R.L k).tr o ↔ (R.L j).tr e = (R.L j).tr o := by
      rw [Body.tr_eq, Body.tr_eq, tk_congr hY hj hk ho]
    exact and_congr_left fun _ => h2
  rw [h1]

namespace Fl
variable {j : Fin 3} {X' : Finset (Sd Q)} (h' : R.Fl blk j X')
include h'

theorem arm_supp {o : Sd Q} (ho : o ∈ X') (hoa : o ∈ R.arm j) (hox : o ∈ R.ex) (k : Fin 3) :
    (R.L k).tr o ∈ (R.D blk k).supp (blk o) := by
  have h1 := served (h'.sat.inter (R.sat_L j (R.armS j))) h'.arm_df (mem_inter.2 ⟨ho, hoa⟩) hox
  exact (supp_congr (R.armS j) (R.arma j j) (R.arma j k) hoa _).2 h1.2.2.1

/-- An exit that is served pulls the arm exit of its block in. -/
theorem pull {o o' : Sd Q} (ho : o ∈ X') (hoa : o ∈ R.arm j) (hox : o ∈ R.ex) (hox' : o' ∈ R.ex)
    (hb : blk o = blk o') {k : Fin 3} {Y W : Finset (Sd Q)} (hY : (R.L k).Sat Y)
    (hW : (R.L k).Sat W) (hd : R.df blk k Y W = 0) (ho' : o' ∈ Y) : o ∈ W := by
  have h1 := (served hY hd ho' hox').2.2.2
  rw [← hb] at h1
  exact hW.mem_tks.1 (h1 (h'.arm_supp ho hoa hox k))

theorem unsv {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl blk i X) (hij : i ≠ j) {o o' : Sd Q}
    (ho : o ∈ X') (hoa : o ∈ R.arm j) (hox : o ∈ R.ex) (hox' : o' ∈ R.ex) (hb : blk o = blk o')
    (hX : o' ∈ X) : o' ∈ R.uns blk i X X := by
  refine mem_uns.2 ⟨⟨hX, hox'⟩, fun h1 => ?_⟩
  have h2 := h'.arm_supp ho hoa hox i
  have h3 := (R.D blk i).mem_rel.1 h1
  rw [← hb] at h3
  have h4 : R.kd blk i (blk o) = .sum := by
    have h5 : R.kd blk i (blk o) ≠ .skip := fun h5 => by rw [h5] at h3; exact h3
    unfold kd at h5 ⊢
    by_cases h6 : Even ((R.D blk i).bs (blk o))
    · rw [ite_eq_left h6]; unfold Occ.kind0; rw [ite_eq_left ⟨_, h2⟩]
    · rw [ite_eq_right h6] at h5; exact absurd rfl h5
  rw [h4] at h3
  exact h.no_arm hij o (h.sat.mem_tks.1 (h3.2 h2)) hoa

/-- the part of `X'` outside `X` and the arm -/
theorem satF {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl blk i X) :
    R.B.Sat ((X' \ X) \ R.arm j) := (h'.satB.sdiff h.satB).sdiff (R.armS j)

theorem mem_side {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl blk i X) (ha : R.a j ∈ X) {s : Sd Q}
    (h1 : s ∈ (X' \ X) \ R.arm j) : s.nx ∉ R.arm j := by
  intro h2
  obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
  have h5 := R.armQ j s.nx h2 (by rw [nx_nx]; exact fun h5 => h4 ((R.armS j).op_iff.1 h5))
  rcases same_dir (s := R.a j) (t := s) h5 with (rfl | rfl) | (rfl | rfl)
  · exact (mem_sdiff.1 h3).2 ha
  · exact (mem_sdiff.1 h3).2 (h.sat.op_iff.2 ha)
  · exact h4 (R.armn j)
  · exact h4 ((R.armS j).op_iff.2 (R.armn j))

theorem bdF {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl blk i X) (ha : R.a j ∈ X) {q : Q}
    (hq : q ∈ R.bd ((X' \ X) \ R.arm j) X') : ∃ s z : Sd Q, s.1 = q ∧ s ∈ (X' \ X) \ R.arm j ∧
      s.nx ∈ X ∧ z ∈ R.xt X X ∧ z.1 = q := by
  obtain ⟨s, rfl, h1, h2, h3, h4⟩ := R.mem_bd.1 hq
  have h5 := h'.mem_side h ha h1
  have h6 : s.nx ∈ X := by
    by_contra h6
    exact h3 (mem_sdiff.2 ⟨mem_sdiff.2 ⟨h2, h6⟩, h5⟩)
  have h7 : s ∉ X := (mem_sdiff.1 (mem_sdiff.1 h1).1).2
  obtain ⟨z, hz, hz1⟩ := R.cs s.1 (h'.sat s (mem_sdiff.1 (mem_sdiff.1 h1).1).1).1
  refine ⟨s, z, rfl, h1, h6, R.mem_xt.2 ?_, hz⟩
  have hF := h'.satF h
  rcases same_dir (s := s) (t := z) hz with (rfl | rfl) | (rfl | rfl)
  · exact absurd h1 (h4 _ rfl hz1)
  · exact absurd (hF.op_iff.2 h1) (h4 _ rfl hz1)
  · exact ⟨h6, hz1, by rw [nx_nx]; exact fun h8 => h7 (h.sat.op_iff.1 h8)⟩
  · exact ⟨h.sat.op_iff.2 h6, hz1, by rw [← op_nx, nx_nx, op_op]; exact h7⟩

theorem glF {i : Fin 3} {X : Finset (Sd Q)} (_ : R.Fl blk i X) (ha : R.a j ∈ X)
    {Y : Finset (Sd Q)} (hY : R.B.Sat Y) (hYF : Y ⊆ (X' \ X) \ R.arm j) (hne : Y.Nonempty) :
    (R.xt Y X').card + R.df blk j Y X' + 1 ≤ (R.bd Y X').card := by
  refine gl j hY h'.sat (hYF.trans (sdiff_subset.trans sdiff_subset)) hne ?_ ?_ ?_
  · exact fun h1 => (mem_sdiff.1 (mem_sdiff.1 (hYF h1)).1).2 ha
  · exact fun h1 => (mem_sdiff.1 (hYF h1)).2 (R.armn j)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    exact h'.k3 _ (mem_image_of_mem _ (mem_sdiff.1 (mem_sdiff.1 (hYF hs)).1).1)

theorem F_empty {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl blk i X) (ha : R.a j ∈ X)
    (hx : (R.xt X X).card = 0) {s : Sd Q} (hs : s ∈ X') (hsa : s ∉ R.arm j) : s ∈ X := by
  by_contra hc
  have h1 := h'.glF h ha (h'.satF h) Subset.rfl ⟨s, mem_sdiff.2 ⟨mem_sdiff.2 ⟨hs, hc⟩, hsa⟩⟩
  have h2 : (R.bd ((X' \ X) \ R.arm j) X').card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨_, z, _, _, _, h3, _⟩ := h'.bdF h ha hq
    rw [card_eq_zero] at hx
    rw [hx] at h3
    exact notMem_empty _ h3
  omega

theorem F_card {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl blk i X) (ha : R.a j ∈ X) :
    (R.bd ((X' \ X) \ R.arm j) X').card ≤ (R.xt X X).card := by
  refine (card_le_card (t := (R.xt X X).image Prod.fst) fun q hq => ?_).trans card_image_le
  obtain ⟨_, z, _, _, _, h3, h4⟩ := h'.bdF h ha hq
  exact mem_image.2 ⟨z, h3, h4⟩

end Fl

/-- the case of one open closed side: what `X2` has outside `X1` lies in `X3` -/
theorem sub_lemma {i j k : Fin 3} {X1 X2 X3 : Finset (Sd Q)} (h1 : R.Fl blk i X1)
    (h2 : R.Fl blk j X2) (h3 : R.Fl blk k X3) (hjk : j ≠ k) (hj : R.a j ∈ X1) (hk : R.a k ∈ X1)
    (hx1 : (R.xt X1 X1).card = 1) (hb : 0 < (R.bd ((X3 \ X1) \ R.arm k) X3).card)
    (hx3 : (R.xt ((X3 \ X1) \ R.arm k) X3).card = 0) :
    ∀ s ∈ (X2 \ X1) \ R.arm j, s ∈ X3 := by
  have both : ∀ s ∈ (X2 \ X1) \ R.arm j, s ∈ X3 → s ∈ (X3 \ X1) \ R.arm k := by
    intro s hs hs1
    obtain ⟨hs2, hs3⟩ := mem_sdiff.1 (mem_sdiff.1 hs).1
    exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hs1, hs3⟩, h2.no_arm hjk s hs2⟩
  have s2 := h2.satF h1
  have s3 := h3.satF h1
  by_contra hc
  push Not at hc
  obtain ⟨s0, hs0, hs1⟩ := hc
  have hHs := s2.sdiff h3.satB
  have g5 := h2.glF h1 hj hHs sdiff_subset ⟨s0, mem_sdiff.2 ⟨hs0, hs1⟩⟩
  have g6 : 0 < (R.bd (((X2 \ X1) \ R.arm j) \ X3) X2).card := by omega
  obtain ⟨q, hq⟩ := card_pos.1 g6
  obtain ⟨s, hsq, e1, e2, e3, e4⟩ := R.mem_bd.1 hq
  obtain ⟨e5, e6⟩ := mem_sdiff.1 e1
  obtain ⟨e5a, e5b⟩ := mem_sdiff.1 (mem_sdiff.1 e5).1
  obtain ⟨z, hz, hz1⟩ := R.cs s.1 (h2.sat s e5a).1
  have hz2 : z = s.nx ∨ z = op s.nx := by
    rcases same_dir (s := s) (t := z) hz with (h1 | h1) | h1
    · exact absurd (h1 ▸ e1) (e4 _ (hz.trans hsq) hz1)
    · exact absurd (h1 ▸ hHs.op_iff.2 e1) (e4 _ (hz.trans hsq) hz1)
    · exact h1
  have znx : z.nx = op s ∨ z.nx = s := by
    rcases hz2 with h1 | h1
    · left; rw [h1, nx_nx]
    · right; rw [h1, ← op_nx, nx_nx, op_op]
  by_cases e7 : s.nx ∈ (X2 \ X1) \ R.arm j
  · have e8 : s.nx ∈ X3 := by
      by_contra e8; exact e3 (mem_sdiff.2 ⟨e7, e8⟩)
    have e9 := both _ e7 e8
    have e10 : z ∈ R.xt ((X3 \ X1) \ R.arm k) X3 := by
      refine R.mem_xt.2 ⟨?_, hz1, ?_⟩
      · rcases hz2 with h1 | h1
        · rw [h1]; exact e9
        · rw [h1]; exact s3.op_iff.2 e9
      · rcases znx with h1 | h1
        · rw [h1]; exact fun h8 => e6 (h3.sat.op_iff.1 h8)
        · rw [h1]; exact e6
    have := card_pos.2 ⟨z, e10⟩
    omega
  · have e8 : s.nx ∈ X1 := by
      by_contra e8
      exact e7 (mem_sdiff.2 ⟨mem_sdiff.2 ⟨e2, e8⟩, h2.mem_side h1 hj e5⟩)
    have e10 : z ∈ R.xt X1 X1 := by
      refine R.mem_xt.2 ⟨?_, hz1, ?_⟩
      · rcases hz2 with h1' | h1'
        · rw [h1']; exact e8
        · rw [h1']; exact h1.sat.op_iff.2 e8
      · rcases znx with h1' | h1'
        · rw [h1']; exact fun h8 => e5b (h1.sat.op_iff.1 h8)
        · rw [h1']; exact e5b
    obtain ⟨q', hq'⟩ := card_pos.1 hb
    obtain ⟨s', z', f1, f2, f3, f4, f5⟩ := h3.bdF h1 hk hq'
    have f6 : z' = z := card_le_one.1 hx1.le _ f4 _ e10
    have f7 : s'.1 = s.1 := by rw [f1, ← f5, f6, hz]
    obtain ⟨f8, _⟩ := mem_sdiff.1 f2
    obtain ⟨f9, f10⟩ := mem_sdiff.1 f8
    have g7 : op s ∉ X3 := fun h8 => e6 (h3.sat.op_iff.1 h8)
    have g8 : op s.nx ∈ X1 := h1.sat.op_iff.2 e8
    rcases same_dir (s := s) (t := s') f7 with (h9 | h9) | (h9 | h9)
    · exact e6 (h9 ▸ f9)
    · exact g7 (h9 ▸ f9)
    · exact f10 (h9.symm ▸ e8)
    · exact f10 (h9.symm ▸ g8)

variable {X : Fin 3 → Finset (Sd Q)}

/-- not all `a j` lie in `X i` -/
theorem not_all (h : ∀ i, R.Fl blk i (X i)) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hj : R.a j ∈ X i) (hk : R.a k ∈ X i) : False := by
  have n1 := (h i).num0
  have n2 := R.sp i (h i).sat (h i).ne
  have b1 := bn_le (R.a i ∈ X i)
  have b2 := bn_le (R.B.lk (R.a i) ∈ X i)
  obtain ⟨o, o1, o', o2, o3, o4, o5, o6, o7, _⟩ := (h j).link
  obtain ⟨p, p1, p', p2, p3, p4, p5, p6, p7, _⟩ := (h k).link
  have u1 := uns_le (blk := blk) i (h i).sat (X i)
  by_cases hx : (R.xt (X i) (X i)).card = 0
  · have q1 := (h j).F_empty (h i) hj hx o2 o6
    have q2 := (h k).F_empty (h i) hk hx p2 p6
    have q3 := (h j).unsv (h i) hij o1 o5 o3 o4 o7 q1
    have q4 := (h k).unsv (h i) hik p1 p5 p3 p4 p7 q2
    have q5 : o' ≠ p' := by
      rintro rfl
      have := (h k).pull p1 p5 p3 o3 (p7.trans o7.symm)
        ((h j).sat.inter (R.sat_L j (R.armS j))) (h j).sat (h j).arm_df (mem_inter.2 ⟨o1, o5⟩)
      exact (h j).no_arm hjk p this p5
    have q6 : ({o', p'} : Finset (Sd Q)) ⊆ R.uns blk i (X i) (X i) := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact q3
      · exact q4
    have q7 := card_le_card q6
    rw [card_pair q5] at q7
    omega
  · have hx1 : (R.xt (X i) (X i)).card = 1 := by omega
    have hd : R.df blk i (X i) (X i) = 0 := by omega
    have hu : R.uns blk i (X i) (X i) = ∅ := by rw [← card_eq_zero]; omega
    have q1 : o' ∉ X i := fun q1 => by
      have := (h j).unsv (h i) hij o1 o5 o3 o4 o7 q1
      rw [hu] at this; exact notMem_empty _ this
    have q2 : p' ∉ X i := fun q2 => by
      have := (h k).unsv (h i) hik p1 p5 p3 p4 p7 q2
      rw [hu] at this; exact notMem_empty _ this
    have fj : o' ∈ (X j \ X i) \ R.arm j := mem_sdiff.2 ⟨mem_sdiff.2 ⟨o2, q1⟩, o6⟩
    have fk : p' ∈ (X k \ X i) \ R.arm k := mem_sdiff.2 ⟨mem_sdiff.2 ⟨p2, q2⟩, p6⟩
    have g1 := (h j).glF (h i) hj ((h j).satF (h i)) Subset.rfl ⟨_, fj⟩
    have g2 := (h k).glF (h i) hk ((h k).satF (h i)) Subset.rfl ⟨_, fk⟩
    have g3 := (h j).F_card (h i) hj
    have g4 := (h k).F_card (h i) hk
    -- what lies in `X j` and `X k` but not in `X i` lies outside both arms
    have both : ∀ s ∈ (X j \ X i) \ R.arm j, s ∈ X k → s ∈ (X k \ X i) \ R.arm k := by
      intro s hs hs1
      obtain ⟨hs2, hs3⟩ := mem_sdiff.1 (mem_sdiff.1 hs).1
      exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hs1, hs3⟩, (h j).no_arm hjk s hs2⟩
    have hsub := sub_lemma (h i) (h j) (h k) hjk hj hk hx1 (by omega) (by omega)
    have r1 := both _ fj (hsub _ fj)
    have r2 := (h j).pull o1 o5 o3 o4 o7 (R.sat_L k ((h k).satF (h i))) (h k).sat (by omega) r1
    exact (h k).no_arm hjk.symm o r2 o5

theorem exists_out (h : ∀ i, R.Fl blk i (X i)) (i : Fin 3) : ∃ j, R.a j ∉ X i := by
  have h3 : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨j, k, h1, h2, h3⟩ := h3 i
  by_contra hc
  push Not at hc
  exact not_all h h1 h2 h3 (hc j) (hc k)

/-- the numbers in the sealed case -/
theorem sealed_num (h : ∀ i, R.Fl blk i (X i)) (i : Fin 3) :
    (cr (X i) (X i)).card + 2 = (R.E (X i)).card + (R.Z (X i)).card ∧
      (R.xt (X i) (X i)).card = 0 ∧ R.df blk i (X i) (X i) = 0 ∧
      ∀ t ∈ (R.L i).tks (X i), R.kk blk i (X i) t = 3 := by
  obtain ⟨j, hj⟩ := exists_out h i
  have h1 := R.sp0 j (h i).satB (h i).ne hj
  have h2 := (h i).num0
  refine ⟨by omega, by omega, by omega, fun t ht => ?_⟩
  have h3 := (h i).num ht
  have h4 := (h i).k3 t ht
  omega

theorem sealed_a (h : ∀ i, R.Fl blk i (X i)) {i j : Fin 3} (hij : i ≠ j) : R.a j ∉ X i := by
  intro ha
  obtain ⟨_, h2, h3, _⟩ := sealed_num h i
  obtain ⟨o, o1, o', o2, o3, o4, o5, o6, o7, _⟩ := (h j).link
  have q1 := (h j).F_empty (h i) ha h2 o2 o6
  have q3 := (h j).unsv (h i) hij o1 o5 o3 o4 o7 q1
  have u1 := uns_le (blk := blk) i (h i).sat (X i)
  have := card_pos.2 ⟨_, q3⟩
  omega

end Ring
end RightAngle
