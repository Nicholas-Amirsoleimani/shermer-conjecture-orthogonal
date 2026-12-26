module

public import RightAngle.RingFail
public import RightAngle.Three

/-! # The linking block; the three sets are sealed

`Fl0.link_or`: if every track of `X` has three conditions, then either some even block has an exit in the
arm part and one in the rest, or two colourings of the parts fit after a turn. `FlMin.toFl`: in a smallest
set that cannot be coloured there is such a block. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

theorem ro_add : ∀ a b : Col, ro (a + b) = ro a + ro b := by decide +kernel
theorem ro_zero : ro 0 = 0 := by decide +kernel

/-- the powers of `ro` as homomorphisms -/
def tnH (i : Fin 3) : Col →+ Col :=
  let r : Col →+ Col := ⟨⟨ro, ro_zero⟩, ro_add⟩
  if i = 0 then AddMonoidHom.id _ else if i = 1 then r else r.comp r

theorem tnH_inj (i : Fin 3) {x y : Col} (h : tnH i x = tnH i y) : x = y := by
  fin_cases i
  · exact h
  · exact ro_inj _ _ h
  · exact ro_inj _ _ (ro_inj _ _ h)

theorem tnH_ne (i : Fin 3) {x : Col} (h : x ≠ 0) : tnH i x ≠ 0 := fun h1 =>
  h (tnH_inj i (h1.trans (map_zero _).symm))

theorem ro_hit : ∀ x y : Col, x ≠ 0 → y ≠ 0 → x = y ∨ ro x = y ∨ ro (ro x) = y := by
  decide +kernel

theorem exists_tn {x y : Col} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ i, tnH i x = y := by
  rcases ro_hit x y hx hy with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem col_ne_left {x y : Col} (hy : y ≠ 0) : x + y ≠ x := fun h => hy (by simpa using h)
theorem col_ne_right {x y : Col} (hx : x ≠ 0) : x + y ≠ y := fun h => hx (by simpa using h)

namespace Occ
variable {V ι β : Type*} (D : Occ V ι β)

/-- a block whose tracks in `U` are all in the part `V`, coloured there up to a turn -/
theorem BC_part {k : Kind} (hk : k = .sum ∨ k = .uni 0 ∨ k = .skip) {U W : Finset V} (hWU : W ⊆ U)
    {φ ψ : V → Col} {b : β} (i : Fin 3) (h : D.BC k W φ b) (hψ : ∀ t ∈ W, ψ t = tnH i (φ t))
    (hs : D.supp b ⊆ U → D.supp b ⊆ W) (hd : ∀ t ∈ D.dbl b, t ∈ U → t ∈ W) : D.BC k U ψ b := by
  rcases hk with rfl | rfl | rfl
  · intro h1 h2
    have h3 := hs h2
    rw [Finset.sum_congr rfl fun t ht => hψ t (h3 ht), ← map_sum]
    exact tnH_ne i (h h1 h3)
  · intro h1
    have h2 : D.dbl b ∩ U = D.dbl b ∩ W := by
      ext t; simp only [mem_inter]
      exact ⟨fun h => ⟨h.1, hd t h.1 h.2⟩, fun h => ⟨h.1, hWU h.2⟩⟩
    rw [h2] at h1 ⊢
    obtain ⟨c, h3, h4⟩ := h h1
    refine ⟨tnH i c, tnH_ne i h3, ?_⟩
    rw [← h4]
    congr 1
    refine filter_congr fun t ht => ?_
    rw [hψ t (mem_inter.1 ht).2]
    exact ⟨fun h => tnH_inj i h, fun h => by rw [h]⟩
  · trivial

end Occ

namespace Ring
open Body (Trk)
variable {Q β : Type*} [Fintype Q] {R : Ring Q} {blk : Sd Q → β}

theorem kd_or (i : Fin 3) (b : β) :
    R.kd blk i b = .sum ∨ R.kd blk i b = .uni 0 ∨ R.kd blk i b = .skip := by
  unfold kd Occ.kind0; split_ifs <;> simp

theorem kd_even {i : Fin 3} {b : β} (h : R.kd blk i b ≠ .skip) : Even ((R.D blk i).bs b) := by
  unfold kd at h
  by_contra hc
  rw [ite_eq_right hc] at h
  exact h rfl

theorem bs_eq (i j : Fin 3) (b : β) : (R.D blk i).bs b = (R.D blk j).bs b := rfl

namespace Fl0
variable {i : Fin 3} {X : Finset (Sd Q)} (h : R.Fl0 blk i X)
include h

theorem mem_part {Y : Finset (Sd Q)} (hY : (R.L i).Sat Y) {t : Trk Q} (ht : t ∈ (R.L i).tks X) :
    (t ∈ (R.L i).tks (X ∩ Y) ∧ t ∉ (R.L i).tks (X \ Y)) ∨
      (t ∉ (R.L i).tks (X ∩ Y) ∧ t ∈ (R.L i).tks (X \ Y)) := by
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
  rw [(h.sat.inter hY).mem_tks, (h.sat.sdiff hY).mem_tks, mem_inter, mem_sdiff]
  tauto

/-- **The linking block**, or the colourings of the two parts fit after a turn. -/
theorem link_or {φ χ : Trk Q → Col}
    (hφ : (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks (X ∩ R.arm i)) φ)
    (hχ : (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks (X \ R.arm i)) χ) :
    (∃ o ∈ X, ∃ o' ∈ X, o ∈ R.ex ∧ o' ∈ R.ex ∧ o ∈ R.arm i ∧ o' ∉ R.arm i ∧
      blk o = blk o' ∧ Even ((R.D blk i).bs (blk o))) ∨
    ∃ j, (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks X)
      fun t => if t ∈ (R.L i).tks (X ∩ R.arm i) then tnH j (φ t) else χ t := by
  refine or_iff_not_imp_left.2 fun hc => ?_
  push Not at hc
  obtain ⟨k1, k2, k3⟩ := h.mem3
  have g1 := R.sat_L i (R.armS i)
  have hA := h.sat.inter g1
  have hB := h.sat.sdiff g1
  have sA : (R.L i).tks (X ∩ R.arm i) ⊆ (R.L i).tks X := image_subset_image inter_subset_left
  have sB : (R.L i).tks (X \ R.arm i) ⊆ (R.L i).tks X := image_subset_image sdiff_subset
  have c1A : R.c1 i ∉ (R.L i).tks (X ∩ R.arm i) := fun h1 =>
    R.arma i i (mem_inter.1 (hA.mem_tks.1 h1)).2
  have c2A : R.c2 i ∉ (R.L i).tks (X ∩ R.arm i) := fun h1 =>
    lka_arm i i (mem_inter.1 (hA.mem_tks.1 h1)).2
  have rA : R.rr i ∈ (R.L i).tks (X ∩ R.arm i) := hA.mem_tks.2 (mem_inter.2 ⟨k3, R.armn i⟩)
  have c1U : R.c1 i ∈ (R.L i).tks X := h.sat.mem_tks.2 k1
  have c2U : R.c2 i ∈ (R.L i).tks X := h.sat.mem_tks.2 k2
  have rU := sA rA
  have hpart := fun t (ht : t ∈ (R.L i).tks X) => h.mem_part g1 ht
  have c1B : R.c1 i ∈ (R.L i).tks (X \ R.arm i) := ((hpart _ c1U).resolve_left fun h => c1A h.1).2
  have c2B : R.c2 i ∈ (R.L i).tks (X \ R.arm i) := ((hpart _ c2U).resolve_left fun h => c2A h.1).2
  have n0 : χ (R.c1 i) ≠ χ (R.c2 i) := hχ.prop _ c1B _ c2B (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨j, hj⟩ := exists_tn (hφ.ne0 _ rA) (col_add_ne_zero.2 n0)
  let ψ : Trk Q → Col := fun t => if t ∈ (R.L i).tks (X ∩ R.arm i) then tnH j (φ t) else χ t
  have ψA : ∀ t ∈ (R.L i).tks (X ∩ R.arm i), ψ t = tnH j (φ t) := fun t ht => ite_eq_left ht
  have ψB : ∀ t ∈ (R.L i).tks (X \ R.arm i), ψ t = tnH 0 (χ t) := by
    intro t ht
    have : t ∉ (R.L i).tks (X ∩ R.arm i) := by
      rcases hpart t (sB ht) with h1 | h1
      · exact absurd ht h1.2
      · exact h1.1
    exact ite_eq_right this
  -- an edge between the two parts is `rr c1` or `rr c2`
  have cross : ∀ t ∈ (R.L i).tks (X ∩ R.arm i), ∀ u ∈ (R.L i).tks (X \ R.arm i), R.AdjP i t u →
      t = R.rr i ∧ (u = R.c1 i ∨ u = R.c2 i) := by
    intro t ht u hu htu
    rcases htu with htu | htu
    · obtain ⟨s, hs, rfl, rfl⟩ := htu
      have e1 := (mem_inter.1 (hA.mem_tks.1 ht)).2
      have e2 := (mem_sdiff.1 (hB.mem_tks.1 hu)).2
      have e3 := R.armQ i s e1 e2
      rcases same_dir (s := R.a i) (t := s) e3 with (rfl | rfl) | (rfl | rfl)
      · exact absurd e1 (R.arma i i)
      · exact absurd ((R.armS i).op_iff.1 e1) (R.arma i i)
      · refine ⟨rfl, Or.inl ?_⟩
        rw [nx_nx, Body.tr_op]; rfl
      · refine ⟨Body.tr_op _, Or.inl ?_⟩
        rw [← op_nx, nx_nx, op_op]; rfl
    · rcases htu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ht c1A
      · exact absurd ht c2A
      · exact absurd ht c2A
      · exact ⟨rfl, Or.inr rfl⟩
  have cr2 : ∀ t ∈ (R.L i).tks (X ∩ R.arm i), ∀ u ∈ (R.L i).tks (X \ R.arm i), R.AdjP i t u →
      ψ t ≠ ψ u := by
    intro t ht u hu htu
    obtain ⟨rfl, h2⟩ := cross t ht u hu htu
    rw [ψA _ rA, hj]
    rcases h2 with rfl | rfl
    · rw [ψB _ c1B]; exact col_ne_left (hχ.ne0 _ c2B)
    · rw [ψB _ c2B]; exact col_ne_right (hχ.ne0 _ c1B)
  refine ⟨j, ?_, ?_, ?_⟩
  · intro t ht
    show ψ t ≠ 0
    rcases hpart t ht with h1 | h1
    · rw [ψA t h1.1]; exact tnH_ne j (hφ.ne0 t h1.1)
    · rw [ψB t h1.2]; exact hχ.ne0 t h1.2
  · intro t ht u hu htu
    show ψ t ≠ ψ u
    rcases hpart t ht with h1 | h1 <;> rcases hpart u hu with h2 | h2
    · rw [ψA t h1.1, ψA u h2.1]
      exact fun h3 => hφ.prop t h1.1 u h2.1 htu (tnH_inj j h3)
    · exact cr2 t h1.1 u h2.2 htu
    · exact (cr2 u h2.1 t h1.2 (adjP_symm _ _ htu)).symm
    · rw [ψB t h1.2, ψB u h2.2]; exact hχ.prop t h1.2 u h2.2 htu
  · intro b
    by_cases hsk : R.kd blk i b = .skip
    · rw [hsk]; trivial
    have hev := kd_even hsk
    -- all exits of `b` in `X` are on one side
    have one : (∀ o ∈ X, o ∈ R.ex → blk o = b → o ∈ R.arm i) ∨
        (∀ o ∈ X, o ∈ R.ex → blk o = b → o ∉ R.arm i) := by
      by_contra hc2
      push Not at hc2
      obtain ⟨⟨o', e1, e2, e3, e4⟩, o, f1, f2, f3, f4⟩ := hc2
      exact Nat.not_odd_iff_even.2 (f3 ▸ hev) (hc o f1 o' e1 f2 e2 f4 e4 (f3.trans e3.symm))
    have tr1 : ∀ t ∈ (R.L i).tks X, (∃ e ∈ (R.D blk i).E, (R.D blk i).tr e = t ∧
        (R.D blk i).blk e = b) → ∃ o ∈ X, o ∈ R.ex ∧ blk o = b ∧ (R.L i).tr o = t := by
      rintro t ht ⟨o, e1, e2, e3⟩
      have e4 : (R.L i).tr o = t := e2
      exact ⟨o, h.sat.mem_tks.1 (e4 ▸ ht), e1, e3, e4⟩
    rcases one with one | one
    · have key : ∀ t ∈ (R.L i).tks X, (∃ e ∈ (R.D blk i).E, (R.D blk i).tr e = t ∧
          (R.D blk i).blk e = b) → t ∈ (R.L i).tks (X ∩ R.arm i) := by
        intro t ht h1
        obtain ⟨o, e1, e2, e3, rfl⟩ := tr1 t ht h1
        exact hA.mem_tks.2 (mem_inter.2 ⟨e1, one o e1 e2 e3⟩)
      exact (R.D blk i).BC_part (kd_or i b) sA j (hφ.bc b) ψA
        (fun h1 t ht => key t (h1 ht) ((R.D blk i).exists_of_mem_supp ht))
        (fun t ht h1 => key t h1 ((R.D blk i).exists_of_mem_dbl ht))
    · have key : ∀ t ∈ (R.L i).tks X, (∃ e ∈ (R.D blk i).E, (R.D blk i).tr e = t ∧
          (R.D blk i).blk e = b) → t ∈ (R.L i).tks (X \ R.arm i) := by
        intro t ht h1
        obtain ⟨o, e1, e2, e3, rfl⟩ := tr1 t ht h1
        exact hB.mem_tks.2 (mem_sdiff.2 ⟨e1, one o e1 e2 e3⟩)
      exact (R.D blk i).BC_part (kd_or i b) sB 0 (hχ.bc b) ψB
        (fun h1 t ht => key t (h1 ht) ((R.D blk i).exists_of_mem_supp ht))
        (fun t ht h1 => key t h1 ((R.D blk i).exists_of_mem_dbl ht))

end Fl0

/-- A smallest set that cannot be coloured has a linking block. -/
theorem FlMin.toFl {i : Fin 3} {X : Finset (Sd Q)} (h : R.FlMin blk i X) : R.Fl blk i X := by
  obtain ⟨k1, _, k3⟩ := h.toFl0.mem3
  have g1 := R.sat_L i (R.armS i)
  obtain ⟨φ, hφ⟩ := h.low ((R.L i).tks (X ∩ R.arm i)) (image_subset_image inter_subset_left)
    fun h1 => R.arma i i (mem_inter.1 ((h.sat.inter g1).mem_tks.1
      (h1 ▸ h.sat.mem_tks.2 k1 : R.c1 i ∈ (R.L i).tks (X ∩ R.arm i)))).2
  obtain ⟨χ, hχ⟩ := h.low ((R.L i).tks (X \ R.arm i)) (image_subset_image sdiff_subset)
    fun h1 => (mem_sdiff.1 ((h.sat.sdiff g1).mem_tks.1
      (h1 ▸ h.sat.mem_tks.2 k3 : R.rr i ∈ (R.L i).tks (X \ R.arm i)))).2 (R.armn i)
  exact ⟨h.toFl0, h.loop, (h.toFl0.link_or hφ hχ).resolve_right fun ⟨_, h1⟩ => h.no ⟨_, h1⟩⟩

end Ring
end RightAngle
