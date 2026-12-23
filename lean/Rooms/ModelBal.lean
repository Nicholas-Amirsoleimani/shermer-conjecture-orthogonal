module

public import Rooms.ModelStep
public import Rooms.Turning

/-! # The numbers of Lemma 2 for the complex of a cutting -/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset

set_option linter.unusedSectionVars false

namespace Rooms
namespace Pos
variable {W : Type*} {c : Pos W}

theorem Good.hyl {E G R L : W} (h : c.Good E G R L) (e : E = L) : c.YB E < c.YW E := by
  subst e
  have := h.abl
  simp only [ccw, b, w] at this
  nlinarith [h.floor]

theorem Good.hyr {E G R L : W} (h : c.Good E G R L) (e : R = G) : c.YW R < c.YB R := by
  subst e
  have := h.abr
  simp only [ccw, b, w] at this
  nlinarith [h.floor]

variable [Fintype W] [DecidableEq W] {σ : Equiv.Perm W}

theorem even_cases {Q : Type} {s : Sd Q} (h : s.Even) : s = (s.1, 0) ∨ s = (s.1, 2) := by
  rcases s with ⟨q, i⟩
  rcases h with h | h <;> simp only at h <;> subst h <;> simp

theorem odd_cases {Q : Type} {s : Sd Q} (h : ¬ s.Even) : s = (s.1, 1) ∨ s = (s.1, 3) := by
  rcases s with ⟨q, i⟩
  simp only [Sd.Even, not_or] at h
  rcases fin4 i with h | h | h | h <;> subst h <;> simp_all

theorem nx3 {Q : Type} (q : Q) : Sd.nx (q, 3) = (q, 0) := by
  simp only [Sd.nx, Prod.mk.injEq, true_and]; decide
theorem nx0 {Q : Type} (q : Q) : Sd.nx (q, 0) = (q, 1) := by
  simp only [Sd.nx, Prod.mk.injEq, true_and]; decide

namespace Model
variable (M : Model c σ)

theorem even_X {s : Sd M.Q} (h : s.Even) : c.X (M.cw s) ≠ c.X (M.cw s.nx) := by
  rcases even_cases h with e | e <;> rw [e]
  · exact (M.good s.1).floor.ne
  · exact (M.good s.1).ceil.ne'

theorem even_ne {s : Sd M.Q} (h : s.Even) : M.cw s ≠ M.cw s.nx :=
  fun e => M.even_X h (congrArg _ e)

/-- An even side that is not glued is an edge of the room. -/
theorem even_none {s : Sd M.Q} (h : s.Even) (h' : M.C.glue s = none) :
    M.cw s.nx = σ (M.cw s) := (M.use_some _ _ (M.use_all s h h')).2.2.2

open Classical in
/-- 1 if the room has more than 180 degrees at the first end of the side. -/
noncomputable def rf (s : Sd M.Q) : ℕ := if s.Even then c.rB σ (M.cw s) else c.rW σ (M.cw s)

open Classical in
/-- what lies beyond the side -/
noncomputable def bf (s : Sd M.Q) : ℕ :=
  if s.Even then 1 + c.rB σ (M.cw s) + c.rW σ (M.cw s.nx) - c.bv (M.cw s) (M.cw s.nx)
  else c.bv (M.cw s.nx) (M.cw s)

theorem rf_even {s : Sd M.Q} (h : s.Even) : M.rf s = c.rB σ (M.cw s) := by simp [rf, h]
theorem rf_odd {s : Sd M.Q} (h : ¬ s.Even) : M.rf s = c.rW σ (M.cw s) := by simp [rf, h]
theorem bf_odd {s : Sd M.Q} (h : ¬ s.Even) : M.bf s = c.bv (M.cw s.nx) (M.cw s) := by simp [bf, h]

theorem glued_bv {s t : Sd M.Q} (h : s.Even) (h' : M.C.glue s = some t) :
    c.bv (M.cw s) (M.cw s.nx) = M.bf t ∧
      c.bv (M.cw s) (M.cw s.nx) ≤ c.rB σ (M.cw s) + c.rW σ (M.cw s.nx) := by
  have ht : ¬ t.Even := (M.C.parity _ _ h').1 h
  obtain ⟨e1, e2⟩ := M.glue_cw _ _ h'
  have := M.mono t ht
  rw [M.bf_odd ht, e1, ← e2]
  exact ⟨rfl, this⟩

theorem bf_even (hne : ∀ E, σ E ≠ E) {s : Sd M.Q} (h : s.Even) :
    M.bf s + c.bv (M.cw s) (M.cw s.nx) = 1 + M.rf s + M.rf s.nx := by
  have h' : ¬ s.nx.Even := by rw [even_nx]; exact fun h1 => h1 h
  rw [rf_even M h, rf_odd M h']
  simp only [bf, h, ite_true]
  rcases hg : M.C.glue s with _ | t
  · have := c.bv_eq (hne (M.cw s))
    rw [← M.even_none h hg] at this; omega
  · have := (M.glued_bv h hg).2; omega

/-- **Lemma 2** for a room: what lies beyond the sides. -/
noncomputable def bal (hne : ∀ E, σ E ≠ E) : Bal M.C where
  r := M.rf
  b := M.bf
  r_le s := by
    simp only [rf, rB, rW]
    split_ifs <;> simp
  sum q := by
    have a0 : Sd.Even (Q := M.Q) (q, 0) := .inl rfl
    have a2 : Sd.Even (Q := M.Q) (q, 2) := .inr rfl
    have a1 : ¬ Sd.Even (Q := M.Q) (q, 1) := by simp only [Sd.Even]; decide
    have a3 : ¬ Sd.Even (Q := M.Q) (q, 3) := by simp only [Sd.Even]; decide
    have e0 := M.bf_even hne a0
    have e2 := M.bf_even hne a2
    have e := (M.good q).bv
    rw [Fin.sum_univ_four, Fin.sum_univ_four, M.bf_odd a1, M.bf_odd a3]
    change M.bf (q, 0) + c.bv (M.cw (q, 2)) (M.cw (q, 1)) + M.bf (q, 2) +
      c.bv (M.cw (q, 0)) (M.cw (q, 3)) = _
    change M.bf (q, 0) + c.bv (M.cw (q, 0)) (M.cw (q, 1)) = 1 + M.rf (q, 0) + M.rf (q, 1) at e0
    change M.bf (q, 2) + c.bv (M.cw (q, 2)) (M.cw (q, 3)) = 1 + M.rf (q, 2) + M.rf (q, 3) at e2
    omega
  link s hs := by
    have h := glue_mt hs
    by_cases he : s.Even
    · rw [← (M.glued_bv he h).1]; exact M.bf_even hne he
    · have he' : (mt M.C s).Even := by
        by_contra h1; exact he ((M.C.parity _ _ h).2 h1)
      have h' := M.C.symm _ _ h
      have e := M.bf_even hne he'
      rw [(M.glued_bv he' h').1] at e
      have h1 : ¬ (mt M.C s).nx.Even := by rw [even_nx]; exact fun h1 => h1 he'
      have h2 : s.nx.Even := by rw [even_nx]; exact he
      obtain ⟨e1, e2⟩ := M.glue_cw _ _ h
      rw [M.rf_even he', M.rf_odd h1, e2, ← e1] at e
      rw [M.rf_even h2, M.rf_odd he]; omega
  pos s hs := by
    have h := glue_mt hs
    by_cases he : s.Even
    · have := M.bf_even hne he
      have h1 := (M.glued_bv he h).2
      have h' : ¬ s.nx.Even := by rw [even_nx]; exact fun h1 => h1 he
      rw [M.rf_even he, M.rf_odd h'] at this; omega
    · have he' : (mt M.C s).Even := by
        by_contra h1; exact he ((M.C.parity _ _ h).2 h1)
      rw [← (M.glued_bv he' (M.C.symm _ _ h)).1]
      have := M.even_ne he'
      simp only [bv, this, ite_false]
      split_ifs <;> omega
  wall s hs := by
    by_cases he : s.Even
    · have h1 := M.bf_even hne he
      have h' : ¬ s.nx.Even := by rw [even_nx]; exact fun h1 => h1 he
      rw [M.rf_even he, M.rf_odd h', M.even_none he hs, c.bv_eq (hne _)] at h1; omega
    · rw [M.bf_odd he, M.odd_none s he hs, bv_self]
  r_glue s hs := by
    have h := glue_mt hs
    obtain ⟨e1, e2⟩ := M.glue_cw _ _ h
    have h1 := even_mt hs
    by_cases he : s.Even
    · have h2 : ¬ s.nx.Even := by rw [even_nx]; exact fun h1 => h1 he
      rw [M.rf_odd h2, M.rf_odd (h1.1 he), e1]
    · have h2 : s.nx.Even := by rw [even_nx]; exact he
      have h3 : (mt M.C s).Even := by_contra fun h => he (h1.2 h)
      rw [M.rf_even h2, M.rf_even h3, e1]
  turn s hs hs' := by
    by_cases he : s.Even
    · have h2 : ¬ s.nx.Even := by rw [even_nx]; exact fun h1 => h1 he
      have e1 := M.even_none he hs
      have e2 := M.odd_none _ h2 hs'
      rw [M.rf_odd h2]
      have h3 : σ.symm (M.cw s.nx) = M.cw s := by rw [e1]; simp
      simp only [rW, h3]
      rw [ite_eq_right (hne _)]
      rcases even_cases he with e | e <;> rw [e] at e1 e2 ⊢
      · have a1 := (M.good s.1).floor
        have a2 := (M.good s.1).hyr e2
        change (if c.X (M.cw (s.1, 0)) < c.X (M.cw (s.1, 1)) then
          (if c.YB (M.cw (s.1, 1)) < c.YW (M.cw (s.1, 1)) then 1 else 0) else _) = 0
        change M.cw (s.1, 2) = M.cw (s.1, 1) at e2
        rw [e2] at a2
        rw [ite_eq_left a1, ite_eq_right (not_lt.2 a2.le)]
      · have a1 := (M.good s.1).ceil
        replace e2 : M.cw (s.1, 0) = M.cw (s.1, 3) := by
          rw [← nx3 s.1]; exact e2
        have a2 := (M.good s.1).hyl e2
        rw [e2] at a2
        change (if c.X (M.cw (s.1, 2)) < c.X (M.cw (s.1, 3)) then _ else
          (if c.YW (M.cw (s.1, 3)) < c.YB (M.cw (s.1, 3)) then 1 else 0)) = 0
        rw [ite_eq_right (not_lt.2 a1.le), ite_eq_right (not_lt.2 a2.le)]
    · have h2 : s.nx.Even := by rw [even_nx]; exact he
      have e1 := M.odd_none _ he hs
      have e2 := M.even_none h2 hs'
      rw [M.rf_even h2]
      simp only [rB, ← e2]
      rw [ite_eq_right (M.even_ne h2).symm]
      rcases odd_cases he with e | e <;> rw [e] at e1 ⊢
      · have a1 := (M.good s.1).ceil
        have a2 := (M.good s.1).hyr e1
        change (if c.X (M.cw (s.1, 2)) < c.X (M.cw (s.1, 3)) then _ else
          (if c.YB (M.cw (s.1, 2)) < c.YW (M.cw (s.1, 2)) then 1 else 0)) = 0
        rw [ite_eq_right (not_lt.2 a1.le), ite_eq_right (not_lt.2 a2.le)]
      · have a1 := (M.good s.1).floor
        rw [nx3] at e1
        have a2 := (M.good s.1).hyl e1
        rw [nx3, nx0]
        change (if c.X (M.cw (s.1, 0)) < c.X (M.cw (s.1, 1)) then
          (if c.YW (M.cw (s.1, 0)) < c.YB (M.cw (s.1, 0)) then 1 else 0) else _) = 0
        rw [ite_eq_left a1, ite_eq_right (not_lt.2 a2.le)]

end Model
end Pos
end Rooms
