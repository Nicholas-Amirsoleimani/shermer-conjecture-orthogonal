module

public import Rooms.Tile
public import Rooms.Interface

/-!
# The complex of quads of a cutting

`Model c σ`: a complex of quads made from a cutting of `σ`, with everything that is needed later.
Corner `i` of the quad `q` is an end of the wall `cw (q, i)`: the black end if `i` is even, the white
end if `i` is odd.  `Model.exists`: every cutting has a model; the quads are added one by one.
-/

@[expose] public section

open RightAngle RightAngle.QuadComplex

set_option linter.unusedSectionVars false

namespace Rooms
namespace Pos
variable {W : Type*} (c : Pos W)

open Classical in
/-- What lies beyond the edge `b E → w G`, in units of 180 degrees: 0 if the edge is the wall
itself, otherwise 1 + the number of ends at which the wall turns away from the room. -/
noncomputable def bv (E G : W) : ℕ :=
  if E = G then 0 else if c.X E < c.X G then
    1 + (if c.YW E < c.YB E then 1 else 0) + (if c.YB G < c.YW G then 1 else 0)
  else 1 + (if c.YB E < c.YW E then 1 else 0) + (if c.YW G < c.YB G then 1 else 0)

open Classical in
/-- 1 if the room has more than 180 degrees at the black end of `E`, for the edge `b E → w (σ E)`. -/
noncomputable def rB (σ : Equiv.Perm W) (E : W) : ℕ :=
  if σ E = E then 0 else if c.X E < c.X (σ E) then (if c.YW E < c.YB E then 1 else 0)
  else (if c.YB E < c.YW E then 1 else 0)

open Classical in
/-- 1 if the room has more than 180 degrees at the white end of `G`. -/
noncomputable def rW (σ : Equiv.Perm W) (G : W) : ℕ :=
  if σ G = G then 0 else if c.X (σ.symm G) < c.X G then (if c.YB G < c.YW G then 1 else 0)
  else (if c.YW G < c.YB G then 1 else 0)

theorem bv_eq {σ : Equiv.Perm W} {E : W} (h : σ E ≠ E) :
    c.bv E (σ E) = 1 + c.rB σ E + c.rW σ (σ E) := by
  have h' : σ (σ E) ≠ σ E := fun e => h (σ.injective e)
  simp only [bv, rB, rW, h, h.symm, h', ite_false, Equiv.symm_apply_apply]
  split_ifs <;> rfl

theorem bv_self (E : W) : c.bv E E = 0 := by simp [bv]

variable {c}

theorem Good.bv {E G R L : W} (h : c.Good E G R L) :
    c.bv E G + c.bv R L = c.bv E L + c.bv R G + 2 := by
  have hEG : E ≠ G := fun e => lt_irrefl _ (e ▸ h.floor)
  have hRL : R ≠ L := fun e => lt_irrefl _ (e ▸ h.ceil)
  have hyl : E = L → c.YB E < c.YW E := by
    rintro rfl
    have := h.abl
    simp only [ccw, b, w] at this
    nlinarith [h.floor]
  have hyr : R = G → c.YW R < c.YB R := by
    rintro rfl
    have := h.abr
    simp only [ccw, b, w] at this
    nlinarith [h.floor]
  have e1 : c.bv E G = 1 + (if c.YW E < c.YB E then 1 else 0) +
      (if c.YB G < c.YW G then 1 else 0) := by
    simp only [Pos.bv, hEG, ite_false, h.floor, ite_true]
  have e2 : c.bv R L = 1 + (if c.YB R < c.YW R then 1 else 0) +
      (if c.YW L < c.YB L then 1 else 0) := by
    simp only [Pos.bv, hRL, ite_false, not_lt.2 h.ceil.le]
  have hl := h.left
  have hr := h.right
  have key1 : ∀ A L' : ℕ, (if c.YW E < c.YB E then 1 else 0) = A →
      (if c.YW L < c.YB L then 1 else 0) = L' → Pos.bv c E L = A + L' := by
    rintro A L' rfl rfl
    rcases hl with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [Pos.bv, not_lt.2 (hyl rfl).le]
    · have : E ≠ L := fun e => lt_irrefl _ (e ▸ h1)
      simp only [Pos.bv, this, ite_false, h1, ite_true, h2, not_lt.2 h2.le]; ring
    · have : E ≠ L := fun e => lt_irrefl _ (e ▸ h1)
      simp only [Pos.bv, this, ite_false, not_lt.2 h1.le, h2, not_lt.2 h2.le, ite_true]
  have key2 : ∀ A L' : ℕ, (if c.YB R < c.YW R then 1 else 0) = A →
      (if c.YB G < c.YW G then 1 else 0) = L' → Pos.bv c R G = A + L' := by
    rintro A L' rfl rfl
    rcases hr with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [Pos.bv, not_lt.2 (hyr rfl).le]
    · have : R ≠ G := fun e => lt_irrefl _ (e ▸ h1)
      simp only [Pos.bv, this, ite_false, h1, ite_true, h2, not_lt.2 h2.le]
    · have : R ≠ G := fun e => lt_irrefl _ (e ▸ h1)
      simp only [Pos.bv, this, ite_false, not_lt.2 h1.le, h2, not_lt.2 h2.le, ite_true]; ring
  rw [key1 _ _ rfl rfl, key2 _ _ rfl rfl, e1, e2]
  ring

/-! ### Adding one quad -/

section Add
variable [DecidableEq W]

theorem Good.ne {σ : Equiv.Perm W} {E R : W} (h : c.Good E (σ E) R (σ R)) : E ≠ R := by
  rintro rfl
  exact lt_asymm h.floor h.ceil

/-- The sides of the old quads among the sides of `Option Q`. -/
def sh {Q : Type} (s : Sd Q) : Sd (Option Q) := (some s.1, s.2)

theorem sh_nx {Q : Type} (s : Sd Q) : (sh s).nx = sh s.nx := rfl

theorem sh_even {Q : Type} (s : Sd Q) : (sh s).Even ↔ s.Even := Iff.rfl

theorem sh_inj {Q : Type} {s t : Sd Q} (h : sh s = sh t) : s = t := by
  simp only [sh, Prod.mk.injEq, Option.some.injEq] at h
  exact Prod.ext h.1 h.2

open Classical in
/-- Glue a new quad `none` with its side 3 to the side `u` and with its side 1 to the side `v`. -/
noncomputable def addGlue {Q : Type} (C : QuadComplex Q) (u v : Option (Sd Q)) :
    Sd (Option Q) → Option (Sd (Option Q))
  | (none, i) => if i = 3 then u.map sh else if i = 1 then v.map sh else none
  | (some q, i) => if u = some (q, i) then some (none, 3) else if v = some (q, i) then
      some (none, 1) else (C.glue (q, i)).map sh

theorem addGlue_sh {Q : Type} (C : QuadComplex Q) (u v : Option (Sd Q)) (s : Sd Q) :
    addGlue C u v (sh s) = open Classical in if u = some s then some (none, 3) else
      if v = some s then some (none, 1) else (C.glue s).map sh := rfl

/-- The complex with one more quad. -/
noncomputable def addQuad {Q : Type} (C : QuadComplex Q) (u v : Option (Sd Q))
    (hu : ∀ s ∈ u, s.Even ∧ C.glue s = none) (hv : ∀ s ∈ v, s.Even ∧ C.glue s = none)
    (huv : ∀ s ∈ u, s ∉ v) : QuadComplex (Option Q) where
  glue := addGlue C u v
  symm := by
    rintro ⟨q, i⟩ t h
    cases q with
    | none =>
      by_cases h3 : i = 3
      · subst h3
        simp only [addGlue, ite_true] at h
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [addGlue_sh, ite_eq_left hs]
      by_cases h1 : i = 1
      · subst h1
        simp only [addGlue, h3, ite_false, ite_true] at h
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [addGlue_sh, ite_eq_right (fun e : u = some s => huv s e hs), ite_eq_left hs]
      · simp [addGlue, h3, h1] at h
    | some q =>
      change addGlue C u v (sh (q, i)) = some t at h
      change addGlue C u v t = some (sh (q, i))
      rw [addGlue_sh] at h
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq] at h; subst h
        simp [addGlue, h1, sh]
      · simp only [Option.some.injEq] at h; subst h
        simp [addGlue, h2, sh]
      · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
        have hs' := C.symm _ _ hs
        rw [addGlue_sh, ite_eq_right, ite_eq_right, hs']; rfl
        · intro e; rw [(hv s e).2] at hs'; cases hs'
        · intro e; rw [(hu s e).2] at hs'; cases hs'
  parity := by
    rintro ⟨q, i⟩ t h
    cases q with
    | none =>
      by_cases h3 : i = 3
      · subst h3
        simp only [addGlue, ite_true] at h
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
        have := (hu s hs).1
        rw [sh_even]; simp [Sd.Even] at this ⊢; tauto
      by_cases h1 : i = 1
      · subst h1
        simp only [addGlue, h3, ite_false, ite_true] at h
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
        have := (hv s hs).1
        rw [sh_even]; simp [Sd.Even] at this ⊢; tauto
      · simp [addGlue, h3, h1] at h
    | some q =>
      change addGlue C u v (sh (q, i)) = some t at h
      change (sh (q, i)).Even ↔ ¬ t.Even
      rw [addGlue_sh] at h
      rw [sh_even]
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq] at h; subst h
        have := (hu _ h1).1
        simp only [this, true_iff]; simp [Sd.Even]
      · simp only [Option.some.injEq] at h; subst h
        have := (hv _ h2).1
        simp only [this, true_iff]; simp [Sd.Even]
      · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [sh_even]; exact C.parity _ _ hs

end Add

/-! ### The model -/

/-- All corners. -/
def pts (c : Pos W) : Set Pt := Set.range c.w ∪ Set.range c.b

/-- `x` lies on no line through two corners and on no vertical line through a corner. -/
structure Gen (c : Pos W) (x : Pt) : Prop where
  line : ∀ p ∈ c.pts, ∀ q ∈ c.pts, p ≠ q → ccw p q x ≠ 0
  vert : ∀ p ∈ c.pts, p.1 ≠ x.1

theorem w_mem (E : W) : c.w E ∈ c.pts := .inl ⟨E, rfl⟩
theorem b_mem (E : W) : c.b E ∈ c.pts := .inr ⟨E, rfl⟩

theorem Good.off {E G R L : W} (h : c.Good E G R L) {x : Pt} (hx : c.Gen x) :
    Off (c.b E) (c.w G) (c.b R) (c.w L) x := by
  have z1 : ∀ p q : Pt, ccw p q p = 0 := fun p q => by simp only [ccw]; ring
  have z2 : ∀ p q : Pt, ccw p q q = 0 := fun p q => by simp only [ccw]; ring
  constructor
  · refine hx.line _ (b_mem _) _ (w_mem _) fun e => ?_
    have := congrArg Prod.fst e; exact h.floor.ne this
  · refine hx.line _ (w_mem _) _ (b_mem _) fun e => ?_
    have := h.abr; rw [← e, z2] at this; exact lt_irrefl _ this
  · refine hx.line _ (b_mem _) _ (w_mem _) fun e => ?_
    have := congrArg Prod.fst e; exact h.ceil.ne this.symm
  · refine hx.line _ (w_mem _) _ (b_mem _) fun e => ?_
    have := h.abl; rw [e, z1] at this; exact lt_irrefl _ this
  · refine hx.line _ (b_mem _) _ (b_mem _) fun e => ?_
    have := h.abr; rw [← e, z1] at this; exact lt_irrefl _ this
  · exact hx.vert _ (b_mem _)
  · exact hx.vert _ (w_mem _)
  · exact hx.vert _ (b_mem _)
  · exact hx.vert _ (w_mem _)

variable [Fintype W] [DecidableEq W]

open Classical in
/-- The complex of a cutting of `σ`, with its properties. -/
structure Model (c : Pos W) (σ : Equiv.Perm W) where
  Q : Type
  fin : Fintype Q
  C : QuadComplex Q
  /-- the wall whose end is the first end of a side -/
  cw : Sd Q → W
  /-- the side which lies on the edge `b E → w (σ E)` -/
  use : W → Option (Sd Q)
  good : ∀ q, c.Good (cw (q, 0)) (cw (q, 1)) (cw (q, 2)) (cw (q, 3))
  use_some : ∀ E s, use E = some s → s.Even ∧ C.glue s = none ∧ cw s = E ∧ cw s.nx = σ E
  use_none : ∀ E, use E = none → σ E = E ∧ ∀ s, cw s ≠ E
  use_all : ∀ s, s.Even → C.glue s = none → use (cw s) = some s
  glue_cw : ∀ s t, C.glue s = some t → cw s.nx = cw t ∧ cw t.nx = cw s
  odd_none : ∀ s, ¬ s.Even → C.glue s = none → cw s.nx = cw s
  tile : ∀ x, c.Gen x → ∑ E, cr (c.b E) (c.w (σ E)) x =
    ∑ q, if InQuad (c.b (cw (q, 0))) (c.w (cw (q, 1))) (c.b (cw (q, 2))) (c.w (cw (q, 3))) x
      then 1 else 0
  mono : ∀ s : Sd Q, ¬ s.Even → c.bv (cw s.nx) (cw s) ≤ c.rB σ (cw s.nx) + c.rW σ (cw s)
  label : ∀ (T : Type) [Nonempty T] (k : Q → T), (∀ s t, C.glue s = some t → k s.1 = k t.1) →
    ∃ k' : W → T, (∀ E, k' (σ E) = k' E) ∧ ∀ s, k' (cw s) = k s.1
  colour : ∀ f : Sd Q → Col × Col, (∀ s t, C.glue s = some t → f t = ((f s).2, (f s).1)) →
    ∀ g : W → Col × Col, (∀ E s, use E = some s → g E = f s) →
    ∃ LB LW : W → Finset Col, (∀ E, (g E).1 ∈ LB E ∧ (g E).2 ∈ LW (σ E)) ∧
      (∀ s : Sd Q, s.Even → (f s).1 ∈ LB (cw s) ∧ (f s).2 ∈ LW (cw s.nx)) ∧
      (∀ s : Sd Q, ¬ s.Even → (f s).1 ∈ LW (cw s) ∧ (f s).2 ∈ LB (cw s.nx)) ∧
      ∑ E, ((LB E).card + (LW E).card) ≤ 2 * Fintype.card W + QuadComplex.breaks f

attribute [instance] Model.fin

/-- Nothing left: no quads. -/
theorem Model.start : Nonempty (Model c (1 : Equiv.Perm W)) := by
  refine ⟨{
    Q := Empty
    fin := inferInstance
    C := ⟨fun s => s.1.elim, fun s => s.1.elim, fun s => s.1.elim⟩
    cw := fun s => s.1.elim
    use := fun _ => none
    good := fun q => q.elim
    use_some := by simp
    use_none := fun E _ => ⟨rfl, fun s => s.1.elim⟩
    use_all := fun s => s.1.elim
    glue_cw := fun s => s.1.elim
    odd_none := fun s => s.1.elim
    tile := ?_
    mono := fun s => s.1.elim
    label := fun T _ k _ => ⟨fun _ => Classical.arbitrary T, fun _ => rfl, fun s => s.1.elim⟩
    colour := ?_ }⟩
  · intro x _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_eq_zero fun E _ => cr_vert rfl
  · intro f _ g _
    refine ⟨fun E => {(g E).1}, fun E => {(g E).2}, by simp, fun s => s.1.elim, fun s => s.1.elim, ?_⟩
    simp only [Finset.card_singleton, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega

end Pos
end Rooms
