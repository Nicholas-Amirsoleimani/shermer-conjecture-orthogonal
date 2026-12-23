module

public import Rooms.Statement
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# Cuttings as lists of swaps

`W` = the vertical edges (walls) of a room, each directed so that the room is on its left: from
its *white* end `w E` to its *black* end `b E`.  The other edges run from a black end `b E` to a
white end `w (σ E)`, where `σ` is a permutation of `W`.  `σ E = E` means: the wall `E` is used up.

To take off the quad `b E, w (σ E), b R, w (σ R)` is to replace `σ` by `σ * swap E R`: the edges
`b E → w (σ E)` and `b R → w (σ R)` are replaced by `b E → w (σ R)` and `b R → w (σ E)`.
-/

@[expose] public section

namespace Rooms

/-- Places of the walls. -/
structure Pos (W : Type*) where
  X : W → ℝ
  /-- height of the white end, where the wall begins -/
  YW : W → ℝ
  /-- height of the black end -/
  YB : W → ℝ

/-- Twice the signed area of the triangle `p q r`; positive = counterclockwise. -/
def ccw (p q r : Pt) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

namespace Pos
variable {W : Type*} (c : Pos W)

/-- the white end -/
def w (E : W) : Pt := (c.X E, c.YW E)
/-- the black end -/
def b (E : W) : Pt := (c.X E, c.YB E)

/-- The new edge `b E → w L` on the left of a quad: it is the wall itself, or a floor with the
wall at `w L` going up, or a ceiling with the wall at `b E` going down. -/
def LeftOk (E L : W) : Prop :=
  E = L ∨ (c.X E < c.X L ∧ c.YW L < c.YB L) ∨ (c.X L < c.X E ∧ c.YW E < c.YB E)

/-- The new edge `b R → w G` on the right of a quad. -/
def RightOk (R G : W) : Prop :=
  R = G ∨ (c.X R < c.X G ∧ c.YB R < c.YW R) ∨ (c.X G < c.X R ∧ c.YB G < c.YW G)

/-- `b E, w G, b R, w L` is a convex quad, counterclockwise, with floor `b E → w G` and ceiling
`b R → w L`, and the two new edges are as they should be. -/
structure Good (E G R L : W) : Prop where
  floor : c.X E < c.X G
  ceil : c.X L < c.X R
  abr : 0 < ccw (c.b E) (c.w G) (c.b R)
  abl : 0 < ccw (c.b E) (c.w G) (c.w L)
  rla : 0 < ccw (c.b R) (c.w L) (c.b E)
  rlb : 0 < ccw (c.b R) (c.w L) (c.w G)
  left : c.LeftOk E L
  right : c.RightOk R G

variable [DecidableEq W]

/-- `S` is a list of swaps which take off good quads, one after the other, from `σ` until nothing
is left. -/
inductive Cut : Equiv.Perm W → List (W × W) → Prop
  | nil : Cut 1 []
  | cons {σ : Equiv.Perm W} {E R : W} {S : List (W × W)} :
      c.Good E (σ E) R (σ R) → Cut (σ * Equiv.swap E R) S → Cut σ ((E, R) :: S)

/-- `σ` has a cutting. -/
def Cuttable (σ : Equiv.Perm W) : Prop := ∃ S, c.Cut σ S

theorem Cuttable.one : c.Cuttable 1 := ⟨[], .nil⟩

variable {c}

theorem Cuttable.step {σ : Equiv.Perm W} {E R : W} (h : c.Good E (σ E) R (σ R))
    (h' : c.Cuttable (σ * Equiv.swap E R)) : c.Cuttable σ := by
  obtain ⟨S, hS⟩ := h'
  exact ⟨_, .cons h hS⟩

end Pos

/-- A point over a floor. -/
theorem ccw_above {xa ya xb yb x y : ℝ} (hx : xa < xb) (ha : ya < y) (hb : yb < y)
    (h : ya = yb ∨ (ya < yb ∧ x ≤ xb) ∨ (yb < ya ∧ xa ≤ x)) :
    0 < ccw (xa, ya) (xb, yb) (x, y) := by
  simp only [ccw]
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 ha)]
  · nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hb),
      mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)]
  · nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 ha),
      mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)]

/-- A point under a ceiling. -/
theorem ccw_below {xr yr xl yl x y : ℝ} (hx : xl < xr) (hr : y < yr) (hl : y < yl)
    (h : yr = yl ∨ (yr < yl ∧ x ≤ xr) ∨ (yl < yr ∧ xl ≤ x)) :
    0 < ccw (xr, yr) (xl, yl) (x, y) := by
  simp only [ccw]
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hr)]
  · nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hr),
      mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)]
  · nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hl),
      mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)]

end Rooms
