module

public import RightAngle.Defs

/-! # Complexes of quads: THE INTERFACE

This file holds all words needed to read Theorem 3 (`Theorem3Statement`). It is kept stable: the
folder `Rooms` builds a `QuadComplex` from a real room and proves `Connected`, `InC`, `Planar`.

A quad has the corners 0, 1, 2, 3 in counterclockwise order; corner `i` is black if `i` is even,
white if `i` is odd. Side `i` goes from corner `i` to corner `i + 1`. So a side is *even* (its first
end is black) if its number is even. A side of a complex is a pair (quad, number). -/

@[expose] public section

open Finset Classical

noncomputable section

namespace RightAngle

/-- The sides of the quads `Q`. -/
abbrev Sd (Q : Type*) := Q × Fin 4

/-- The side is even: its first end, counterclockwise, is black. -/
def Sd.Even {Q : Type*} (s : Sd Q) : Prop := s.2 = 0 ∨ s.2 = 2

/-- The next side of the same quad, counterclockwise. -/
def Sd.nx {Q : Type*} (s : Sd Q) : Sd Q := (s.1, s.2 + 1)

/-- A set of quads some of whose sides are glued in pairs (*links*). Links join black ends to
black ends, that is, even sides to odd sides. If the side `s = (q, i)` is glued to `t = (q', j)`,
corner `i` of `q` is corner `j + 1` of `q'` and corner `i + 1` of `q` is corner `j` of `q'`. -/
structure QuadComplex (Q : Type*) where
  glue : Sd Q → Option (Sd Q)
  symm : ∀ s t, glue s = some t → glue t = some s
  parity : ∀ s t, glue s = some t → (s.Even ↔ ¬ t.Even)

namespace QuadComplex
variable {Q : Type*} (S : QuadComplex Q)

/-- Two quads have a link. -/
def Adj (q q' : Q) : Prop := ∃ s t, S.glue s = some t ∧ s.1 = q ∧ t.1 = q'

/-- All quads are joined by links. -/
def Connected : Prop := Nonempty Q ∧ ∀ q q', Relation.ReflTransGen S.Adj q q'

/-- Exactly two links, and these are opposite sides. -/
def Straight (q : Q) : Prop :=
  ∃ i, S.glue (q, i) ≠ none ∧ S.glue (q, i + 1) = none ∧ S.glue (q, i + 2) ≠ none ∧
    S.glue (q, i + 3) = none

/-- Four links. -/
def FourWay (q : Q) : Prop := ∀ i, S.glue (q, i) ≠ none

/-- A link between two quads which are not straight. -/
def RegAdj (q q' : Q) : Prop := S.Adj q q' ∧ ¬ S.Straight q ∧ ¬ S.Straight q'

variable [Fintype Q]

/-- The number of links (every link has exactly one even side). -/
def links : ℕ := (univ.filter fun s : Sd Q => s.Even ∧ S.glue s ≠ none).card

/-- The region of a quad which is not straight: all quads joined to it by links between quads
which are not straight. -/
def region (q : Q) : Finset Q := univ.filter fun q' => Relation.ReflTransGen S.RegAdj q q'

/-- The number of links between quads of `K`. -/
def inner (K : Finset Q) : ℕ :=
  (univ.filter fun s : Sd Q => s.Even ∧ s.1 ∈ K ∧ ∃ t, S.glue s = some t ∧ t.1 ∈ K).card

/-- A cycle of links inside `K` passes straight through `q`: it enters and leaves through opposite
sides, and the rest of it lies in `K` without `q`. -/
def PassedStraight (K : Finset Q) (q : Q) : Prop :=
  ∃ i s t, S.glue (q, i) = some s ∧ S.glue (q, i + 2) = some t ∧
    s.1 ∈ K ∧ s.1 ≠ q ∧ t.1 ∈ K ∧ t.1 ≠ q ∧
    Relation.ReflTransGen (fun x y => S.Adj x y ∧ x ∈ K ∧ x ≠ q ∧ y ∈ K ∧ y ≠ q) s.1 t.1

/-- Kind (T), for a region `K`: a tree with at most one four-way. -/
def KindT (K : Finset Q) : Prop := S.inner K + 1 = K.card ∧ (K.filter S.FourWay).card ≤ 1

/-- Kind (R), for a region `K`: exactly one cycle, no four-way, at least three quads passed
straight by the cycle. -/
def KindR (K : Finset Q) : Prop :=
  S.inner K = K.card ∧ (∀ q ∈ K, ¬ S.FourWay q) ∧ 3 ≤ (K.filter (S.PassedStraight K)).card

/-- The class C. -/
def InC : Prop := ∀ q, ¬ S.Straight q → S.KindT (S.region q) ∨ S.KindR (S.region q)

/-- **"In the plane"**: the boundary of the complex has at least `h(S) + 1` parts.
`c s` is the part on which the first end of the side `s` lies. Along a side that is not glued one
comes to the next side of the quad; a glued side `s` and the side after its partner `t` have the
same first end. (In a room with `h` holes: `n = h + 1`, `c s` = the boundary polygon on which the
first corner of `s` lies.) -/
def Planar : Prop :=
  ∃ (n : ℕ) (c : Sd Q → Fin n), Function.Surjective c ∧
    (∀ s, S.glue s = none → c s.nx = c s) ∧ (∀ s t, S.glue s = some t → c t.nx = c s) ∧
    S.links + 2 ≤ n + Fintype.card Q

/-- A colouring gives every side `s` two different colours, `(f s).1` at its first and `(f s).2` at
its second end; glued sides have the same colours at the same ends; every quad has all four
colours at its corners. -/
structure IsColouring (f : Sd Q → Col × Col) : Prop where
  ne : ∀ s, (f s).1 ≠ (f s).2
  glue : ∀ s t, S.glue s = some t → f t = ((f s).2, (f s).1)
  all : ∀ (q : Q) (x : Col), ∃ i, (f (q, i)).1 = x ∨ (f (q, i)).2 = x

/-- The breaks: corners of quads where the two sides that meet there have different colours. -/
def breaks (f : Sd Q → Col × Col) : ℕ :=
  (univ.filter fun s : Sd Q => (f s).2 ≠ (f s.nx).1).card

end QuadComplex

/-- **Theorem 3** (statement): a complex of the class C in the plane has a colouring with at most
`h(S) = links - quads + 1` breaks. -/
def Theorem3Statement : Prop :=
  ∀ (Q : Type) [Fintype Q] (S : QuadComplex Q), S.Connected → S.InC → S.Planar →
    ∃ f, S.IsColouring f ∧ QuadComplex.breaks f + Fintype.card Q ≤ S.links + 1

end RightAngle
