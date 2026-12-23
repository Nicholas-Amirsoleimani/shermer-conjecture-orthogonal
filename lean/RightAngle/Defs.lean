module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# The words of the theorem

Only this file is needed to read the final statement `RightAngle.one_four_way` (file `Main.lean`).

A tree of quads is cut open at one side of a quad (any side: a link, an exit or a closed side).
What lies on each side of the cut is a `Side`: nothing (`closed`), an exit with a name, or a quad
which is entered through that side and has three further sides `a`, `b`, `c`, in counterclockwise
order after the side of entry.  So `b` is straight ahead, `a` and `c` are the two turns.
-/

@[expose] public section

namespace RightAngle

/-- The four colours of corners. (Only "equal or not" is used in the statement.) -/
abbrev Col := ZMod 2 × ZMod 2

/-- What is seen through one side of a quad. -/
inductive Side (ι : Type*)
  | closed : Side ι
  | exit (p : ι) : Side ι
  | quad (a b c : Side ι) : Side ι

namespace Side
variable {ι : Type*}

/-- The names of the exits, counterclockwise. -/
def exits : Side ι → List ι
  | closed => []
  | exit p => [p]
  | quad a b c => a.exits ++ (b.exits ++ c.exits)

/-- 1 for a closed side, 0 otherwise. -/
def isClosed : Side ι → ℕ
  | closed => 1
  | _ => 0

/-- Every quad has at most one closed side.
`d` is the number (0 or 1) which says if the side of entry of the first quad is closed. -/
def AtMostOneClosed : ℕ → Side ι → Prop
  | d, quad a b c => d + a.isClosed + b.isClosed + c.isClosed ≤ 1 ∧
      AtMostOneClosed 0 a ∧ AtMostOneClosed 0 b ∧ AtMostOneClosed 0 c
  | _, _ => True

/-- The number of four-ways: quads without closed side. (`d` as before.) -/
def fourWays : ℕ → Side ι → ℕ
  | d, quad a b c => (if d + a.isClosed + b.isClosed + c.isClosed = 0 then 1 else 0) +
      (fourWays 0 a + (fourWays 0 b + fourWays 0 c))
  | _, _ => 0

/-- `A.Rainbow u v g`: the corners of the quads of `A` can be coloured so that every quad has all
four colours, the side of entry goes (counterclockwise) from a corner with colour `u` to a corner
with colour `v`, and every exit `p` of `A` has the pair of colours `g p` at its two corners.
Glued sides have the same two corners. -/
def Rainbow : Side ι → Col → Col → (ι → Finset Col) → Prop
  | closed, _, _, _ => True
  | exit p, u, v, g => g p = {u, v}
  | quad a b c, u, v, g => ∃ x y : Col, [u, v, x, y].Nodup ∧
      a.Rainbow x v g ∧ b.Rainbow y x g ∧ c.Rainbow u y g

/-- `A.Way p n`: the way from the side of entry of `A` to its exit `p` enters and leaves exactly
`n` quads through opposite sides. -/
inductive Way : Side ι → ι → ℕ → Prop
  | here (p : ι) : Way (exit p) p 0
  | turn_a {a b c : Side ι} {p : ι} {n : ℕ} : Way a p n → Way (quad a b c) p n
  | straight {a b c : Side ι} {p : ι} {n : ℕ} : Way b p n → Way (quad a b c) p (n + 1)
  | turn_c {a b c : Side ι} {p : ι} {n : ℕ} : Way c p n → Way (quad a b c) p n

/-- `A.Between p q n`: the way inside `A` from its exit `p` to its exit `q` enters and leaves
exactly `n` quads through opposite sides. -/
inductive Between : Side ι → ι → ι → ℕ → Prop
  | in_a {a b c : Side ι} {p q : ι} {n : ℕ} : Between a p q n → Between (quad a b c) p q n
  | in_b {a b c : Side ι} {p q : ι} {n : ℕ} : Between b p q n → Between (quad a b c) p q n
  | in_c {a b c : Side ι} {p q : ι} {n : ℕ} : Between c p q n → Between (quad a b c) p q n
  | ab {a b c : Side ι} {p q : ι} {n m : ℕ} : Way a p n → Way b q m →
      Between (quad a b c) p q (n + m)
  | ba {a b c : Side ι} {p q : ι} {n m : ℕ} : Way b p n → Way a q m →
      Between (quad a b c) p q (n + m)
  | bc {a b c : Side ι} {p q : ι} {n m : ℕ} : Way b p n → Way c q m →
      Between (quad a b c) p q (n + m)
  | cb {a b c : Side ι} {p q : ι} {n m : ℕ} : Way c p n → Way b q m →
      Between (quad a b c) p q (n + m)
  | ac {a b c : Side ι} {p q : ι} {n m : ℕ} : Way a p n → Way c q m →
      Between (quad a b c) p q (n + m + 1)
  | ca {a b c : Side ι} {p q : ι} {n m : ℕ} : Way c p n → Way a q m →
      Between (quad a b c) p q (n + m + 1)

end Side

/-- A tree of quads, cut open at one side: `one` and `two` are what is seen on the two sides of
the cut. -/
structure QuadTree (ι : Type*) where
  one : Side ι
  two : Side ι

namespace QuadTree
variable {ι β : Type*}

/-- The names of the exits, counterclockwise. -/
def exits (K : QuadTree ι) : List ι := K.one.exits ++ K.two.exits

/-- Every quad has at least 3 used sides. -/
def AtMostOneClosed (K : QuadTree ι) : Prop :=
  K.one.AtMostOneClosed K.two.isClosed ∧ K.two.AtMostOneClosed K.one.isClosed

/-- The number of quads with 4 used sides. -/
def fourWays (K : QuadTree ι) : ℕ :=
  K.one.fourWays K.two.isClosed + K.two.fourWays K.one.isClosed

/-- `g` gives the pairs of colours at the exits for some rainbow colouring of the corners. -/
def Rainbow (K : QuadTree ι) (g : ι → Finset Col) : Prop :=
  ∃ u v : Col, u ≠ v ∧ K.one.Rainbow u v g ∧ K.two.Rainbow v u g

/-- The way from exit `p` to exit `q` enters and leaves exactly `n` quads through opposite
sides: `n = s(p, q)`. -/
inductive Between (K : QuadTree ι) : ι → ι → ℕ → Prop
  | in_one {p q : ι} {n : ℕ} : K.one.Between p q n → Between K p q n
  | in_two {p q : ι} {n : ℕ} : K.two.Between p q n → Between K p q n
  | across {p q : ι} {n m : ℕ} : K.one.Way p n → K.two.Way q m → Between K p q (n + m)
  | back {p q : ι} {n m : ℕ} : K.two.Way p n → K.one.Way q m → Between K p q (n + m)

/-- `Rt(p, q) = +1`: with `n = s(p, q)`, the two pairs are equal if `n` is even and complements
of each other if `n` is odd. -/
def RtPlus (K : QuadTree ι) (g : ι → Finset Col) (p q : ι) : Prop :=
  ∃ n, K.Between p q n ∧ (if Even n then g q = g p else g q = (g p)ᶜ)

end QuadTree

/-- Two pairs of colours have the same axis: they are equal or complements. -/
def SameAxis (g h : Finset Col) : Prop := h = g ∨ h = gᶜ

namespace QuadTree
variable {ι β : Type*}

open Classical in
/-- The colouring is good for the block `B`:
(alpha) some axis occurs an odd number of times in `B`, or
(beta) some axis occurs exactly twice in `B`, at `p` and `q`, and `Rt(p, q) = +1`. -/
def Good (K : QuadTree ι) (g : ι → Finset Col) (B : Finset ι) : Prop :=
  (∃ p ∈ B, Odd (B.filter fun q => SameAxis (g p) (g q)).card) ∨
  (∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ SameAxis (g p) (g q) ∧
    (∀ r ∈ B, SameAxis (g p) (g r) → r = p ∨ r = q) ∧ K.RtPlus g p q)

open Classical in
/-- A partition of the exits into blocks is given by a function `blk` which says for every exit
in which block it lies. This is the block with the name `b`. -/
noncomputable def block (K : QuadTree ι) (blk : ι → β) (b : β) : Finset ι :=
  K.exits.toFinset.filter fun p => blk p = b

/-- The blocks do not cross: if four exits `p, q, p', q'` stand in this order on the boundary,
`p` and `p'` lie in one block and `q` and `q'` in one block, then these are the same block. -/
def NonCrossing (K : QuadTree ι) (blk : ι → β) : Prop :=
  ∀ p q p' q', [p, q, p', q'].Sublist K.exits → blk p = blk p' → blk q = blk q' → blk p = blk q

end QuadTree

/-- **Theorem 1** (statement). A tree of quads, every quad with 3 or 4 used sides, at most one
with 4. The exits (all with different names) are partitioned into blocks of even size which do
not cross. Then some rainbow colouring is good for all blocks at once. -/
def OneFourWayStatement : Prop :=
  ∀ (ι β : Type) (K : QuadTree ι) (blk : ι → β),
    K.exits.Nodup → K.AtMostOneClosed → K.fourWays ≤ 1 →
    (∀ b, Even (K.block blk b).card) → K.NonCrossing blk →
    ∃ g, K.Rainbow g ∧ ∀ b, (K.block blk b).Nonempty → K.Good g (K.block blk b)

/-- The case without four-way (statement): here the blocks may even cross. -/
def NoFourWayStatement : Prop :=
  ∀ (ι β : Type) (K : QuadTree ι) (blk : ι → β),
    K.exits.Nodup → K.AtMostOneClosed → K.fourWays = 0 →
    (∀ b, Even (K.block blk b).card) →
    ∃ g, K.Rainbow g ∧ ∀ b, (K.block blk b).Nonempty → K.Good g (K.block blk b)

end RightAngle
