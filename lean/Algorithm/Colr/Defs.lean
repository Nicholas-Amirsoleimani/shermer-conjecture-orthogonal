module

public import Algorithm.Geo.Defs
public import RightAngle.RingLink

/-!
# The coloring of a complex: the functions

Not needed to read the final theorem.  This file holds the function `col q Gl`, which colors a complex of
quads that is given by its glue table, and all functions before it, together with small facts about
lengths and entries.  It is the proof of Theorem 3 (`RightAngle/`) as a program.

* A side is the number `4 x + i` (quad `x < q`, `i < 4`).  A track is named by one of its sides, a block
  by a number `≤ 4 q`.  Tables are lists, read with `getD`.
* `ud d u z n a`: go down `n` times with `d`, ask `z`, come back up with `u`.  All loops have this form,
  or are a `foldl` (`classes`) or an iterate (`core`).
* 2. `Oc`: a list of entries with tables of tracks and blocks (`Occ` of `RightAngle/Greedy.lean`);
  `good`: all conditions hold on the tracks `Z`; `ct`: the number of conditions on one track.
* 3. `fill`: color tracks with at most two conditions, one after the other; `core`: what is left if they
  are taken away.  4. `msolve`: a core in which every track has three conditions (Merge, Rooted, LemmaFive).
* 5. `flips`: the case of four tracks.  6. `potL`: from the colors of the tracks to those of the corners.
* 7. `Pc`: a piece of the net and the tests for its colorings.  8. `treeC`: the candidates for a piece
  without cycle, 9. `ringC`: for a piece with one cycle, 10. `piece`: the first good candidate.
* 11. `Nt.net`: the loop over the pieces.  12. `col`: the whole.
-/

@[expose] public section

noncomputable section

namespace Algorithm.Colr

open RightAngle
open Algorithm.Geo (colN code CxRep nxs)

/-- The colors of the two ends of a side. -/
abbrev CC := Col × Col

/-- What is asked of a block (`Kind`): `none` = skip, `some none` = sum, `some (some a)` = uni a. -/
abbrev Kd := Option (Option Col)

/-! ## 1. Lists -/

/-- Go down `n` times with `d`, ask `z`, come back up with `u`. -/
def ud {σ ρ : Type} (d : σ → σ) (u : σ → ρ → ρ) (z : σ → ρ) : ℕ → σ → ρ
  | 0, a => z a
  | n + 1, a => u a (ud d u z n (d a))

/-- One step of `classes`: the name of `p.2` is replaced by the name of `p.1` everywhere. -/
def cstep (T : List ℕ) (p : ℕ × ℕ) : List ℕ := T.map fun z => if z = T.getD p.2 0 then T.getD p.1 0 else z

/-- Names for the numbers below `n`: two of them get the same name iff the pairs of `L` join them. -/
def classes (n : ℕ) (L : List (ℕ × ℕ)) : List ℕ := L.foldl cstep (List.range n)

/-- The opposite side of the same quad. -/
def opN (s : ℕ) : ℕ := nxs (nxs s)

/-- The three colors other than 0: `cA`, `cB`, `cZ`. -/
def nz : List Col := [(1, 0), (0, 1), (1, 1)]

/-- The four colors. -/
def cols : List Col := (0, 0) :: nz

/-- The color of the track `t`. -/
def clr (phi : List Col) (t : ℕ) : Col := phi.getD t 0

/-! ## 2. Entries: `RightAngle/Greedy.lean` on lists -/

/-- Entries on tracks and in blocks: the lists that stand for a system `Occ`. -/
structure Oc where
  /-- The entries, no two equal. -/
  E : List ℕ
  /-- The table of their tracks. -/
  tr : List ℕ
  /-- The table of their blocks. -/
  blk : List ℕ

/-- The track of an entry. -/
def Oc.t (D : Oc) (e : ℕ) : ℕ := D.tr.getD e 0

/-- The block of an entry. -/
def Oc.b (D : Oc) (e : ℕ) : ℕ := D.blk.getD e 0

/-- The blocks that occur. -/
def Oc.bks (D : Oc) : List ℕ := (D.E.map fun e => D.b e).dedup

/-- The entries of the track `t`. -/
def Oc.ends (D : Oc) (t : ℕ) : List ℕ := D.E.filter fun e => decide (D.t e = t)

/-- How often the track `t` occurs in the block `b`. -/
def Oc.cnt (D : Oc) (b t : ℕ) : ℕ := (D.E.filter fun e => decide (D.t e = t ∧ D.b e = b)).length

/-- The tracks that occur in the block `b`. -/
def Oc.on (D : Oc) (b : ℕ) : List ℕ := ((D.E.filter fun e => decide (D.b e = b)).map fun e => D.t e).dedup

/-- The support of the block `b`: the tracks that occur in it an odd number of times. -/
def Oc.supp (D : Oc) (b : ℕ) : List ℕ := (D.on b).filter fun t => decide (D.cnt b t % 2 = 1)

/-- The doubles of the block `b`: the tracks that occur in it twice. -/
def Oc.dbl (D : Oc) (b : ℕ) : List ℕ := (D.on b).filter fun t => decide (D.cnt b t = 2)

/-- What is asked of the blocks below `n`: nothing of a block of odd size, a unique color among the
doubles if the support is empty, else a sum that is not 0. -/
def Oc.kinds (D : Oc) (n : ℕ) : List Kd := (List.range n).map fun b =>
  if (D.E.filter fun e => decide (D.b e = b)).length % 2 = 1 then none
  else if (D.supp b).length = 0 then some (some 0) else some none

/-- The kind of the block `b`; outside of the table it is "sum", so `[]` means "all blocks sum". -/
def kdAt (k : List Kd) (b : ℕ) : Kd := k.getD b (some none)

/-- The neighbors of `t` in `Z`. -/
def nbr (A : List (ℕ × ℕ)) (Z : List ℕ) (t : ℕ) : List ℕ := Z.filter fun u => decide ((t, u) ∈ A)

/-- The condition of the block `b` for the colors `phi` of the tracks `Z` (`Occ.BC`). -/
def bc (D : Oc) (k : Kd) (Z : List ℕ) (phi : List Col) (b : ℕ) : Bool :=
  match k with
  | none => true
  | some none => decide ((D.supp b).length = 0) || !((D.supp b).all fun t => decide (t ∈ Z)) ||
      decide (((D.supp b).map fun t => clr phi t).sum ≠ 0)
  | some (some a) => decide (((D.dbl b).filter fun t => decide (t ∈ Z)).length = 0) || cols.any fun c =>
      decide (c ≠ a ∧ ((D.dbl b).filter fun t => decide (t ∈ Z ∧ clr phi t = c)).length = 1)

/-- The colors `phi` are good on the tracks `Z` (`Occ.GoodOn`). -/
def good (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (Z : List ℕ) (phi : List Col) : Bool :=
  (Z.all fun t => decide (clr phi t ≠ 0)) &&
  (Z.all fun t => (nbr A Z t).all fun u => decide (clr phi t ≠ clr phi u)) &&
  D.bks.all fun b => bc D (kdAt k b) Z phi b

/-- The block `b` asks something of the track `t` (`Occ.Asks`). -/
def asks (D : Oc) (k : Kd) (Z : List ℕ) (t b : ℕ) : Bool :=
  match k with
  | none => false
  | some none => decide (t ∈ D.supp b) && (D.supp b).all fun u => decide (u ∈ Z)
  | some (some _) => decide (t ∈ D.dbl b)

/-- The number of conditions on the track `t` in `Z`. -/
def ct (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (Z : List ℕ) (t : ℕ) : ℕ :=
  (nbr A Z t).length +
    (((D.ends t).map fun e => D.b e).dedup.filter fun b => asks D (kdAt k b) Z t b).length

/-! ## 3. Fill and core

`F` is a table of forbidden colors, `keep` are the tracks that keep their color. -/

/-- A track of `Z` that may lose its color: at most two conditions and forbidden colors. -/
def pick (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (F : List (List Col)) (keep Z : List ℕ) : Option ℕ :=
  Z.find? fun t => decide (t ∉ keep ∧ ct A D k Z t + (F.getD t []).length ≤ 2)

/-- Down: take the track found by `pick` out of `Z`. -/
def dn (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (F : List (List Col)) (keep Z : List ℕ) : List ℕ :=
  match pick A D k F keep Z with
  | none => Z
  | some t => Z.erase t

/-- Up: give the track found by `pick` the first color that is good. -/
def up (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (F : List (List Col)) (keep Z : List ℕ)
    (phi : List Col) : List Col :=
  match pick A D k F keep Z with
  | none => phi
  | some t =>
    match nz.find? fun c => decide (c ∉ F.getD t []) && good A D k Z (phi.set t c) with
    | none => phi
    | some c => phi.set t c

/-- Color the tracks `T` one after the other, starting with `phi`. -/
def fill (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (F : List (List Col)) (keep : List ℕ)
    (phi : List Col) (T : List ℕ) : List Col :=
  ud (dn A D k F keep) (up A D k F keep) (fun _ => phi) T.length T

/-- What is left of `T` if tracks with at most two conditions are taken away as long as there is one. -/
def core (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (T : List ℕ) : List ℕ := (dn A D k [] [])^[T.length] T

/-! ## 4. `msolve`: Merge, Rooted, LemmaFive as a function (all blocks "sum") -/

/-- The entry `e1` moves to the track `p`, `e2` goes away, their two blocks become one (`Occ.merge`). -/
def mrg (D : Oc) (e1 e2 p : ℕ) : Oc :=
  ⟨D.E.erase e2, D.tr.set e1 p, D.blk.map fun b => if b = D.b e2 then D.b e1 else b⟩

/-- If the track `t` is a leaf with a merged block that has a support: `t` and the merged system. -/
def leafAt (A : List (ℕ × ℕ)) (U : List ℕ) (D : Oc) (t : ℕ) : Option (ℕ × Oc) :=
  let e1 := (D.ends t).getD 0 0
  let e2 := (D.ends t).getD 1 0
  let M := mrg D e1 e2 ((nbr A U t).getD 0 0)
  if (nbr A U t).length = 1 ∧ (D.ends t).length = 2 ∧ D.b e1 ≠ D.b e2 ∧ 0 < (M.supp (D.b e1)).length
  then some (t, M) else none

/-- What is taken out next: a track, and the system afterwards. -/
def mstep (A : List (ℕ × ℕ)) (s : List ℕ × Oc) : Option (ℕ × Oc) :=
  match pick A s.2 [] [] [] s.1 with
  | some t => some (t, s.2)
  | none => (s.1.filterMap fun t => leafAt A s.1 s.2 t).head?

/-- Down. -/
def mdn (A : List (ℕ × ℕ)) (s : List ℕ × Oc) : List ℕ × Oc :=
  match mstep A s with
  | none => s
  | some r => (s.1.erase r.1, r.2)

/-- Up. -/
def mup (A : List (ℕ × ℕ)) (s : List ℕ × Oc) (phi : List Col) : List Col :=
  match mstep A s with
  | none => phi
  | some r =>
    match nz.find? fun c => good A s.2 [] s.1 (phi.set r.1 c) with
    | none => phi
    | some c => phi.set r.1 c

/-- Colors for the tracks `U`, for "all blocks sum"; tables of tracks have the length `N`. -/
def msolve (A : List (ℕ × ℕ)) (U : List ℕ) (D : Oc) (N : ℕ) : List Col :=
  ud (mdn A) (mup A) (fun _ => List.replicate N 0) U.length (U, D)

/-! ## 5. The four tracks: base and flip -/

/-- The tracks of `T` that are joined to `U` by crossings of tracks other than `r`. -/
def around (A : List (ℕ × ℕ)) (U T : List ℕ) (r N : ℕ) : List ℕ :=
  let c := classes N (A.filter fun p => decide (p.1 ≠ r ∧ p.2 ≠ r))
  T.filter fun t => decide (t ≠ r) && U.any fun u => decide (c.getD t 0 = c.getD u 0)

/-- The first color that exactly one double of the block `b` has. -/
def once (D : Oc) (phi : List Col) (b : ℕ) : Option Col :=
  nz.find? fun c => decide (((D.dbl b).filter fun t => decide (clr phi t = c)).length = 1)

/-- The forbidden colors of `t`: `t` shall have the color `once D phi b` iff it had it before, where
`b ≠ b1` is its block with empty support. -/
def guard (D : Oc) (b1 : ℕ) (phi : List Col) (t : ℕ) : List Col :=
  match D.bks.find? fun b => decide (b ≠ b1 ∧ (D.supp b).length = 0 ∧ t ∈ D.dbl b) with
  | none => []
  | some b => nz.filter fun c => decide (¬ (some c = once D phi b ↔ some (clr phi t) = once D phi b))

/-- The flip: `r` gets the color `cB`, what hangs at `U` without `r` stays, the rest is filled again. -/
def reb (A : List (ℕ × ℕ)) (D : Oc) (n : ℕ) (U T : List ℕ) (N : ℕ) (g : List Col) (P r b1 : ℕ) :
    List Col :=
  fill A D ((List.range n).map fun b => if b = P ∨ b = b1 ∨ (D.supp b).length = 0 then none else some none)
    ((List.range N).map fun t => guard D b1 g t) (around A U T r N ++ [r]) (g.set r (0, 1)) T

/-- The colors of the four tracks. -/
def base (N s s1 t1 t2 : ℕ) : List Col :=
  ((((List.replicate N 0).set t2 (0, 1)).set t1 (1, 0)).set s1 (1, 0)).set s (1, 1)

/-- The candidates for one choice of the names of the four tracks and of the block `P`: pairs (base, flip). -/
def tryP (A : List (ℕ × ℕ)) (D : Oc) (k0 : List Kd) (U T : List ℕ) (N s s1 t1 t2 P : ℕ) :
    List (List Col × List Col) :=
  if good A D (k0.set P none) U (base N s s1 t1 t2) then
    let e := fill A D (k0.set P (some (some (1, 0)))) [] U (base N s s1 t1 t2) T
    let g := fill A D (k0.set P none) [] U (base N s s1 t1 t2) T
    (e, e) :: (g, g) :: (T.filter fun r => decide (r ∉ U ∧ (s, r) ∈ A ∧ clr g r = (1, 0))).flatMap fun r =>
      D.bks.map fun b1 => (g, reb A D k0.length U T N g P r b1)
  else []

/-- All choices of the four names and of the block. -/
def flips (A : List (ℕ × ℕ)) (D : Oc) (k0 : List Kd) (U T : List ℕ) (N : ℕ) :
    List (List Col × List Col) :=
  U.flatMap fun s => U.flatMap fun s1 => U.flatMap fun t1 => U.flatMap fun t2 =>
    D.bks.flatMap fun P => tryP A D k0 U T N s s1 t1 t2 P

/-! ## 6. From axes to corner colors: `RingPaint.offset` and `pot` as functions

`chi` = table of the axes (colors of the tracks) of all sides, `lk` = table of links. -/

/-- The color at the first end of the side `s`, if it is 0 at the side 0 of the quad. -/
def wsN (chi : List Col) (s : ℕ) : Col :=
  if s % 4 = 0 then 0
  else if s % 4 = 1 then clr chi (4 * (s / 4))
  else if s % 4 = 2 then clr chi (4 * (s / 4)) + clr chi (4 * (s / 4) + 1)
  else clr chi (4 * (s / 4) + 1)

/-- The sides of the quad `x` that are linked to a quad of `Y`. -/
def into (q : ℕ) (lk Y : List ℕ) (x : ℕ) : List ℕ :=
  (List.range (4 * q)).filter fun s => decide (s / 4 = x ∧ lk.getD s s ≠ s ∧ lk.getD s s / 4 ∈ Y)

/-- A quad of `Y` with at most one link into `Y`. -/
def pleaf (q : ℕ) (lk Y : List ℕ) : Option ℕ := Y.find? fun x => decide ((into q lk Y x).length ≤ 1)

/-- Down: take the leaf away. -/
def pdn (q : ℕ) (lk Y : List ℕ) : List ℕ :=
  match pleaf q lk Y with
  | none => Y
  | some x => Y.erase x

/-- Up: the offset of the leaf follows from the quad to which it is linked. -/
def pup (q : ℕ) (lk : List ℕ) (chi : List Col) (Y : List ℕ) (o : List Col) : List Col :=
  match pleaf q lk Y with
  | none => o
  | some x =>
    match (into q lk Y x).head? with
    | none => o
    | some s => o.set x (clr o (lk.getD s s / 4) + (wsN chi s + wsN chi (lk.getD s s) + clr chi s))

/-- The colors at the first ends of all sides, for the quads `K`. -/
def potL (q : ℕ) (K lk : List ℕ) (chi : List Col) : List Col :=
  let o := ud (pdn q lk) (pup q lk chi) (fun _ => List.replicate q 0) K.length K
  (List.range (4 * q)).map fun s => clr o (s / 4) + wsN chi s

/-! ## 7. Signed pairs, one piece, the tests -/

/-- The colors of the two ends of the side `s`. -/
def fg (f : List CC) (s : ℕ) : CC := f.getD s (0, 0)

/-- The signed pair of the side `s` (`spS`). -/
def sg (f : List CC) (s : ℕ) : SP :=
  if s % 2 = 0 then sp (fg f s).1 (fg f s).2 else neg (sp (fg f s).1 (fg f s).2)

/-- `1 + ip x y`. -/
def ip1 (x y : SP) : ℕ := if x.1 ≠ y.1 then 1 else if x = y then 2 else 0

/-- Two sides of `B` with opposite pairs, whose axis no other side of `B` has. -/
def twin (f : List CC) (B : List ℕ) : Option (ℕ × ℕ) :=
  (B.flatMap fun p => B.map fun r => (p, r)).find? fun e =>
    decide (e.1 ≠ e.2 ∧ sg f e.2 = neg (sg f e.1)) &&
      B.all fun r => decide (r = e.1 ∨ r = e.2 ∨ (sg f r).1 ≠ (sg f e.1).1)

/-- The block `B` is good (`GoodS`). -/
def goodL (f : List CC) (B : List ℕ) : Bool :=
  (cols.any fun c => decide ((B.filter fun p => decide ((sg f p).1 = c)).length % 2 = 1)) || (twin f B).isSome

/-- The number of breaks in the quad `x`. -/
def bqL (f : List CC) (x : ℕ) : ℕ :=
  ((List.range 4).filter fun i => decide ((fg f (4 * x + i)).2 ≠ (fg f (4 * x + (i + 1) % 4)).1)).length

/-- A piece of the net, that is, a set of quads joined by hard links, with the tables of the complex.  Tables
of links give for every side the side to which it is linked, or the side itself if there is none. -/
structure Pc where
  /-- The number of all quads of the complex. -/
  q : ℕ
  /-- The quads of the piece. -/
  K : List ℕ
  /-- The hard links: those inside the pieces. -/
  lk : List ℕ
  /-- The links of the net now. -/
  soft : List ℕ
  /-- The links of the net at the start. -/
  soft0 : List ℕ
  /-- For every quad: whether it is straight. -/
  stx : List Bool

/-- The side `s` belongs to the piece. -/
def Pc.inn (P : Pc) (s : ℕ) : Bool := decide (s / 4 ∈ P.K)

/-- The sides of the piece. -/
def Pc.Sd (P : Pc) : List ℕ := (List.range (4 * P.q)).filter fun s => P.inn s

/-- Its exits. -/
def Pc.ex (P : Pc) : List ℕ := P.Sd.filter fun s => decide (P.soft0.getD s s ≠ s)

/-- Its sides that are linked to other pieces now. -/
def Pc.T (P : Pc) : List ℕ := P.Sd.filter fun s => decide (P.soft.getD s s ≠ s) && !P.inn (P.soft.getD s s)

/-- Its sides that are linked to the piece itself now. -/
def Pc.KK (P : Pc) : List ℕ := P.Sd.filter fun s => decide (P.soft.getD s s ≠ s) && P.inn (P.soft.getD s s)

/-- The hard links of the piece. -/
def Pc.lkK (P : Pc) : List ℕ := (List.range (4 * P.q)).map fun s => if P.inn s then P.lk.getD s s else s

/-- The blocks: a side without link is alone, two linked sides are a block, and all sides with links to
the rest are the block `4 q`. -/
def Pc.bk (P : Pc) : List ℕ := (List.range (4 * P.q)).map fun s =>
  if P.soft.getD s s = s then s
  else if P.inn (P.soft.getD s s) then min s (P.soft.getD s s) else 4 * P.q

/-- The piece has a cycle. -/
def Pc.h1 (P : Pc) : Bool :=
  decide (P.K.length ≤ (P.Sd.filter fun s => decide (P.lk.getD s s ≠ s)).length / 2)

/-- `f` paints the piece (`Paints`). -/
def Pc.paints (P : Pc) (f : List CC) : Bool :=
  (P.Sd.all fun s => decide ((fg f s).1 ≠ (fg f s).2 ∧
    (P.lk.getD s s = s ∨ fg f (P.lk.getD s s) = ((fg f s).2, (fg f s).1)))) &&
  P.K.all fun x => (cols.all fun c => (List.range 4).any fun i =>
      decide ((fg f (4 * x + i)).1 = c ∨ (fg f (4 * x + i)).2 = c)) &&
    (!P.stx.getD x false || decide (bqL f x = 0))

/-- What the piece pays: twice its breaks, and its own links. -/
def Pc.cost (P : Pc) (f : List CC) : ℕ :=
  2 * (P.K.map fun x => bqL f x).sum + (P.KK.map fun p => ip1 (sg f p) (sg f (P.soft.getD p p))).sum

/-- Twice the number of cycles. -/
def Pc.h2 (P : Pc) : ℕ := if P.h1 then 2 else 0

/-- `f` is an answer for the piece. -/
def Pc.fine1 (P : Pc) (f : List CC) : Bool :=
  P.paints f &&
    decide (P.cost f + (if 0 < P.T.length ∧ goodL f P.T = false then 2 else 0) ≤ P.h2 + P.KK.length)

/-- The pair `f, g` is an answer for the piece. -/
def Pc.fine2 (P : Pc) (f g : List CC) : Bool :=
  let p := P.T.getD 0 0
  let r := P.T.getD 1 0
  decide (P.T.length = 2) && P.paints f && P.paints g &&
    decide (sg f r = sg f p ∧ sg g r = neg (sg g p) ∧
      P.cost f ≤ P.h2 + P.KK.length ∧ P.cost g ≤ P.h2 + 2 + P.KK.length)

/-! ## 8. A piece without cycle -/

/-- The table of the tracks for the links `lk`. -/
def tracksN (N : ℕ) (lk : List ℕ) : List ℕ :=
  classes N ((List.range N).flatMap fun s => [(s, opN s), (s, lk.getD s s)])

/-- The pairs of tracks that cross in a quad. -/
def prsN (Sd tr : List ℕ) : List (ℕ × ℕ) := Sd.map fun s => (tr.getD s 0, tr.getD (nxs s) 0)

/-- The color of its track for every side. -/
def axes (N : ℕ) (tr : List ℕ) (phi : List Col) : List Col :=
  (List.range N).map fun s => clr phi (tr.getD s 0)

/-- Both corner colors of every side, from the first one and the axis (`RingPaint.f0`). -/
def fw0 (N : ℕ) (w chi : List Col) : List CC := (List.range N).map fun s => (clr w s, clr w s + clr chi s)

/-- The table of the tracks. -/
def Pc.tr (P : Pc) : List ℕ := tracksN (4 * P.q) P.lkK

/-- The tracks of the piece. -/
def Pc.trs (P : Pc) : List ℕ := (P.Sd.map fun s => P.tr.getD s 0).dedup

/-- The exits in blocks of even size. -/
def Pc.D (P : Pc) : Oc :=
  ⟨P.ex.filter fun e =>
      decide ((P.ex.filter fun x => decide (P.bk.getD x 0 = P.bk.getD e 0)).length % 2 = 0), P.tr, P.bk⟩

/-- The core. -/
def Pc.U (P : Pc) : List ℕ := core (prsN P.Sd P.tr) P.D (P.D.kinds (4 * P.q + 1)) P.trs

/-- The coloring of the corners for the colors `phi` of the tracks. -/
def Pc.paintT (P : Pc) (phi : List Col) : List CC :=
  fw0 (4 * P.q) (potL P.q P.K P.lkK (axes (4 * P.q) P.tr phi)) (axes (4 * P.q) P.tr phi)

/-- The system of the core: the entries whose track is in it. -/
def Pc.DU (P : Pc) : Oc := ⟨P.D.E.filter fun e => decide (P.D.t e ∈ P.U), P.tr, P.bk⟩

/-- The candidates for a piece without cycle: pairs of colorings. -/
def treeC (P : Pc) : List (List CC × List CC) :=
  let A := prsN P.Sd P.tr
  let k := P.D.kinds (4 * P.q + 1)
  let x := P.paintT (fill A P.D k [] P.U (msolve A P.U P.DU (4 * P.q)) P.trs)
  (x, x) :: (flips A P.D k P.U P.trs (4 * P.q)).map fun g => (P.paintT g.1, P.paintT g.2)

/-! ## 9. A piece with one cycle

`a`, `b` = sides of the ring at a quad with an arm, `js = [a1, a2, a3]`. -/

/-- The links without the one at `a`. -/
def cutN (lk : List ℕ) (a : ℕ) : List ℕ :=
  (List.range lk.length).map fun s => if s = a ∨ s = lk.getD a a then s else lk.getD s s

/-- The arm: the sides that hang at the third side of the quad of `a` (`Ring.arm`). -/
def armN (q : ℕ) (lk : List ℕ) (a : ℕ) : List ℕ :=
  let c := classes q (((List.range (4 * q)).map fun s => (s / 4, lk.getD s s / 4)).filter fun p =>
    decide (p.1 ≠ a / 4 ∧ p.2 ≠ a / 4))
  let b := nxs a
  let l := lk.getD b b
  (List.range (4 * q)).filter fun s =>
    decide (s = b ∨ s = opN b ∨ (l ≠ b ∧ c.getD (s / 4) 0 = c.getD (l / 4) 0))

/-- At `s` and opposite of `s` there are links, and the side after the next one is a wall. -/
def okA (P : Pc) (s : ℕ) : Bool :=
  let c := opN (nxs s)
  decide (P.lkK.getD s s ≠ s ∧ P.lkK.getD (opN s) (opN s) ≠ opN s ∧ P.lkK.getD c c = c ∧ P.soft0.getD c c = c)

/-- All choices of three such sides in different quads. -/
def triples (P : Pc) : List (List ℕ) :=
  let S := P.Sd.filter fun s => okA P s
  S.flatMap fun a => S.flatMap fun b =>
    (S.filter fun c => decide (a / 4 ≠ b / 4 ∧ a / 4 ≠ c / 4 ∧ b / 4 ≠ c / 4)).map fun c => [a, b, c]

/-- The colors of the corners if the ring is cut at `b` and the arm of `b` is shifted by `m`. -/
def shift (P : Pc) (chi : List Col) (b : ℕ) (m : Col) : List CC :=
  let w := potL P.q P.K (cutN P.lkK b) chi
  let ar := armN P.q P.lkK b
  fw0 (4 * P.q) ((List.range (4 * P.q)).map fun s => clr w s + if s ∈ ar then m else 0) chi

/-- All ways to close the cycle (`RingPaint.painter`): where, the shift of the arm, the colors of the wall. -/
def shut (P : Pc) (tr js : List ℕ) (phi : List Col) : List (List CC) :=
  let chi := axes (4 * P.q) tr phi
  js.flatMap fun b => cols.flatMap fun m =>
    let f := shift P chi b m
    let l := fg f (P.lkK.getD b b)
    cols.flatMap fun u1 => cols.map fun u2 => (f.set b (l.2, l.1)).set (opN (nxs b)) (u1, u2)

/-! One level: the region cut at `a`. -/

/-- The table of the tracks. -/
def ltr (P : Pc) (a : ℕ) : List ℕ := tracksN (4 * P.q) (cutN P.lkK a)

/-- The tracks. -/
def lT (P : Pc) (a : ℕ) : List ℕ := (P.Sd.map fun s => (ltr P a).getD s 0).dedup

/-- The track of `a`. -/
def lc1 (P : Pc) (a : ℕ) : ℕ := (ltr P a).getD a 0

/-- The track of the other end of the link that is cut. -/
def lc2 (P : Pc) (a : ℕ) : ℕ := (ltr P a).getD (P.lkK.getD a a) 0

/-- The track of the arm. -/
def lrr (P : Pc) (a : ℕ) : ℕ := (ltr P a).getD (nxs a) 0

/-- The crossings (`(R.L i).Adj`). -/
def lA (P : Pc) (a : ℕ) : List (ℕ × ℕ) := prsN P.Sd (ltr P a)

/-- The crossings and the pair `c1, c2` (`R.Hh i`). -/
def lH (P : Pc) (a : ℕ) : List (ℕ × ℕ) := lA P a ++ [(lc1 P a, lc2 P a), (lc2 P a, lc1 P a)]

/-- The same and the pair `c2, rr` (`R.AdjP i`). -/
def lAP (P : Pc) (a : ℕ) : List (ℕ × ℕ) := lH P a ++ [(lc2 P a, lrr P a), (lrr P a, lc2 P a)]

/-- The entries (`R.D blk i`). -/
def lD (P : Pc) (a : ℕ) : Oc := ⟨P.ex, ltr P a, P.bk⟩

/-- The kinds of the blocks (`R.kd blk i`). -/
def lk (P : Pc) (a : ℕ) : List Kd := (lD P a).kinds (4 * P.q + 1)

/-- The core. -/
def lU (P : Pc) (a : ℕ) : List ℕ := core (lAP P a) (lD P a) (lk P a) (lT P a)

/-- The entries of the core with one more block 0 (`R.D4 blk i X`); all other blocks are shifted by 1. -/
def lD4 (P : Pc) (a : ℕ) : Oc :=
  let n1 := P.lkK.getD a a
  let n2 := opN (nxs a)
  ⟨(n1 :: n2 :: P.ex.filter fun e => decide ((ltr P a).getD e 0 ∈ lU P a)).dedup, ltr P a,
    ((P.bk.map fun b => b + 1).set n1 0).set n2 0⟩

/-- All colors 0. -/
def zer (P : Pc) : List Col := List.replicate (4 * P.q) 0

/-- The tracks of the arm. -/
def lat (P : Pc) (a : ℕ) : List ℕ := (armN P.q P.lkK a).map fun s => (ltr P a).getD s 0

/-- The core tracks of the arm, colored alone. -/
def lfy (P : Pc) (a : ℕ) : List Col :=
  fill (lAP P a) (lD P a) (lk P a) [] [] (zer P) ((lU P a).filter fun t => decide (t ∈ lat P a))

/-- The other core tracks, colored alone. -/
def lfz (P : Pc) (a : ℕ) : List Col :=
  fill (lAP P a) (lD P a) (lk P a) [] [] (zer P) ((lU P a).filter fun t => decide (t ∉ lat P a))

/-- The two parts together, the arm turned by `j`. -/
def lg (P : Pc) (a : ℕ) (j : Fin 3) : List Col :=
  let y := lfy P a
  let z := lfz P a
  let U := lU P a
  let ar := lat P a
  (List.range (4 * P.q)).map fun t => if t ∈ U ∧ t ∈ ar then tnH j (clr y t) else clr z t

/-- From colors of the core to colorings of the piece, if the colors are good. -/
def lgo (P : Pc) (js : List ℕ) (a : ℕ) (g : List Col) : List (List CC) :=
  if good (lAP P a) (lD P a) (lk P a) (lU P a) g then
    shut P (ltr P a) js (fill (lAP P a) (lD P a) (lk P a) [] (lU P a) g (lT P a)) else []

/-- First stage: the track of `a` comes back to `a`, or arm and rest of the core are colored alone. -/
def lvlA (P : Pc) (js : List ℕ) (a : ℕ) : List (List CC) :=
  if lc1 P a = lc2 P a then
    shut P (ltr P a) js (fill (lA P a) (lD P a) (lk P a) [] [] (zer P) (lT P a))
  else ([0, 1, 2] : List (Fin 3)).flatMap fun j => lgo P js a (lg P a j)

/-- Second stage: `msolve` for the core with the extra block. -/
def lvlB (P : Pc) (js : List ℕ) (a : ℕ) : List (List CC) :=
  lgo P js a (msolve (lH P a) (lU P a) (lD4 P a) (4 * P.q))

/-- The color of the track of `s` at level `i` in the common coloring. -/
def axN (P : Pc) (i a s : ℕ) : Col :=
  let t := (ltr P a).getD s 0
  if t = lc1 P a ∨ t = lc2 P a then nz.getD (i % 3) 0
  else if t = lrr P a then nz.getD ((i + 1) % 3) 0 else nz.getD ((i + 2) % 3) 0

/-- The sides in the cores of the three levels, with the number of the level. -/
def lW (P : Pc) (js : List ℕ) : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun i =>
    (P.Sd.filter fun s => decide ((ltr P (js.getD i 0)).getD s 0 ∈ lU P (js.getD i 0))).map fun s => (i, s)

/-- The common coloring of the three cores (`RingMix.common`). -/
def lgC (P : Pc) (js : List ℕ) : List Col :=
  let W := lW P js
  let tr := ltr P (js.getD 0 0)
  (List.range (4 * P.q)).map fun x =>
    match W.find? fun e => decide (tr.getD e.2 0 = x) with
    | none => 0
    | some e => axN P e.1 (js.getD e.1 0) e.2

/-- Third stage: all three levels fail. -/
def lvlC (P : Pc) (js : List ℕ) : List (List CC) :=
  let a0 := js.getD 0 0
  shut P (ltr P a0) js (fill (lA P a0) (lD P a0) (lk P a0) []
    ((lW P js).map fun e => (ltr P a0).getD e.2 0).dedup (lgC P js) (lT P a0))

/-- The candidates for a piece with one cycle. -/
def ringC (P : Pc) : List (List CC) := (triples P).flatMap fun js =>
  (js.flatMap fun a => lvlA P js a) ++ (js.flatMap fun a => lvlB P js a) ++ lvlC P js

/-! ## 10. One piece: one good coloring, or the pair (base, flip) -/

/-- The candidates. -/
def cands (P : Pc) : List (List CC × List CC) := if P.h1 then (ringC P).map fun f => (f, f) else treeC P

/-- The first candidate that passes one of the tests: a list with one or two colorings. -/
def piece (P : Pc) : List (List CC) :=
  match (cands P).find? fun c => P.fine1 c.1 || P.fine1 c.2 || P.fine2 c.1 c.2 with
  | none => [List.replicate (4 * P.q) (0, 0)]
  | some c => if P.fine1 c.1 then [c.1] else if P.fine1 c.2 then [c.2] else [c.1, c.2]

/-! ## 11. The net: `RightAngle/Induct.lean` as a function -/

/-- The tables of the net that do not change while the pieces are taken out. -/
structure Nt where
  /-- The number of quads. -/
  q : ℕ
  /-- For every quad the name of its piece. -/
  pcs : List ℕ
  /-- The hard links. -/
  hard : List ℕ
  /-- The links of the net at the start. -/
  soft0 : List ℕ
  /-- For every quad: whether it is straight. -/
  stx : List Bool

/-- The piece with the name `K`, for the links `soft` of the net. -/
def Nt.pc (C : Nt) (K : ℕ) (soft : List ℕ) : Pc :=
  ⟨C.q, (List.range C.q).filter fun x => decide (C.pcs.getD x 0 = K), C.hard, soft, C.soft0, C.stx⟩

/-- The links without those of the piece `K` (`Net.del`). -/
def Nt.dl (C : Nt) (K : ℕ) (lk : List ℕ) : List ℕ := (List.range (4 * C.q)).map fun s =>
  if C.pcs.getD (s / 4) 0 = K ∨ C.pcs.getD (lk.getD s s / 4) 0 = K then s else lk.getD s s

/-- The links `lk` join all pieces of `X`. -/
def Nt.conn (C : Nt) (X lk : List ℕ) : Bool :=
  let c := classes C.q ((List.range (4 * C.q)).map fun s =>
    (C.pcs.getD (s / 4) 0, C.pcs.getD (lk.getD s s / 4) 0))
  X.all fun x => X.all fun y => decide (c.getD x 0 = c.getD y 0)

/-- A piece whose removal leaves the rest connected.  The state: names of the pieces, links. -/
def Nt.top (C : Nt) (st : List ℕ × List ℕ) : Option ℕ :=
  st.1.find? fun K => C.conn (st.1.erase K) (C.dl K st.2)

/-- The links after the piece `K` was taken out.  If its answer is one coloring in which two links to the
rest have opposite pairs of an axis of their own, the two partners are linked (`Net.add`). -/
def Nt.nxt (C : Nt) (K : ℕ) (lk : List ℕ) : List ℕ :=
  let G := piece (C.pc K lk)
  if G.length = 1 then
    match twin (G.getD 0 []) (C.pc K lk).T with
    | none => C.dl K lk
    | some e => ((C.dl K lk).set (lk.getD e.1 0) (lk.getD e.2 0)).set (lk.getD e.2 0) (lk.getD e.1 0)
  else C.dl K lk

/-- Down: take a piece out. -/
def Nt.dn (C : Nt) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  match C.top st with
  | none => st
  | some K => (st.1.erase K, C.nxt K st.2)

/-- A turn of the four colors that fixes 0, and a shift. -/
def tu (x : Fin 3 × Col) (c : Col) : Col := tnH x.1 c + x.2

/-- The same for the colors of the two ends of a side. -/
def tu2 (x : Fin 3 × Col) (c : CC) : CC := (tu x c.1, tu x c.2)

/-- All twelve. -/
def turns : List (Fin 3 × Col) := ([0, 1, 2] : List (Fin 3)).flatMap fun i => cols.map fun b => (i, b)

/-- What the coloring `y.1` of the piece `P` costs next to the coloring `F` of the rest turned by `y.2`. -/
def Pc.val (P : Pc) (F : List CC) (y : List CC × (Fin 3 × Col)) : ℕ :=
  P.cost y.1 + 2 * (P.T.map fun p => ip1 (sg y.1 p) (sg (F.map fun c => tu2 y.2 c) (P.soft.getD p p))).sum

/-- The coloring `y.1` on the piece `P`, the turned coloring `F` elsewhere. -/
def Pc.glue (P : Pc) (F : List CC) (y : List CC × (Fin 3 × Col)) : List CC :=
  (List.range (4 * P.q)).map fun s => if P.inn s then fg y.1 s else tu2 y.2 (fg F s)

/-- Up: put the piece back, with the cheapest answer and turn. -/
def Nt.up (C : Nt) (st : List ℕ × List ℕ) (F : List CC) : List CC :=
  match C.top st with
  | none => F
  | some K =>
    let P := C.pc K st.2
    match ((piece P).flatMap fun f => turns.map fun x => (f, x)).argmin fun y => P.val F y with
    | none => F
    | some y => P.glue F y

/-- The coloring of the whole net. -/
def Nt.net (C : Nt) : List CC :=
  let X := C.pcs.dedup
  ud C.dn C.up (fun _ => List.replicate (4 * C.q) (0, 0)) X.length (X, C.soft0)

/-! ## 12. The whole: `RightAngle/Whole.lean` as a function -/

/-- The side to which `s` is glued, `s` if there is none. -/
def glN (q : ℕ) (Gl : List ℕ) (s : ℕ) : ℕ :=
  let a := Gl.getD s 0
  if 0 < a ∧ a ≤ 4 * q then a - 1 else s

/-- The side `i` (modulo 4) of the quad `x` is glued. -/
def isL (q : ℕ) (Gl : List ℕ) (x i : ℕ) : Bool := decide (glN q Gl (4 * x + i % 4) ≠ 4 * x + i % 4)

/-- The quad `x` is straight. -/
def stN (q : ℕ) (Gl : List ℕ) (x : ℕ) : Bool :=
  (List.range 4).any fun i =>
    isL q Gl x i && !isL q Gl x (i + 1) && isL q Gl x (i + 2) && !isL q Gl x (i + 3)

/-- The link at `s` has a straight quad at one end. -/
def sfN (q : ℕ) (Gl : List ℕ) (s : ℕ) : Bool := stN q Gl (s / 4) || stN q Gl (glN q Gl s / 4)

/-- The hard links: no straight quad. -/
def hardN (q : ℕ) (Gl : List ℕ) : List ℕ :=
  (List.range (4 * q)).map fun s => if sfN q Gl s then s else glN q Gl s

/-- The other links: those of the net. -/
def softN (q : ℕ) (Gl : List ℕ) : List ℕ :=
  (List.range (4 * q)).map fun s => if sfN q Gl s then glN q Gl s else s

/-- The names of the pieces: a table for the quads. -/
def pcsN (q : ℕ) (Gl : List ℕ) : List ℕ :=
  classes q ((List.range (4 * q)).map fun s => (s / 4, (hardN q Gl).getD s s / 4))

/-- The net of the complex. -/
def ntOf (q : ℕ) (Gl : List ℕ) : Nt :=
  ⟨q, pcsN q Gl, hardN q Gl, softN q Gl, (List.range q).map fun x => stN q Gl x⟩

/-- The colors of the side `s`, at a slave side those of its partner (`Whole.pre`, `Slave`). -/
def preN (C : Nt) (F : List CC) (s : ℕ) : CC :=
  let t := C.soft0.getD s s
  if t ≠ s ∧ C.stx.getD (s / 4) false = true ∧ (C.stx.getD (t / 4) false = false ∨ s % 2 = 1)
  then ((fg F t).2, (fg F t).1) else fg F s

/-- The sides of a straight quad with links at `i` and `i + 2`: a constant table, taken from the lemma
`strip`. -/
def strp (x : Fin 4 × CC × CC × Fin 4) : CC :=
  if h : x.2.1.1 ≠ x.2.1.2 ∧ x.2.2.1.1 ≠ x.2.2.1.2 then
    (strip x.1 x.2.1 x.2.2.1 h.1 h.2).choose x.2.2.2 else 0

/-- `s` modulo 4. -/
def mod4 (s : ℕ) : Fin 4 := ⟨s % 4, Nat.mod_lt _ (by decide)⟩

/-- The first linked side of the straight quad `x`. -/
def fstL (q : ℕ) (Gl : List ℕ) (x : ℕ) : Fin 4 := if isL q Gl x 0 then 0 else 1

/-- The colors of all sides. -/
def colC (q : ℕ) (Gl : List ℕ) : List CC :=
  let C := ntOf q Gl
  let F := C.net
  (List.range (4 * q)).map fun s =>
    if C.stx.getD (s / 4) false then
      strp (fstL q Gl (s / 4), preN C F (4 * (s / 4) + (fstL q Gl (s / 4)).val),
        preN C F (4 * (s / 4) + ((fstL q Gl (s / 4)).val + 2) % 4), mod4 s)
    else preN C F s

/-- **The function.**  The colors of the two ends of all sides, as numbers below 4. -/
def col (q : ℕ) (Gl : List ℕ) : List (ℕ × ℕ) := (colC q Gl).map fun c => (colN c.1, colN c.2)

/-! ## Encodings: colors and the three structures -/

instance : Enc (ZMod 2) := inferInstanceAs (Enc (Fin 2))
instance : BddSize (ZMod 2) := inferInstanceAs (BddSize (Fin 2))

/-- A function on a finite type is a constant table. -/
theorem _root_.Algorithm.Poly.of_fintype {α β : Type} [Fintype α] [Enc α] [Enc β] (f : α → β) : Poly f := by
  classical
  have h : ∀ l : List α, Poly fun a : α => if a ∈ l then some (f a) else none := by
    intro l
    induction l with
    | nil => simpa using (Poly.const (α := α) (none : Option β))
    | cons b l ih =>
      refine Poly.of_eq (f := fun a => if a = b then some (f b) else
        if a ∈ l then some (f a) else none) ?_ fun a => ?_
      · exact Poly.ite (Poly.decide_eq .id (.const b)) (.const _) ih
      · by_cases h : a = b
        · subst h; simp
        · simp [h]
  exact Poly.of_some ((h Finset.univ.toList).of_eq fun a => by simp)

section PolyCol
variable {α : Type} [Enc α]

@[fun_prop] theorem poly_col_add {f g : α → Col} (hf : Poly f) (hg : Poly g) :
    Poly fun a => f a + g a :=
  (Poly.of_fintype fun p : Col × Col => p.1 + p.2).comp (hf.pair hg)

@[fun_prop] theorem poly_col_sum {l : α → List Col} (hl : Poly l) : Poly fun a => (l a).sum := by
  simp only [List.sum]
  exact Poly.foldr_bdd hl (.const _) (by poly)

end PolyCol

/-- The fields as a tuple. -/
def Oc.toTuple (D : Oc) : List ℕ × List ℕ × List ℕ := (D.E, D.tr, D.blk)

theorem Oc.toTuple_injective : Function.Injective Oc.toTuple := by
  rintro ⟨⟩ ⟨⟩ h; simpa [Oc.toTuple] using h

instance : Enc Oc := Enc.of Oc.toTuple Oc.toTuple_injective

theorem size_oc (D : Oc) : size D = size D.toTuple := rfl

@[fun_prop] theorem Oc.poly_toTuple : Poly Oc.toTuple := .enc_of _ Oc.toTuple_injective
@[fun_prop] theorem Oc.poly_E : Poly Oc.E := (by poly : Poly fun D : Oc => D.toTuple.1)
@[fun_prop] theorem Oc.poly_tr : Poly Oc.tr := (by poly : Poly fun D : Oc => D.toTuple.2.1)
@[fun_prop] theorem Oc.poly_blk : Poly Oc.blk := (by poly : Poly fun D : Oc => D.toTuple.2.2)

@[fun_prop]
theorem Oc.poly_mk : Poly fun p : List ℕ × List ℕ × List ℕ => Oc.mk p.1 p.2.1 p.2.2 :=
  .of_enc_of _ Oc.toTuple_injective (by simp only [Oc.toTuple]; poly)

/-- The fields as a tuple. -/
def Pc.toTuple (P : Pc) : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List Bool :=
  (P.q, P.K, P.lk, P.soft, P.soft0, P.stx)

theorem Pc.toTuple_injective : Function.Injective Pc.toTuple := by
  rintro ⟨⟩ ⟨⟩ h; simpa [Pc.toTuple] using h

instance : Enc Pc := Enc.of Pc.toTuple Pc.toTuple_injective

@[fun_prop] theorem Pc.poly_toTuple : Poly Pc.toTuple := .enc_of _ Pc.toTuple_injective
@[fun_prop] theorem Pc.poly_q : Poly Pc.q := (by poly : Poly fun P : Pc => P.toTuple.1)
@[fun_prop] theorem Pc.poly_K : Poly Pc.K := (by poly : Poly fun P : Pc => P.toTuple.2.1)
@[fun_prop] theorem Pc.poly_lk : Poly Pc.lk := (by poly : Poly fun P : Pc => P.toTuple.2.2.1)
@[fun_prop] theorem Pc.poly_soft : Poly Pc.soft := (by poly : Poly fun P : Pc => P.toTuple.2.2.2.1)
@[fun_prop] theorem Pc.poly_soft0 : Poly Pc.soft0 :=
  (by poly : Poly fun P : Pc => P.toTuple.2.2.2.2.1)
@[fun_prop] theorem Pc.poly_stx : Poly Pc.stx := (by poly : Poly fun P : Pc => P.toTuple.2.2.2.2.2)

@[fun_prop]
theorem Pc.poly_mk : Poly fun p : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List Bool =>
    Pc.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 :=
  .of_enc_of _ Pc.toTuple_injective (by simp only [Pc.toTuple]; poly)

/-- The fields as a tuple. -/
def Nt.toTuple (C : Nt) : ℕ × List ℕ × List ℕ × List ℕ × List Bool :=
  (C.q, C.pcs, C.hard, C.soft0, C.stx)

theorem Nt.toTuple_injective : Function.Injective Nt.toTuple := by
  rintro ⟨⟩ ⟨⟩ h; simpa [Nt.toTuple] using h

instance : Enc Nt := Enc.of Nt.toTuple Nt.toTuple_injective

@[fun_prop] theorem Nt.poly_toTuple : Poly Nt.toTuple := .enc_of _ Nt.toTuple_injective
@[fun_prop] theorem Nt.poly_q : Poly Nt.q := (by poly : Poly fun C : Nt => C.toTuple.1)
@[fun_prop] theorem Nt.poly_pcs : Poly Nt.pcs := (by poly : Poly fun C : Nt => C.toTuple.2.1)
@[fun_prop] theorem Nt.poly_hard : Poly Nt.hard := (by poly : Poly fun C : Nt => C.toTuple.2.2.1)
@[fun_prop] theorem Nt.poly_soft0 : Poly Nt.soft0 := (by poly : Poly fun C : Nt => C.toTuple.2.2.2.1)
@[fun_prop] theorem Nt.poly_stx : Poly Nt.stx := (by poly : Poly fun C : Nt => C.toTuple.2.2.2.2)

@[fun_prop]
theorem Nt.poly_mk : Poly fun p : ℕ × List ℕ × List ℕ × List ℕ × List Bool =>
    Nt.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  .of_enc_of _ Nt.toTuple_injective (by simp only [Nt.toTuple]; poly)

/-! ## The equations of `ud` -/

section Ud
variable {σ ρ : Type} {d : σ → σ} {u : σ → ρ → ρ} {z : σ → ρ} {n : ℕ} {a : σ}

@[simp] theorem ud_zero : ud d u z 0 a = z a := rfl

theorem ud_succ : ud d u z (n + 1) a = u a (ud d u z n (d a)) := rfl

/-- As a run down and a run up. -/
theorem ud_eq (d : σ → σ) (u : σ → ρ → ρ) (z : σ → ρ) (n : ℕ) (a : σ) :
    ud d u z n a = ((List.range n).map fun i => d^[i] a).foldr u (z (d^[n] a)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [ud_succ, ih, List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map]
    rfl

/-- A property that `z` has and `u` keeps. -/
theorem ud_ind {J : ρ → Prop} (hz : ∀ a, J (z a)) (hu : ∀ a r, J r → J (u a r)) (n : ℕ) (a : σ) :
    J (ud d u z n a) := by
  induction n generalizing a with
  | zero => exact hz a
  | succ n ih => exact hu _ _ (ih _)

/-- If nothing is to do, nothing is done. -/
theorem ud_fix (hd : d a = a) (hu : ∀ r, u a r = r) (n : ℕ) : ud d u z n a = z a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ud_succ, hd, hu, ih]

end Ud

/-! ## Entries of tables -/

section Tables
variable {α : Type*}

theorem getD_map_range (f : ℕ → α) {n i : ℕ} (h : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_of_le {l : List α} {i : ℕ} (h : l.length ≤ i) (d : α) : l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, h]

/-- For an index inside the default value doesn't matter. -/
theorem getD_congr {l : List α} {i : ℕ} (h : i < l.length) (d d' : α) : l.getD i d = l.getD i d' := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_mem {l : List α} {i : ℕ} (h : i < l.length) (d : α) : l.getD i d ∈ l := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set (l : List α) (i j : ℕ) (x d : α) :
    (l.set i x).getD j d = if i = j ∧ i < l.length then x else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h' : i < l.length
    · simp [h']
    · simp [h']
  · simp [h]

theorem getD_set_self {l : List α} {i : ℕ} (h : i < l.length) (x d : α) : (l.set i x).getD i d = x := by
  rw [getD_set, ite_eq_left ⟨rfl, h⟩]

theorem getD_set_ne {i j : ℕ} (h : i ≠ j) (l : List α) (x d : α) :
    (l.set i x).getD j d = l.getD j d := by
  rw [getD_set, ite_eq_right fun h' => h h'.1]

theorem getD_map {β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

end Tables

/-! ### Colors of tracks and sides -/

theorem clr_map_range (f : ℕ → Col) {n i : ℕ} (h : i < n) : clr ((List.range n).map f) i = f i :=
  getD_map_range f h 0

theorem clr_set (phi : List Col) (t u : ℕ) (c : Col) :
    clr (phi.set t c) u = if t = u ∧ t < phi.length then c else clr phi u := getD_set _ _ _ _ _

theorem clr_set_self {phi : List Col} {t : ℕ} (h : t < phi.length) (c : Col) : clr (phi.set t c) t = c :=
  getD_set_self h _ _

theorem clr_set_ne {t u : ℕ} (h : t ≠ u) (phi : List Col) (c : Col) : clr (phi.set t c) u = clr phi u :=
  getD_set_ne h _ _ _

theorem clr_axes {N : ℕ} {tr : List ℕ} {phi : List Col} {s : ℕ} (h : s < N) :
    clr (axes N tr phi) s = clr phi (tr.getD s 0) := clr_map_range _ h

theorem fg_map_range (f : ℕ → CC) {n i : ℕ} (h : i < n) : fg ((List.range n).map f) i = f i :=
  getD_map_range f h _

theorem fg_set (f : List CC) (s t : ℕ) (c : CC) :
    fg (f.set s c) t = if s = t ∧ s < f.length then c else fg f t := getD_set _ _ _ _ _

theorem fg_fw0 {N : ℕ} {w chi : List Col} {s : ℕ} (h : s < N) :
    fg (fw0 N w chi) s = (clr w s, clr w s + clr chi s) := fg_map_range _ h

theorem mem_nz {c : Col} : c ∈ nz ↔ c ≠ 0 := by revert c; decide

theorem mem_cols (c : Col) : c ∈ cols := by revert c; decide

theorem mem_turns (x : Fin 3 × Col) : x ∈ turns := by revert x; decide

/-- `ip1 x y = 1 + ip x y`. -/
theorem ip1_eq (x y : SP) : (ip1 x y : ℤ) = 1 + ip x y := by
  by_cases h : x.1 = y.1
  · by_cases h' : x.2 = y.2
    · have : x = y := Prod.ext h h'
      subst this
      simp [ip1, ip]
    · have : x ≠ y := fun e => h' (by rw [e])
      simp [ip1, ip, h, h', this]
  · simp [ip1, ip, h]

/-! ### Sides of a piece -/

section Piece
variable {P : Pc} {s : ℕ}

theorem Pc.inn_iff : P.inn s = true ↔ s / 4 ∈ P.K := decide_eq_true_iff

theorem Pc.mem_Sd : s ∈ P.Sd ↔ s < 4 * P.q ∧ s / 4 ∈ P.K := by
  simp [Pc.Sd, Pc.inn]

theorem Pc.mem_ex : s ∈ P.ex ↔ s ∈ P.Sd ∧ P.soft0.getD s s ≠ s := by simp [Pc.ex]

theorem Pc.mem_T : s ∈ P.T ↔ s ∈ P.Sd ∧ P.soft.getD s s ≠ s ∧ P.soft.getD s s / 4 ∉ P.K := by
  simp [Pc.T, Pc.inn]

theorem Pc.mem_KK : s ∈ P.KK ↔ s ∈ P.Sd ∧ P.soft.getD s s ≠ s ∧ P.soft.getD s s / 4 ∈ P.K := by
  simp [Pc.KK, Pc.inn]

theorem Pc.nodup_Sd (P : Pc) : P.Sd.Nodup := List.nodup_range.filter _
theorem Pc.nodup_ex (P : Pc) : P.ex.Nodup := P.nodup_Sd.filter _
theorem Pc.nodup_T (P : Pc) : P.T.Nodup := P.nodup_Sd.filter _
theorem Pc.nodup_KK (P : Pc) : P.KK.Nodup := P.nodup_Sd.filter _
theorem Pc.nodup_trs (P : Pc) : P.trs.Nodup := List.nodup_dedup _
theorem Pc.nodup_DE (P : Pc) : P.D.E.Nodup := P.nodup_ex.filter _
theorem nodup_lT (P : Pc) (a : ℕ) : (lT P a).Nodup := List.nodup_dedup _
theorem nodup_lD4E (P : Pc) (a : ℕ) : (lD4 P a).E.Nodup := List.nodup_dedup _

theorem Pc.getD_lkK (h : s < 4 * P.q) (d : ℕ) :
    P.lkK.getD s d = if P.inn s then P.lk.getD s s else s := getD_map_range _ h d

theorem Pc.getD_bk (h : s < 4 * P.q) (d : ℕ) : P.bk.getD s d =
    if P.soft.getD s s = s then s
    else if P.inn (P.soft.getD s s) then min s (P.soft.getD s s) else 4 * P.q := getD_map_range _ h d

theorem getD_cutN {lk : List ℕ} {a : ℕ} (h : s < lk.length) (d : ℕ) :
    (cutN lk a).getD s d = if s = a ∨ s = lk.getD a a then s else lk.getD s s := getD_map_range _ h d

theorem Nt.getD_dl {C : Nt} {K : ℕ} {lk : List ℕ} (h : s < 4 * C.q) (d : ℕ) :
    (C.dl K lk).getD s d =
      if C.pcs.getD (s / 4) 0 = K ∨ C.pcs.getD (lk.getD s s / 4) 0 = K then s else lk.getD s s :=
  getD_map_range _ h d

end Piece

theorem mem_nbr {A : List (ℕ × ℕ)} {Z : List ℕ} {t u : ℕ} : u ∈ nbr A Z t ↔ u ∈ Z ∧ (t, u) ∈ A := by
  simp [nbr]

theorem mem_prsN {Sd tr : List ℕ} {t u : ℕ} :
    (t, u) ∈ prsN Sd tr ↔ ∃ s ∈ Sd, tr.getD s 0 = t ∧ tr.getD (nxs s) 0 = u := by
  simp [prsN]

/-! ## Down and up: what a round does -/

section Rounds
variable {A : List (ℕ × ℕ)} {D : Oc} {k : List Kd} {F : List (List Col)} {keep Z : List ℕ}

theorem pick_some {t : ℕ} (h : pick A D k F keep Z = some t) :
    t ∈ Z ∧ t ∉ keep ∧ ct A D k Z t + (F.getD t []).length ≤ 2 :=
  ⟨List.mem_of_find?_eq_some h, by
    have h1 := List.find?_some (p := fun t => decide (t ∉ keep ∧ ct A D k Z t + (F.getD t []).length ≤ 2)) h
    exact of_decide_eq_true h1⟩

theorem pick_none : pick A D k F keep Z = none ↔
    ∀ t ∈ Z, t ∉ keep → ¬ ct A D k Z t + (F.getD t []).length ≤ 2 := by
  simp [pick, List.find?_eq_none]

theorem dn_none (h : pick A D k F keep Z = none) : dn A D k F keep Z = Z := by simp only [dn, h]

theorem dn_some {t : ℕ} (h : pick A D k F keep Z = some t) : dn A D k F keep Z = Z.erase t := by
  simp only [dn, h]

theorem up_none (h : pick A D k F keep Z = none) (phi : List Col) : up A D k F keep Z phi = phi := by
  simp only [up, h]

/-- If some allowed color is good for the track `t`, the round up gives it a good allowed color. -/
theorem up_some {t : ℕ} (h : pick A D k F keep Z = some t) {phi : List Col}
    (hc : ∃ c, c ≠ 0 ∧ c ∉ F.getD t [] ∧ good A D k Z (phi.set t c) = true) :
    ∃ c, c ≠ 0 ∧ c ∉ F.getD t [] ∧ good A D k Z (phi.set t c) = true ∧
      up A D k F keep Z phi = phi.set t c := by
  obtain ⟨c0, h0, h1, h2⟩ := hc
  cases e : nz.find? fun c => decide (c ∉ F.getD t []) && good A D k Z (phi.set t c) with
  | none =>
    refine absurd ?_ (List.find?_eq_none.1 e c0 (mem_nz.2 h0))
    rw [h2, decide_eq_true h1, Bool.and_true]
  | some c =>
    have h3 := List.find?_some e
    rw [Bool.and_eq_true, decide_eq_true_iff] at h3
    exact ⟨c, mem_nz.1 (List.mem_of_find?_eq_some e), h3.1, h3.2, by simp only [up, h, e]⟩

theorem dn_sublist : (dn A D k F keep Z).Sublist Z := by
  unfold dn; split
  · exact List.Sublist.refl _
  · exact List.erase_sublist

theorem mdn_none {s : List ℕ × Oc} (h : mstep A s = none) : mdn A s = s := by simp only [mdn, h]

theorem mdn_some {s : List ℕ × Oc} {r : ℕ × Oc} (h : mstep A s = some r) :
    mdn A s = (s.1.erase r.1, r.2) := by simp only [mdn, h]

/-- If some color is good for the track that was taken out, the round up gives it a good color. -/
theorem mup_some {s : List ℕ × Oc} {r : ℕ × Oc} (h : mstep A s = some r) {phi : List Col}
    (hc : ∃ c, c ≠ 0 ∧ good A s.2 [] s.1 (phi.set r.1 c) = true) :
    ∃ c, c ≠ 0 ∧ good A s.2 [] s.1 (phi.set r.1 c) = true ∧ mup A s phi = phi.set r.1 c := by
  obtain ⟨c0, h0, h2⟩ := hc
  cases e : nz.find? fun c => good A s.2 [] s.1 (phi.set r.1 c) with
  | none =>
    exact absurd h2 (List.find?_eq_none.1 e c0 (mem_nz.2 h0))
  | some c =>
    have h3 := List.find?_some (p := fun c => good A s.2 [] s.1 (phi.set r.1 c)) e
    exact ⟨c, mem_nz.1 (List.mem_of_find?_eq_some e), h3, by simp only [mup, h, e]⟩

end Rounds

/-! ## Lengths -/

section Lengths
variable {A : List (ℕ × ℕ)} {D : Oc} {k : List Kd} {F : List (List Col)} {keep : List ℕ}

@[simp] theorem length_cstep (T : List ℕ) (p : ℕ × ℕ) : (cstep T p).length = T.length := by simp [cstep]

@[simp] theorem length_classes (n : ℕ) (L : List (ℕ × ℕ)) : (classes n L).length = n := by
  have h : ∀ T : List ℕ, (L.foldl cstep T).length = T.length := by
    induction L with
    | nil => exact fun _ => rfl
    | cons p L ih => exact fun T => (ih _).trans (length_cstep T p)
  rw [classes, h, List.length_range]

@[simp] theorem length_kinds (n : ℕ) : (D.kinds n).length = n := by simp [Oc.kinds]

@[simp] theorem length_up (Z : List ℕ) (phi : List Col) : (up A D k F keep Z phi).length = phi.length := by
  unfold up; repeat' split
  all_goals simp

@[simp] theorem length_fill (phi : List Col) (T : List ℕ) :
    (fill A D k F keep phi T).length = phi.length :=
  ud_ind (J := fun r => r.length = phi.length) (fun _ => rfl) (fun a r h => (length_up a r).trans h) _ _

@[simp] theorem length_mup (s : List ℕ × Oc) (phi : List Col) : (mup A s phi).length = phi.length := by
  unfold mup; repeat' split
  all_goals simp

@[simp] theorem length_msolve (U : List ℕ) (N : ℕ) : (msolve A U D N).length = N :=
  ud_ind (J := fun r => r.length = N) (fun _ => List.length_replicate)
    (fun a r h => (length_mup a r).trans h) _ _

@[simp] theorem length_base (N s s1 t1 t2 : ℕ) : (base N s s1 t1 t2).length = N := by simp [base]

@[simp] theorem length_pup (q : ℕ) (lk : List ℕ) (chi : List Col) (Y : List ℕ) (o : List Col) :
    (pup q lk chi Y o).length = o.length := by
  unfold pup; repeat' split
  all_goals simp

@[simp] theorem length_fw0 (N : ℕ) (w chi : List Col) : (fw0 N w chi).length = N := by simp [fw0]

@[simp] theorem length_ltr (P : Pc) (a : ℕ) : (ltr P a).length = 4 * P.q := length_classes _ _

@[simp] theorem Pc.length_lkK (P : Pc) : P.lkK.length = 4 * P.q := by simp [Pc.lkK]
@[simp] theorem Pc.length_bk (P : Pc) : P.bk.length = 4 * P.q := by simp [Pc.bk]
@[simp] theorem Pc.length_tr (P : Pc) : P.tr.length = 4 * P.q := length_classes _ _
@[simp] theorem length_zer (P : Pc) : (zer P).length = 4 * P.q := by simp [zer]
@[simp] theorem length_lg (P : Pc) (a : ℕ) (j : Fin 3) : (lg P a j).length = 4 * P.q := by simp [lg]
@[simp] theorem length_lD4blk (P : Pc) (a : ℕ) : (lD4 P a).blk.length = 4 * P.q := by simp [lD4]
@[simp] theorem length_lD4tr (P : Pc) (a : ℕ) : (lD4 P a).tr.length = 4 * P.q := by simp [lD4]
@[simp] theorem length_shift (P : Pc) (chi : List Col) (b : ℕ) (m : Col) :
    (shift P chi b m).length = 4 * P.q := by simp [shift]

theorem mem_shut {P : Pc} {tr js : List ℕ} {phi : List Col} {f : List CC} : f ∈ shut P tr js phi ↔
    ∃ b ∈ js, ∃ m u1 u2 : Col, f = ((shift P (axes (4 * P.q) tr phi) b m).set b
      ((fg (shift P (axes (4 * P.q) tr phi) b m) (P.lkK.getD b b)).2,
        (fg (shift P (axes (4 * P.q) tr phi) b m) (P.lkK.getD b b)).1)).set (opN (nxs b)) (u1, u2) := by
  simp only [shut, List.mem_flatMap, List.mem_map, mem_cols, true_and]
  constructor
  · rintro ⟨b, hb, m, u1, u2, rfl⟩; exact ⟨b, hb, m, u1, u2, rfl⟩
  · rintro ⟨b, hb, m, u1, u2, rfl⟩; exact ⟨b, hb, m, u1, u2, rfl⟩

theorem piece_ne_nil (P : Pc) : piece P ≠ [] := by
  unfold piece; repeat' split
  all_goals simp

@[simp] theorem Nt.length_dl (C : Nt) (K : ℕ) (lk : List ℕ) : (C.dl K lk).length = 4 * C.q := by
  simp [Nt.dl]

@[simp] theorem Nt.length_nxt (C : Nt) (K : ℕ) (lk : List ℕ) : (C.nxt K lk).length = 4 * C.q := by
  unfold Nt.nxt
  dsimp only
  repeat' split
  all_goals simp

@[simp] theorem Pc.length_glue (P : Pc) (F : List CC) (y : List CC × (Fin 3 × Col)) :
    (P.glue F y).length = 4 * P.q := by simp [Pc.glue]

theorem Nt.length_up (C : Nt) (st : List ℕ × List ℕ) {F : List CC} (h : F.length = 4 * C.q) :
    (C.up st F).length = 4 * C.q := by
  unfold Nt.up
  dsimp only
  repeat' split
  · exact h
  · exact h
  · simp [Nt.pc]

@[simp] theorem length_softN (q : ℕ) (Gl : List ℕ) : (softN q Gl).length = 4 * q := by simp [softN]
@[simp] theorem length_pcsN (q : ℕ) (Gl : List ℕ) : (pcsN q Gl).length = q := length_classes _ _

end Lengths

end Algorithm.Colr
