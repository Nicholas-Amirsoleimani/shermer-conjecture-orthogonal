module

public import Mathlib.Data.List.GetD
public import Rooms.Model
public import Algorithm.Checks
public import Algorithm.PolyLemmas
public import Algorithm.Reduce

/-!
# From the polygons to the guards: the functions

Not needed to read the final theorem.  This file holds the function `geo col`, which gets the input of
`polynomial_of` and returns a list of numbers of corners, and everything that several of the files
`Algorithm/Geo/…` need: the statements that say what the tables mean (`RoomOk`, `Rp`, `encS`, `RepM`),
the interface to the coloring part (`CxRep`, `ColorSpec`), and small facts about lists.

* The corners have the numbers `0, …, n - 1`.  A wall (vertical edge) has the number of the corner at
  which it begins in the given direction.  The horizontal edge after a wall has the same number.
* `gt l i` is the entry `i` of a list, 0 outside.
* The side `i` of the quad `q` has the number `4 q + i`.  In a table of sides 0 means "none", and
  `s + 1` means the side `s`.
* The room lies on the left of every wall.  A wall goes from its white end to its black end, a
  horizontal edge from the black end of the wall `E` to the white end of the wall `σ E`.
-/

@[expose] public section

namespace Algorithm.Geo

open RightAngle

/-- The entry `i` of `l`, 0 outside. -/
def gt (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

theorem gt_def (l : List ℕ) (i : ℕ) : gt l i = l.getD i 0 := rfl

@[fun_prop] theorem poly_gt : Poly fun p : List ℕ × ℕ => gt p.1 p.2 := by poly [gt]

/-- A quad `b E, w (σ E), b R, w (σ R)`, given by the numbers of the walls `E, σ E, R, σ R`. -/
abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-! ## A. Tables -/

/-- The ranks: entry `k` is the number of `j` with `q j < q k`.  `t` is the table of the comparisons. -/
def rankT (t : List (List ℕ)) : List ℕ :=
  (List.range t.length).map fun k => (t.map fun r => gt r k).sum

/-- Blocks of the lengths `z`: entry `j` of block `p` is the start of the block plus `f N j`, where `N` is
the length of the block. -/
def blk (f : ℕ → ℕ → ℕ) (z : List ℕ) : List ℕ :=
  (List.range z.length).flatMap fun p =>
    (List.range (gt z p)).map fun j => (z.take p).sum + f (gt z p) j

/-- The next corner of the same polygon. -/
def nxtL (z : List ℕ) : List ℕ := blk (fun N j => if j + 1 = N then 0 else j + 1) z

/-- The corner before of the same polygon. -/
def prvL (z : List ℕ) : List ℕ := blk (fun N j => if j = 0 then N - 1 else j - 1) z

/-- The walls: the edges whose two ends have the same abscissa. -/
def wallsL (nx rx : List ℕ) : List ℕ :=
  (List.range rx.length).filter fun k => gt rx k = gt rx (gt nx k)

/-! ## B. Direction

The wall `k` goes from corner `k` to corner `nx k`, the horizontal edge `k` from there to corner
`nx (nx k)`. -/

/-- The horizontal edge `g` lies below the point just beside the end of the wall `k`, on its left. -/
def under (nx rx ry : List ℕ) (k g : ℕ) : Bool :=
  let a := gt rx k
  let b := gt rx (gt nx (gt nx k))
  let y := gt ry (gt nx k)
  let p := gt rx g
  let q := gt rx (gt nx (gt nx g))
  let z := gt ry (gt nx g)
  if a < b then decide (z ≤ y ∧ min p q ≤ a ∧ a < max p q)
  else decide (z < y ∧ min p q < a ∧ a ≤ max p q)

/-- The region lies on the left of the wall `k`, in the given direction. -/
def lft (nx rx ry Ws : List ℕ) (k : ℕ) : Bool :=
  decide ((Ws.filter fun g => under nx rx ry k g).length % 2 = 1)

/-- The room as a few tables.  `n`: number of corners; `Ws`: the walls; `SG`, `SI`: the permutation `σ` and
its inverse; `BL`, `WH`: the corner at the black and at the white end; `KX`, `KY`: numbers that give the
order of the walls from left to right and of the horizontal edges from bottom to top. -/
structure Rm where
  (n : ℕ)
  (Ws SG SI BL WH KX KY : List ℕ)

/-- The room.  `z`: numbers of corners of the polygons; `rx`, `ry`: ranks of the corners. -/
def room (z rx ry : List ℕ) : Rm :=
  let n := rx.length
  let nx := nxtL z
  let pv := prvL z
  let Ws := wallsL nx rx
  let D := (List.range n).map fun k => if lft nx rx ry Ws k then 1 else 0
  let SG := (List.range n).map fun k => if gt D k = 1 then gt nx (gt nx k) else gt pv (gt pv k)
  let SI := (List.range n).map fun k => if gt D k = 1 then gt pv (gt pv k) else gt nx (gt nx k)
  let BL := (List.range n).map fun k => if gt D k = 1 then gt nx k else k
  let WH := (List.range n).map fun k => if gt D k = 1 then k else gt nx k
  let KX := (List.range n).map fun k => gt rx k * (n + 1) + min (gt ry k) (gt ry (gt nx k))
  let KY := (List.range n).map fun k => gt ry (gt BL k) * (n + 1) + min (gt rx k) (gt rx (gt SG k))
  ⟨n, Ws, SG, SI, BL, WH, KX, KY⟩

/-! ## C. The cutting

`SL` is the table of the permutation now; `i` is the height that is done: the horizontal edge `E` is done if
`gt R.KY E < i`. -/

/-- The chain of walls that begins with `H`: from `H` along `σ` over the edges that are done. -/
def walk (R : Rm) (i : ℕ) (SL : List ℕ) (H : ℕ) : List ℕ :=
  ((fun s : ℕ × List ℕ =>
    if gt R.KY s.1 < i then (gt SL s.1, s.2 ++ [gt SL s.1]) else s)^[R.n] (H, [H])).2

/-- The chain that begins with `H` lies under the edge `E`. -/
def fits (R : Rm) (i : ℕ) (SL : List ℕ) (E H : ℕ) : Bool :=
  decide (gt R.KY H < i ∧ ¬ gt R.KY (gt R.SI H) < i ∧ gt R.KX H ≤ gt R.KX (gt SL E) ∧
    gt R.KX E ≤ gt R.KX ((walk R i SL H).getLast?.getD 0))

/-- The chain under the edge `E`. -/
def chain (R : Rm) (i : ℕ) (SL : List ℕ) (E : ℕ) : List ℕ :=
  ((R.Ws.find? fun H => fits R i SL E H).map fun H => walk R i SL H).getD []

/-- The place of the highest floor of a chain (the last wall has no floor). -/
def topIdx (KY l : List ℕ) : Option ℕ :=
  (List.range (l.length - 1)).find? fun j =>
    (List.range (l.length - 1)).all fun k => gt KY (gt l k) ≤ gt KY (gt l j)

/-- The state of the inner loop: the permutation, the quads so far, and the ceilings that are still to do with
the chains under them. -/
abbrev Cst := List ℕ × List Quad × List (ℕ × List ℕ)

/-- One step: the first ceiling is used up, or a quad between it and its highest floor is taken off. -/
def cstep (R : Rm) (st : Cst) : Cst :=
  match st with
  | (_, _, []) => st
  | (SL, acc, (E, l) :: ts) =>
    if gt R.KX (gt SL E) < gt R.KX E then
      match topIdx R.KY l with
      | none => (SL, acc, ts)
      | some j =>
        let F := gt l j
        ((SL.set F (gt SL E)).set E (gt SL F), acc ++ [(F, gt SL F, E, gt SL E)],
          (F, l.take (j + 1)) :: (E, l.drop (j + 1)) :: ts)
    else (SL, acc, ts)

/-- The horizontal edge with the key `i`: nothing for a floor, all quads under a ceiling. -/
def sweep1 (R : Rm) (st : List ℕ × List Quad) (i : ℕ) : List ℕ × List Quad :=
  match R.Ws.find? fun k => gt R.KY k = i with
  | none => st
  | some E =>
    if gt R.KX (gt st.1 E) < gt R.KX E then
      let r := (cstep R)^[2 * R.n] (st.1, st.2, [(E, chain R i st.1 E)])
      (r.1, r.2.1)
    else st

/-- The cutting: the list of the quads in the order in which they are taken off. -/
def cutL (R : Rm) : List Quad :=
  ((List.range ((R.n + 1) * (R.n + 1))).foldl (sweep1 R) (R.SG, [])).2

/-! ## D. The complex: one quad after the other, the last quad of the cutting first -/

/-- The complex so far.  `q`: number of quads; `U`: entry `E` is the side on the edge `b E → w (σ E)`;
`Gl`: entry `s` is the side to which the side `s` is glued; `CW`: entry `s` is the wall at the first end of
the side `s`. -/
structure Mst where
  (q : ℕ)
  (U Gl CW : List ℕ)

/-- One more quad. -/
def mstep (e : Quad) (st : Mst) : Mst :=
  let q := st.q
  let E := e.1
  let R := e.2.2.1
  let u := gt st.U E
  let v := gt st.U R
  let g0 := st.Gl ++ [0, v, 0, u]
  let g1 := if u = 0 then g0 else g0.set (u - 1) (4 * q + 4)
  let g2 := if v = 0 then g1 else g1.set (v - 1) (4 * q + 2)
  ⟨q + 1, (st.U.set E (4 * q + 1)).set R (4 * q + 3), g2, st.CW ++ [E, e.2.1, R, e.2.2.2]⟩

/-- The complex of the cutting `S`. -/
def modelL (n : ℕ) (S : List Quad) : Mst := S.foldr mstep ⟨0, List.replicate n 0, [], []⟩

/-! ## E. Connected parts: every quad asks for the colors of its own part -/

/-- The quads `a` and `b` are glued. -/
def adj (Gl : List ℕ) (a b : ℕ) : Bool :=
  (List.range 4).any fun i => decide (gt Gl (4 * a + i) ≠ 0 ∧ (gt Gl (4 * a + i) - 1) / 4 = b)

/-- One round: `M` is a table with 1 for the quads that are reached. -/
def grow (q : ℕ) (Gl M : List ℕ) : List ℕ :=
  (List.range q).map fun b =>
    if gt M b = 1 ∨ (List.range q).any (fun a => decide (gt M a = 1) && adj Gl a b) then 1 else 0

/-- All quads that are joined to `x`, in increasing order. -/
def comp (q : ℕ) (Gl : List ℕ) (x : ℕ) : List ℕ :=
  let M := (grow q Gl)^[q] ((List.range q).map fun b => if b = x then 1 else 0)
  (List.range q).filter fun b => gt M b = 1

/-- The place of `b` in the increasing list `Y`. -/
def place (Y : List ℕ) (b : ℕ) : ℕ := (Y.filter fun a => a < b).length

/-- The glue table of the quads in `Y`, with new numbers. -/
def sub (Gl Y : List ℕ) : List ℕ :=
  Y.flatMap fun b => (List.range 4).map fun i =>
    let t := gt Gl (4 * b + i)
    if t = 0 then 0 else 4 * place Y ((t - 1) / 4) + (t - 1) % 4 + 1

/-- The colors of all sides: every quad `b` gets the four pairs that `col` gives it in its part. -/
def colorAll (col : ℕ → List ℕ → List (ℕ × ℕ)) (q : ℕ) (Gl : List ℕ) : List (ℕ × ℕ) :=
  (List.range q).flatMap fun b =>
    let Y := comp q Gl b
    let c := col Y.length (sub Gl Y)
    (List.range 4).map fun i => c.getD (4 * place Y b + i) (0, 0)

/-! ## F. Guards -/

/-- The corner at the first end of the side `s`. -/
def cn (BL WH CW : List ℕ) (s : ℕ) : ℕ := if s % 2 = 0 then gt BL (gt CW s) else gt WH (gt CW s)

/-- The next side of the same quad. -/
def nxs (s : ℕ) : ℕ := 4 * (s / 4) + (s + 1) % 4

/-- The corners at which some quad has the color `x`. -/
def cls (R : Rm) (CW : List ℕ) (FL : List (ℕ × ℕ)) (x : ℕ) : List ℕ :=
  (List.range R.n).filter fun v => (List.range CW.length).any fun s =>
    decide ((cn R.BL R.WH CW s = v ∧ (FL.getD s (0, 0)).1 = x) ∨
      (cn R.BL R.WH CW (nxs s) = v ∧ (FL.getD s (0, 0)).2 = x))

/-- The shortest of the four lists `C 0, …, C 3`. -/
def shortest (C : ℕ → List ℕ) : List ℕ :=
  (List.range 4).foldl (fun a x => if (C x).length < a.length then C x else a) (C 0)

/-- **The function.**  From the input to the numbers of the corners where the guards stand; `col` colors
connected complexes. -/
def geo (col : ℕ → List ℕ → List (ℕ × ℕ)) (inp : Input) : List ℕ :=
  let R := room inp.1 (rankT inp.2.1) (rankT inp.2.2)
  let m := modelL R.n (cutL R)
  let FL := colorAll col m.q m.Gl
  shortest fun x => cls R m.CW FL x

/-! ## Encodings of the two structures -/

/-- The fields as a tuple. -/
def Rm.toTuple (R : Rm) :
    ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ :=
  (R.n, R.Ws, R.SG, R.SI, R.BL, R.WH, R.KX, R.KY)

theorem Rm.toTuple_injective : Function.Injective Rm.toTuple := by
  rintro ⟨⟩ ⟨⟩ h; simpa [Rm.toTuple] using h

instance : Enc Rm := Enc.of Rm.toTuple Rm.toTuple_injective

theorem size_rm (R : Rm) : size R = size R.toTuple := rfl

@[fun_prop] theorem Rm.poly_toTuple : Poly Rm.toTuple := .enc_of _ Rm.toTuple_injective
@[fun_prop] theorem Rm.poly_n : Poly Rm.n := (by poly : Poly fun r : Rm => r.toTuple.1)
@[fun_prop] theorem Rm.poly_Ws : Poly Rm.Ws := (by poly : Poly fun r : Rm => r.toTuple.2.1)
@[fun_prop] theorem Rm.poly_SG : Poly Rm.SG := (by poly : Poly fun r : Rm => r.toTuple.2.2.1)
@[fun_prop] theorem Rm.poly_SI : Poly Rm.SI := (by poly : Poly fun r : Rm => r.toTuple.2.2.2.1)
@[fun_prop] theorem Rm.poly_BL : Poly Rm.BL := (by poly : Poly fun r : Rm => r.toTuple.2.2.2.2.1)
@[fun_prop] theorem Rm.poly_WH : Poly Rm.WH := (by poly : Poly fun r : Rm => r.toTuple.2.2.2.2.2.1)
@[fun_prop] theorem Rm.poly_KX : Poly Rm.KX :=
  (by poly : Poly fun r : Rm => r.toTuple.2.2.2.2.2.2.1)
@[fun_prop] theorem Rm.poly_KY : Poly Rm.KY :=
  (by poly : Poly fun r : Rm => r.toTuple.2.2.2.2.2.2.2)

@[fun_prop]
theorem Rm.poly_mk :
    Poly fun p : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
      Rm.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2 :=
  .of_enc_of _ Rm.toTuple_injective (by simp only [Rm.toTuple]; poly)

/-- The fields as a tuple. -/
def Mst.toTuple (m : Mst) : ℕ × List ℕ × List ℕ × List ℕ := (m.q, m.U, m.Gl, m.CW)

theorem Mst.toTuple_injective : Function.Injective Mst.toTuple := by
  rintro ⟨⟩ ⟨⟩ h; simpa [Mst.toTuple] using h

instance : Enc Mst := Enc.of Mst.toTuple Mst.toTuple_injective

theorem size_mst (m : Mst) : size m = size m.toTuple := rfl

@[fun_prop] theorem Mst.poly_toTuple : Poly Mst.toTuple := .enc_of _ Mst.toTuple_injective
@[fun_prop] theorem Mst.poly_q : Poly Mst.q := (by poly : Poly fun m : Mst => m.toTuple.1)
@[fun_prop] theorem Mst.poly_U : Poly Mst.U := (by poly : Poly fun m : Mst => m.toTuple.2.1)
@[fun_prop] theorem Mst.poly_Gl : Poly Mst.Gl := (by poly : Poly fun m : Mst => m.toTuple.2.2.1)
@[fun_prop] theorem Mst.poly_CW : Poly Mst.CW := (by poly : Poly fun m : Mst => m.toTuple.2.2.2)

@[fun_prop]
theorem Mst.poly_mk : Poly fun p : ℕ × List ℕ × List ℕ × List ℕ =>
    Mst.mk p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  .of_enc_of _ Mst.toTuple_injective (by simp only [Mst.toTuple]; poly)

/-! ## Entries of lists -/

section Lists
variable {α β : Type*} {l l' : List ℕ} {i j n : ℕ}

theorem gt_eq (h : i < l.length) : gt l i = l[i] := List.getD_eq_getElem _ _ h

theorem gt_out (h : l.length ≤ i) : gt l i = 0 := List.getD_eq_default _ _ h

theorem gt_mem (h : i < l.length) : gt l i ∈ l := gt_eq h ▸ List.getElem_mem h

theorem gt_le {B : ℕ} (h : ∀ a ∈ l, a ≤ B) (i : ℕ) : gt l i ≤ B := by
  by_cases hi : i < l.length
  · exact h _ (gt_mem hi)
  · rw [gt_out (not_lt.1 hi)]; exact Nat.zero_le _

theorem ext_gt (h : l.length = l'.length) (h' : ∀ i < l.length, gt l i = gt l' i) : l = l' := by
  refine List.ext_getElem h fun i h1 h2 => ?_
  rw [← gt_eq h1, ← gt_eq h2]; exact h' i h1

@[simp] theorem gt_nil : gt [] i = 0 := rfl
@[simp] theorem gt_cons_zero (a : ℕ) : gt (a :: l) 0 = a := rfl
@[simp] theorem gt_cons_succ (a : ℕ) : gt (a :: l) (i + 1) = gt l i := rfl

theorem gt_append_left (h : i < l.length) : gt (l ++ l') i = gt l i := by
  simp [gt, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem gt_append_right (h : l.length ≤ i) : gt (l ++ l') i = gt l' (i - l.length) := by
  simp [gt, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

@[simp] theorem gt_append_add : gt (l ++ l') (l.length + i) = gt l' i := by
  rw [gt_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem gt_replicate (a : ℕ) (h : i < n) : gt (List.replicate n a) i = a := by
  rw [gt_eq (by simpa using h)]; simp

@[simp] theorem gt_replicate_zero : gt (List.replicate n 0) i = 0 := by
  by_cases h : i < n
  · exact gt_replicate 0 h
  · exact gt_out (by simpa using h)

theorem gt_set (a : ℕ) : gt (l.set i a) j = if i = j ∧ j < l.length then a else gt l j := by
  simp only [gt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases h' : i < l.length <;> simp [h']
  · simp [h]

theorem gt_set_self (a : ℕ) (h : i < l.length) : gt (l.set i a) i = a := by simp [gt_set, h]

theorem gt_set_ne (a : ℕ) (h : i ≠ j) : gt (l.set i a) j = gt l j := by simp [gt_set, h]

/-- An entry of a table. -/
theorem gt_table (f : ℕ → ℕ) (h : i < n) : gt ((List.range n).map f) i = f i := by
  rw [gt_eq (by simpa using h)]; simp

theorem gt_table_out (f : ℕ → ℕ) (h : n ≤ i) : gt ((List.range n).map f) i = 0 :=
  gt_out (by simpa using h)

theorem gt_map (f : α → ℕ) (l : List α) (h : i < l.length) : gt (l.map f) i = f l[i] := by
  rw [gt_eq (by simpa using h)]; simp

theorem gt_take (h : i < j) : gt (l.take j) i = gt l i := by
  simp [gt, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem gt_drop : gt (l.drop j) i = gt l (j + i) := by
  simp [gt, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Entry `j` of the block `p`, if every element of a list makes a block. -/
theorem flatMap_get (g : α → List β) : ∀ (l : List α) (p : ℕ) (hp : p < l.length) {j : ℕ},
    j < (g l[p]).length →
      (l.flatMap g)[((l.take p).map fun a => (g a).length).sum + j]? = (g l[p])[j]?
  | [], p, hp, _, _ => absurd hp (by simp)
  | a :: l, 0, _, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_left (by simpa using hj)]; simp
  | a :: l, p + 1, hp, j, hj => by
    have h := flatMap_get g l p (by simpa using hp) (j := j) (by simpa using hj)
    rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
    simp only [List.getElem_cons_succ]
    rw [← h]
    congr 1
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- The same for blocks of equal length `m`. -/
theorem flatMap_get' (g : α → List β) {m : ℕ} (l : List α) (hm : ∀ a ∈ l, (g a).length = m)
    {p : ℕ} (hp : p < l.length) (hj : j < m) : (l.flatMap g)[m * p + j]? = (g l[p])[j]? := by
  have h1 : ((l.take p).map fun a => (g a).length) = List.replicate p m := by
    refine List.eq_replicate_iff.2 ⟨by simp [hp.le], fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact hm a (List.mem_of_mem_take ha)
  have h := flatMap_get g l p hp (j := j) (by rw [hm _ (List.getElem_mem hp)]; exact hj)
  rwa [h1, List.sum_replicate, smul_eq_mul, Nat.mul_comm] at h

theorem length_flatMap' (g : α → List β) {m : ℕ} (l : List α) (hm : ∀ a ∈ l, (g a).length = m) :
    (l.flatMap g).length = m * l.length := by
  rw [List.length_flatMap, List.map_congr_left hm]
  simp [Nat.mul_comm]

/-- Entry `4 b + i` of a table with four entries for every `b < q`. -/
theorem getD_table4 (g : ℕ → ℕ → α) (d : α) {q b : ℕ} (hb : b < q) (hi : i < 4) :
    ((List.range q).flatMap fun b => (List.range 4).map fun i => g b i).getD (4 * b + i) d = g b i := by
  rw [List.getD_eq_getElem?_getD, flatMap_get' _ _ (by simp) (by simpa using hb) hi]
  simp [hi]

end Lists

/-! ### Lengths -/

@[simp] theorem length_rankT (t : List (List ℕ)) : (rankT t).length = t.length := by simp [rankT]

theorem length_blk (f : ℕ → ℕ → ℕ) (z : List ℕ) : (blk f z).length = z.sum := by
  have h : (List.range z.length).map (gt z) = z := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact gt_eq h2
  simp only [blk, List.length_flatMap, List.length_map, List.length_range]
  exact congrArg List.sum h

@[simp] theorem length_nxtL (z : List ℕ) : (nxtL z).length = z.sum := length_blk _ z
@[simp] theorem length_prvL (z : List ℕ) : (prvL z).length = z.sum := length_blk _ z

/-! ### The entries of the room -/

section Room
variable (z rx ry : List ℕ) {k : ℕ}

/-- The direction of the wall `k` in the room. -/
def dirL (k : ℕ) : Bool := lft (nxtL z) rx ry (wallsL (nxtL z) rx) k

@[simp] theorem room_n : (room z rx ry).n = rx.length := rfl
@[simp] theorem room_Ws : (room z rx ry).Ws = wallsL (nxtL z) rx := rfl
@[simp] theorem length_room_SG : (room z rx ry).SG.length = rx.length := by simp [room]
@[simp] theorem length_room_SI : (room z rx ry).SI.length = rx.length := by simp [room]
@[simp] theorem length_room_BL : (room z rx ry).BL.length = rx.length := by simp [room]
@[simp] theorem length_room_WH : (room z rx ry).WH.length = rx.length := by simp [room]
@[simp] theorem length_room_KX : (room z rx ry).KX.length = rx.length := by simp [room]
@[simp] theorem length_room_KY : (room z rx ry).KY.length = rx.length := by simp [room]

variable {z rx ry}

theorem room_SG (hk : k < rx.length) : gt (room z rx ry).SG k =
    if dirL z rx ry k then gt (nxtL z) (gt (nxtL z) k) else gt (prvL z) (gt (prvL z) k) := by
  simp only [room, gt_table _ hk]
  cases h : lft (nxtL z) rx ry (wallsL (nxtL z) rx) k <;> simp [dirL, h]

theorem room_SI (hk : k < rx.length) : gt (room z rx ry).SI k =
    if dirL z rx ry k then gt (prvL z) (gt (prvL z) k) else gt (nxtL z) (gt (nxtL z) k) := by
  simp only [room, gt_table _ hk]
  cases h : lft (nxtL z) rx ry (wallsL (nxtL z) rx) k <;> simp [dirL, h]

theorem room_BL (hk : k < rx.length) : gt (room z rx ry).BL k =
    if dirL z rx ry k then gt (nxtL z) k else k := by
  simp only [room, gt_table _ hk]
  cases h : lft (nxtL z) rx ry (wallsL (nxtL z) rx) k <;> simp [dirL, h]

theorem room_WH (hk : k < rx.length) : gt (room z rx ry).WH k =
    if dirL z rx ry k then k else gt (nxtL z) k := by
  simp only [room, gt_table _ hk]
  cases h : lft (nxtL z) rx ry (wallsL (nxtL z) rx) k <;> simp [dirL, h]

theorem room_KX (hk : k < rx.length) : gt (room z rx ry).KX k =
    gt rx k * (rx.length + 1) + min (gt ry k) (gt ry (gt (nxtL z) k)) := by
  simp only [room, gt_table _ hk]

theorem room_KY (hk : k < rx.length) : gt (room z rx ry).KY k =
    gt ry (gt (room z rx ry).BL k) * (rx.length + 1) +
      min (gt rx k) (gt rx (gt (room z rx ry).SG k)) := by
  simp only [room, gt_table _ hk]

end Room

/-! ## Numbers of corners and walls -/

section Num
variable {h : ℕ} (C : Fin (h + 1) → Rooms.Polygon)

/-- The number of the first corner of `C i`. -/
def off (i : Fin (h + 1)) : ℕ := ∑ i' with i' < i, (C i').N

/-- The number of the corner `j` of `C i`. -/
def cnr (i : Fin (h + 1)) (j : ZMod (C i).N) : ℕ := off C i + j.val

variable {C}

/-- The number of a wall.  (For `Rooms.Wall C`, which is such a subtype.) -/
def num {p : (Σ i, ZMod (C i).N) → Prop} (e : {e : Σ i, ZMod (C i).N // p e}) : ℕ :=
  cnr C e.1.1 e.1.2

/-- The corner with the number `cnr C i j` is the corner `j` of `C i`. -/
theorem corners_cnr (i : Fin (h + 1)) (j : ZMod (C i).N) :
    (corners C)[cnr C i j]? = some ((C i).corner j) := by
  rw [cnr, off, corners_get C i (ZMod.val_lt j), ZMod.natCast_zmod_val]

theorem cnr_lt (i : Fin (h + 1)) (j : ZMod (C i).N) : cnr C i j < ∑ i, (C i).N := by
  rw [← length_corners]
  exact (List.getElem?_eq_some_iff.1 (corners_cnr i j)).1

/-- The room of the polygons `C 0, …, C h`, as `geo` makes it from the input. -/
noncomputable def roomOf (C : Fin (h + 1) → Rooms.Polygon) : Rm :=
  room (input C).1 (rankT (input C).2.1) (rankT (input C).2.2)

theorem input_fst : (input C).1 = (List.finRange (h + 1)).map fun i => (C i).N := rfl

/-- The table of the abscissas. -/
theorem input_x : (input C).2.1 =
    table (∑ i, (C i).N) fun i => ((corners C).getD i (0, 0)).1 := by
  rw [← length_corners]; rfl

/-- The table of the heights. -/
theorem input_y : (input C).2.2 =
    table (∑ i, (C i).N) fun i => ((corners C).getD i (0, 0)).2 := by
  rw [← length_corners]; rfl

theorem sum_input : (input C).1.sum = ∑ i, (C i).N := by rw [input_fst, Fin.sum_univ_def]

theorem length_rx : (rankT (input C).2.1).length = ∑ i, (C i).N := by
  rw [length_rankT, input_x, length_table]

theorem length_ry : (rankT (input C).2.2).length = ∑ i, (C i).N := by
  rw [length_rankT, input_y, length_table]

@[simp] theorem roomOf_n : (roomOf C).n = ∑ i, (C i).N := length_rx

theorem geo_input (col : ℕ → List ℕ → List (ℕ × ℕ)) : geo col (input C) =
    shortest fun x => cls (roomOf C) (modelL (roomOf C).n (cutL (roomOf C))).CW
      (colorAll col (modelL (roomOf C).n (cutL (roomOf C))).q
        (modelL (roomOf C).n (cutL (roomOf C))).Gl) x := rfl

end Num

/-! ## What the tables mean: walls -/

section Walls
variable {W : Type*}

/-- `SL` is the table of the permutation `σ`; `num` gives the walls their numbers. -/
def Rp (n : ℕ) (num : W → ℕ) (σ : Equiv.Perm W) (SL : List ℕ) : Prop :=
  SL.length = n ∧ ∀ E, gt SL (num E) = num (σ E)

/-- Two entries of the table are exchanged: this is one quad less. -/
theorem Rp.swap [DecidableEq W] {n : ℕ} {num : W → ℕ} {σ : Equiv.Perm W} {SL : List ℕ}
    (hn : Function.Injective num) (hl : ∀ E, num E < n) (h : Rp n num σ SL) {E F : W}
    (hEF : F ≠ E) :
    Rp n num (σ * Equiv.swap F E) ((SL.set (num F) (num (σ E))).set (num E) (num (σ F))) := by
  refine ⟨by simp [h.1], fun G => ?_⟩
  rw [gt_set, gt_set, List.length_set, h.1]
  by_cases h1 : num E = num G
  · have := hn h1; subst this; simp [hl]
  · have h1' : E ≠ G := fun e => h1 (e ▸ rfl)
    by_cases h2 : num F = num G
    · have := hn h2; subst this; simp [hl, h1]
    · have h2' : F ≠ G := fun e => h2 (e ▸ rfl)
      simp [h1, h2, h.2, Equiv.swap_apply_of_ne_of_ne h2'.symm h1'.symm]

/-- The tables `R` belong to the room `c`, `σ0`.  From here on nothing knows about polygons. -/
structure RoomOk (R : Rm) (num : W → ℕ) (c : Rooms.Pos W) (σ0 : Equiv.Perm W) : Prop where
  inj : Function.Injective num
  lt : ∀ E, num E < R.n
  nodup : R.Ws.Nodup
  mem : ∀ k, k ∈ R.Ws ↔ ∃ E, num E = k
  sg : Rp R.n num σ0 R.SG
  si : Rp R.n num σ0.symm R.SI
  kx : ∀ E F, gt R.KX (num E) < gt R.KX (num F) ↔ c.X E < c.X F
  ky : ∀ E F, gt R.KY (num E) < gt R.KY (num F) ↔ c.YB E < c.YB F
  kyB : ∀ E, gt R.KY (num E) < (R.n + 1) * (R.n + 1)

/-- Counting in the list of the walls. -/
theorem length_filter_num [Fintype W] {num : W → ℕ} {Ws : List ℕ} (hn : Function.Injective num)
    (hw : Ws.Nodup) (hm : ∀ k, k ∈ Ws ↔ ∃ E, num E = k) (p : ℕ → Bool) :
    (Ws.filter p).length = (Finset.univ.filter fun E => p (num E) = true).card := by
  classical
  rw [← List.toFinset_card_of_nodup (hw.filter p), ← Finset.card_image_of_injective _ hn]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, hm, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨E, rfl⟩, h⟩; exact ⟨E, h, rfl⟩
  · rintro ⟨E, h, rfl⟩; exact ⟨⟨E, rfl⟩, h⟩

/-- The list of quads that belongs to a list of swaps which begins at `σ`. -/
def encS [DecidableEq W] (num : W → ℕ) : Equiv.Perm W → List (W × W) → List Quad
  | _, [] => []
  | σ, (E, R) :: S => (num E, num (σ E), num R, num (σ R)) :: encS num (σ * Equiv.swap E R) S

/-- The number of a corner of the room: `inl E` is the black end, `inr E` the white end of the wall `E`. -/
def cnum (R : Rm) (num : W → ℕ) : W ⊕ W → ℕ :=
  Sum.elim (fun E => gt R.BL (num E)) (fun E => gt R.WH (num E))

@[simp] theorem cnum_inl (R : Rm) (num : W → ℕ) (E : W) : cnum R num (.inl E) = gt R.BL (num E) := rfl
@[simp] theorem cnum_inr (R : Rm) (num : W → ℕ) (E : W) : cnum R num (.inr E) = gt R.WH (num E) := rfl

namespace RoomOk
variable {R : Rm} {num : W → ℕ} {c : Rooms.Pos W} {σ0 : Equiv.Perm W} (hR : RoomOk R num c σ0)
include hR

theorem kx_le (E F : W) : gt R.KX (num E) ≤ gt R.KX (num F) ↔ c.X E ≤ c.X F := by
  rw [← not_lt, ← not_lt, hR.kx]

theorem ky_le (E F : W) : gt R.KY (num E) ≤ gt R.KY (num F) ↔ c.YB E ≤ c.YB F := by
  rw [← not_lt, ← not_lt, hR.ky]

theorem mem_num (E : W) : num E ∈ R.Ws := (hR.mem _).2 ⟨E, rfl⟩

/-- `find?` among the walls finds a wall. -/
theorem find_some {p : ℕ → Bool} {k : ℕ} (h : R.Ws.find? p = some k) : ∃ E, num E = k ∧ p (num E) := by
  obtain ⟨E, rfl⟩ := (hR.mem k).1 (List.mem_of_find?_eq_some h)
  exact ⟨E, rfl, List.find?_some h⟩

theorem find_none {p : ℕ → Bool} : R.Ws.find? p = none ↔ ∀ E, ¬ p (num E) := by
  rw [List.find?_eq_none]
  constructor
  · exact fun h E => h _ (hR.mem_num E)
  · intro h k hk
    obtain ⟨E, rfl⟩ := (hR.mem k).1 hk
    exact h E

/-- If exactly one wall has the property, `find?` finds it. -/
theorem find_num {p : ℕ → Bool} {E : W} (h : p (num E)) (h' : ∀ F, p (num F) → F = E) :
    R.Ws.find? p = some (num E) := by
  cases e : R.Ws.find? p with
  | none => exact absurd h (hR.find_none.1 e E)
  | some k =>
    obtain ⟨F, rfl, hF⟩ := hR.find_some e
    rw [h' F hF]

/-- Counting among the walls. -/
theorem length_filter [Fintype W] (p : ℕ → Bool) :
    (R.Ws.filter p).length = (Finset.univ.filter fun E => p (num E) = true).card :=
  length_filter_num hR.inj hR.nodup hR.mem p

end RoomOk
end Walls

/-! ## What the tables mean: complexes -/

section Sides
variable {Q : Type*} {nm : Q → ℕ}

/-- The entry of a table of sides; the quad `x` has the number `nm x`. -/
def code (nm : Q → ℕ) : Option (Sd Q) → ℕ
  | none => 0
  | some t => 4 * nm t.1 + t.2 + 1

@[simp] theorem code_none : code nm none = 0 := rfl
@[simp] theorem code_some (t : Sd Q) : code nm (some t) = 4 * nm t.1 + t.2 + 1 := rfl

theorem code_eq_zero {o : Option (Sd Q)} : code nm o = 0 ↔ o = none := by cases o <;> simp

/-- Different sides have different numbers. -/
theorem side_inj (h : Function.Injective nm) {s t : Sd Q} :
    4 * nm s.1 + (s.2 : ℕ) = 4 * nm t.1 + t.2 ↔ s = t := by
  constructor
  · intro e
    have h1 := s.2.2
    have h2 := t.2.2
    exact Prod.ext (h (by omega)) (Fin.ext (by omega))
  · rintro rfl; rfl

theorem code_inj (h : Function.Injective nm) : Function.Injective (code nm) := by
  rintro (_ | s) (_ | t) e
  · rfl
  · simp at e
  · simp at e
  · simp only [code_some, Nat.add_right_cancel_iff] at e
    rw [(side_inj h).1 e]

theorem side_lt {q : ℕ} (h : ∀ x, nm x < q) (s : Sd Q) : 4 * nm s.1 + (s.2 : ℕ) < 4 * q := by
  have h1 := s.2.2
  have h2 := h s.1
  omega

theorem side_div (s : Sd Q) : (4 * nm s.1 + (s.2 : ℕ)) / 4 = nm s.1 := by have := s.2.2; omega
theorem side_mod (s : Sd Q) : (4 * nm s.1 + (s.2 : ℕ)) % 4 = s.2 := by have := s.2.2; omega

/-- The number of the next side. -/
theorem nxs_side (nm : Q → ℕ) (s : Sd Q) :
    nxs (4 * nm s.1 + s.2) = 4 * nm s.nx.1 + (s.nx.2 : ℕ) := by
  obtain ⟨x, i⟩ := s
  simp only [nxs, Sd.nx, Fin.val_add]
  have := i.2
  simp only [Fin.val_one]
  omega

/-- Even sides have even numbers. -/
theorem side_even (nm : Q → ℕ) (s : Sd Q) : (4 * nm s.1 + (s.2 : ℕ)) % 2 = 0 ↔ s.Even := by
  obtain ⟨x, i⟩ := s
  simp only [Sd.Even, Fin.ext_iff]
  have := i.2
  simp only [Fin.val_zero, Fin.val_two]
  omega

end Sides

/-- `Gl` is the glue table of the complex `S`, the quad `x` has the number `nm x`. -/
structure CxRep {Q : Type} [Fintype Q] (S : QuadComplex Q) (q : ℕ) (Gl : List ℕ) (nm : Q → ℕ) :
    Prop where
  inj : Function.Injective nm
  lt : ∀ x, nm x < q
  card : Fintype.card Q = q
  len : Gl.length = 4 * q
  glue : ∀ s : Sd Q, gt Gl (4 * nm s.1 + s.2) = code nm (S.glue s)

/-- Every number below `q` is the number of a quad. -/
theorem CxRep.surj {Q : Type} [Fintype Q] {S : QuadComplex Q} {q : ℕ} {Gl : List ℕ} {nm : Q → ℕ}
    (h : CxRep S q Gl nm) {a : ℕ} (ha : a < q) : ∃ x, nm x = a := by
  classical
  have h1 : Finset.univ.image nm = Finset.range q := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_range.2 (h.lt x)
    · rw [Finset.card_image_of_injective _ h.inj, Finset.card_range, Finset.card_univ, h.card]
  have h2 : a ∈ Finset.univ.image nm := h1 ▸ Finset.mem_range.2 ha
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h2
  exact ⟨x, hx⟩

/-- Every number below `4 q` is the number of a side. -/
theorem CxRep.side_surj {Q : Type} [Fintype Q] {S : QuadComplex Q} {q : ℕ} {Gl : List ℕ}
    {nm : Q → ℕ} (h : CxRep S q Gl nm) {a : ℕ} (ha : a < 4 * q) :
    ∃ s : Sd Q, 4 * nm s.1 + (s.2 : ℕ) = a := by
  obtain ⟨x, hx⟩ := h.surj (a := a / 4) (by omega)
  exact ⟨(x, ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩), by simp only [hx]; omega⟩

/-- The tables `m` belong to the model `M` of a cutting: the glue table, the walls at the first ends of the
sides, and the sides on the edges. -/
structure RepM {W : Type*} [Fintype W] [DecidableEq W] {c : Rooms.Pos W} {σ : Equiv.Perm W}
    (num : W → ℕ) (n : ℕ) (M : Rooms.Pos.Model c σ) (m : Mst) (nm : M.Q → ℕ) : Prop where
  cx : CxRep M.C m.q m.Gl nm
  cwl : m.CW.length = 4 * m.q
  cw : ∀ s : Sd M.Q, gt m.CW (4 * nm s.1 + s.2) = num (M.cw s)
  ul : m.U.length = n
  use : ∀ E, gt m.U (num E) = code nm (M.use E)

/-! ## The interface to the coloring part -/

/-- The colors as numbers 0, 1, 2, 3. -/
def colN (x : Col) : ℕ := 2 * x.1.val + x.2.val

theorem colN_lt (x : Col) : colN x < 4 := by revert x; decide

theorem colN_inj : Function.Injective colN := by
  have h : ∀ x y : Col, colN x = colN y → x = y := by decide
  exact h

theorem colN_surj {k : ℕ} (hk : k < 4) : ∃ x, colN x = k := by
  have h : ∀ k : Fin 4, ∃ x : Col, colN x = k := by decide
  exact h ⟨k, hk⟩

/-- What the coloring part does: `col q Gl` is a list of `4 q` pairs of numbers below 4, the colors at the
first and at the second end of each side.  They are a coloring as in Theorem 3, for every connected complex
of the class C in the plane, however its quads are numbered. -/
def ColorSpec (col : ℕ → List ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ (Q : Type) [Fintype Q] (S : QuadComplex Q) (q : ℕ) (Gl : List ℕ) (nm : Q → ℕ),
    CxRep S q Gl nm → S.Connected → S.InC → S.Planar →
    ∃ f, S.IsColouring f ∧ QuadComplex.breaks f + Fintype.card Q ≤ S.links + 1 ∧
      ∀ s : Sd Q, (col q Gl).getD (4 * nm s.1 + s.2) (0, 0) = (colN (f s).1, colN (f s).2)

end Algorithm.Geo
