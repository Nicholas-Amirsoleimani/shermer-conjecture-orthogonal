module

public import Algorithm.Geo.Keys
public import Algorithm.Geo.Cut
public import Algorithm.Geo.Cx
public import Algorithm.Geo.Parts
public import Algorithm.Geo.Guards
public import Algorithm.Geo.PolyGeo

/-!
# The geometry half: from the polygons to the guards

Let `col` be a function that finds the coloring of the paper for every connected complex of quads that
is in the class C and in the plane (`ColorSpec`).  Then `geo col` finds the guards (`geo_ok`): at most
`(n + h) / 4` corners that see all of `P`.  It gets only the numbers of corners and the two tables of
comparisons.  If `col` is polynomial, so is `geo col`, and `PolynomialStatement` follows (`polynomial`).

How the parts fit, for all small `ε > 0`: `room_ok` (the tables describe the walls, moved by `ε`),
`cutL_ok` (the sweep finds a sequence of cuts), `modelL_ok` (the cuts give the complex of quads),
`colorAll_ok` (the colors of all its components), `geo_ok_of` (one color class guards `P`).
-/

@[expose] public section

namespace Algorithm.Geo

open Rooms RightAngle Filter Topology

/-- **The guards are right.**  For every region, the list `geo col (input C)` has at most `(n + h) / 4`
entries, all of them numbers of corners, and every point of `P` is seen from one of these corners. -/
theorem geo_ok {col : ℕ → List ℕ → List (ℕ × ℕ)} (hcol : ColorSpec col) (h : ℕ)
    (C : Fin (h + 1) → Rooms.Polygon) (P : Set Rooms.Pt) (hR : Rooms.IsRegion C P) :
    (geo col (input C)).length ≤ ((∑ i, (C i).N) + h) / 4 ∧
      (∀ i ∈ geo col (input C), i < ∑ i, (C i).N) ∧
      ∀ x ∈ P, ∃ i ∈ geo col (input C), ∃ g, (corners C)[i]? = some g ∧ segment ℝ g x ⊆ P := by
  obtain ⟨δ, hδ⟩ := (places C).exists_small
  have hd := hR.net.lft_step hδ
  have hraw := hR.net.raw hδ
  refine geo_ok_of hR hd hraw (lft_ok hR hδ) ?_
  filter_upwards [hraw.layout, room_ok hR hδ hd] with ε hL hr
  obtain ⟨S, hS, hc⟩ := cutL_ok hr hL
  obtain ⟨M, nm, hM⟩ := modelL_ok hr.inj hr.lt hS
  rw [← hc] at hM
  obtain ⟨l0, l1, l2⟩ := lam_wall hd
  have := nonempty_wall (C := C)
  obtain ⟨hQ, τ, a1, a2, a3, a4, a5⟩ := M.facts hL l0 l1 l2
  obtain ⟨f, h1, h2, h3⟩ := colorAll_ok hcol hM.cx (M.bal hL.ne) a1 a2 a3 a4 a5
  exact ⟨M, nm, f, hM, h1, by simpa using h2, h3⟩

/-- **From the coloring to the program.**  A polynomial function that finds the coloring of the paper
gives one program that finds the guards of every region in polynomial time. -/
theorem polynomial {col : ℕ → List ℕ → List (ℕ × ℕ)} (hcol : ColorSpec col)
    (hp : Poly fun x : ℕ × List ℕ => col x.1 x.2) : PolynomialStatement :=
  polynomial_of (geo col) (geo_poly hp) (geo_ok hcol)

end Algorithm.Geo
