module

public import Algorithm.Colr.Final
public import Algorithm.Colr.PolyCol
public import Algorithm.Geo.Final

/-!
# The theorem: the guards are found in polynomial time

`orthogonal_art_gallery_polynomial`: one program finds, for every orthogonal polygon with `n` corners and
`h` holes, at most `(n + h) / 4` of its corners that see all of it, and the number of its steps is bounded
by a polynomial in `n`.  Program, steps and input are defined in `Algorithm/Machine.lean`
(`PolynomialStatement`).

The proof has two halves.  `Algorithm/Geo` goes from the polygon to a complex of quads, and from colors of
its corners back to guards.  `Algorithm/Colr` finds these colors: the function `col` is right (`col_ok`)
and polynomial (`col_poly`).
-/

@[expose] public section

namespace Algorithm

/-- **The guards of an orthogonal polygon with holes are found in polynomial time.** -/
theorem orthogonal_art_gallery_polynomial : PolynomialStatement :=
  Geo.polynomial Colr.col_ok Colr.col_poly

end Algorithm
