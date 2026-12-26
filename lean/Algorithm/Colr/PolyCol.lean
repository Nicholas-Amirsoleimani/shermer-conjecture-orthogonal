module

public import Algorithm.Colr.Defs
public import Algorithm.Geo.PolyGeo

/-!
# The coloring is polynomial

Not needed to read the final theorem.  `col_poly`: the function `col` is `Poly`, for all inputs, also for
tables that belong to no complex.  The functions without loops are done by the tactic `poly`, functions on
finite types are constant tables (`Poly.of_fintype`).

`Poly.ud` is the tool for the loops "go down `n` times, come back up": one invariant bounds the states on
the way down, another one the results on the way up.  The loops are `classes`, `fill`, `core`, `msolve`,
`potL` and `Nt.net`.  On the way up there is always a table of colors whose length doesn't change.  On the
way down a list of names gets shorter; in `msolve` and `Nt.net` entries of tables are copied, so there the
invariants bound the numbers in the tables and their lengths.

Everything except `col_poly` and `Poly.ud` stands in the namespace `Algorithm.Colr.PolyCol`.
-/

@[expose] public section

noncomputable section

namespace Algorithm

/-- Down `n x` times, up again: `I` bounds the states on the way down, `J` the results on the way up. -/
theorem Poly.ud {α σ ρ : Type} [Enc α] [Enc σ] [Enc ρ] {d : α → σ → σ} {u : α → σ → ρ → ρ}
    {z : α → σ → ρ} {n : α → ℕ} {a : α → σ} (I : α → σ → Prop) (B : α → ℕ) (J : α → ρ → Prop) (C : α → ℕ)
    (I0 : ∀ x, I x (a x)) (Id : ∀ x s, I x s → I x (d x s)) (BI : ∀ x s, I x s → size s ≤ B x)
    (Jz : ∀ x s, I x s → J x (z x s)) (Ju : ∀ x s r, I x s → J x r → J x (u x s r))
    (BJ : ∀ x r, J x r → size r ≤ C x)
    (hn : Poly n := by poly) (ha : Poly a := by poly) (hd : Poly fun p : α × σ => d p.1 p.2 := by poly)
    (hu : Poly fun p : α × σ × ρ => u p.1 p.2.1 p.2.2 := by poly)
    (hz : Poly fun p : α × σ => z p.1 p.2 := by poly) (hB : PBdd B := by poly) (hC : PBdd C := by poly) :
    Poly fun x => Colr.ud (d x) (u x) (z x) (n x) (a x) := by
  have key : ∀ x i, I x ((d x)^[i] (a x)) := fun x i => by
    induction i with
    | zero => exact I0 x
    | succ i ih => rw [Function.iterate_succ_apply']; exact Id _ _ ih
  have h1 : Poly fun p : α × ℕ => (d p.1)^[p.2] (a p.1) :=
    .iterate (B := fun p => B p.1) (.snd .id) (ha.comp (.fst .id))
      (hd.comp (.pair (.fst (.fst .id)) (.snd .id))) (hB.comp Poly.id.fst.pbdd_size)
      fun p i _ => BI _ _ (key _ _)
  have h2 : Poly fun x => (List.range (n x)).map fun i => (d x)^[i] (a x) := .list_map h1 (by poly)
  have h3 : Poly fun x => z x ((d x)^[n x] (a x)) := hz.comp (.pair .id (h1.comp (.pair .id hn)))
  simp only [Colr.ud_eq]
  refine .foldr_inv (g := u) J h2 h3 hu hC (fun x => Jz _ _ (key _ _)) (fun x r s hs hr => ?_) BJ
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
  exact Ju _ _ _ (key _ _) hr

namespace Colr

open RightAngle
open Algorithm.Geo (colN nxs)
open Algorithm.Geo.PolyGeo (Le)

namespace PolyCol

/-! ## Sizes -/

/-- An entry of a list, read with any default value. -/
theorem le_getD {B : ℕ} {l : List ℕ} (h : Le B l) (i : ℕ) {d : ℕ} (hd : d ≤ B) : l.getD i d ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact hd
  | some a => exact h a (List.mem_of_getElem? e)

theorem size_z2_le (x : ZMod 2) : size x ≤ 2 := Fin.isLt (n := 2) x

theorem size_colors_le (l : List Col) : size l ≤ l.length * 6 + 1 :=
  size_list_le (K := 5) fun c _ => by
    have := size_z2_le c.1; have := size_z2_le c.2
    rw [size_prod]; omega

theorem size_ends_le (l : List CC) : size l ≤ l.length * 12 + 1 :=
  size_list_le (K := 11) fun c _ => by
    have := size_z2_le c.1.1; have := size_z2_le c.1.2
    have := size_z2_le c.2.1; have := size_z2_le c.2.2
    rw [size_prod, size_prod c.1, size_prod c.2]; omega

/-! ## Lists and entries -/

@[fun_prop] theorem poly_opN : Poly opN := by poly [opN]
@[fun_prop] theorem poly_cstep : Poly fun p : List ℕ × ℕ × ℕ => cstep p.1 p.2 := by poly [cstep]

@[fun_prop]
theorem poly_classes : Poly fun p : ℕ × List (ℕ × ℕ) => classes p.1 p.2 := by
  unfold classes
  refine .foldl_inv' (fun p T => T.length = p.1 ∧ Le p.1 T) (fun p => (p.1 + 2) * p.1 + 1)
    (fun p => ⟨List.length_range, fun a ha => (List.mem_range.1 ha).le⟩)
    (fun p T e _ h => ⟨(length_cstep T e).trans h.1, fun a ha => ?_⟩)
    fun p T h => size_nat_list_le h.2 h.1.le
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  split_ifs
  · exact h.2.entry _
  · exact h.2 z hz

@[fun_prop] theorem poly_clr : Poly fun p : List Col × ℕ => clr p.1 p.2 := by poly [clr]
@[fun_prop] theorem Oc.poly_t : Poly fun p : Oc × ℕ => p.1.t p.2 := by poly [Oc.t]
@[fun_prop] theorem Oc.poly_b : Poly fun p : Oc × ℕ => p.1.b p.2 := by poly [Oc.b]
@[fun_prop] theorem Oc.poly_bks : Poly fun p : Oc => p.bks := by poly [Oc.bks]
@[fun_prop] theorem Oc.poly_ends : Poly fun p : Oc × ℕ => p.1.ends p.2 := by poly [Oc.ends]
@[fun_prop] theorem Oc.poly_cnt : Poly fun p : Oc × ℕ × ℕ => p.1.cnt p.2.1 p.2.2 := by poly [Oc.cnt]
@[fun_prop] theorem Oc.poly_on : Poly fun p : Oc × ℕ => p.1.on p.2 := by poly [Oc.on]
@[fun_prop] theorem Oc.poly_supp : Poly fun p : Oc × ℕ => p.1.supp p.2 := by poly [Oc.supp]
@[fun_prop] theorem Oc.poly_dbl : Poly fun p : Oc × ℕ => p.1.dbl p.2 := by poly [Oc.dbl]
@[fun_prop] theorem Oc.poly_kinds : Poly fun p : Oc × ℕ => p.1.kinds p.2 := by poly [Oc.kinds]
@[fun_prop] theorem poly_kdAt : Poly fun p : List Kd × ℕ => kdAt p.1 p.2 := by poly [kdAt]
@[fun_prop]
theorem poly_nbr : Poly fun p : List (ℕ × ℕ) × List ℕ × ℕ => nbr p.1 p.2.1 p.2.2 := by poly [nbr]
@[fun_prop]
theorem poly_bc : Poly fun p : Oc × Kd × List ℕ × List Col × ℕ =>
    bc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [bc]
@[fun_prop]
theorem poly_asks : Poly fun p : Oc × Kd × List ℕ × ℕ × ℕ =>
    asks p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [asks]
@[fun_prop]
theorem poly_good : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List ℕ × List Col =>
    good p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [good]
@[fun_prop]
theorem poly_ct : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List ℕ × ℕ =>
    ct p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [ct]

/-! ## Fill and core -/

@[fun_prop]
theorem poly_pick : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List (List Col) × List ℕ × List ℕ =>
    pick p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by poly [pick]
@[fun_prop]
theorem poly_dn : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List (List Col) × List ℕ × List ℕ =>
    dn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by poly [dn]
@[fun_prop]
theorem poly_up : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List (List Col) × List ℕ × List ℕ × List Col =>
    up p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by poly [up]

theorem size_dn_le (A : List (ℕ × ℕ)) (D : Oc) (k : List Kd) (F : List (List Col)) (keep Z : List ℕ) :
    size (dn A D k F keep Z) ≤ size Z := dn_sublist.size_le

@[fun_prop]
theorem poly_fill : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List (List Col) × List ℕ × List Col × List ℕ =>
    fill p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  unfold fill
  exact .ud (fun p Z => size Z ≤ size p.2.2.2.2.2.2) (fun p => size p.2.2.2.2.2.2)
    (fun p r => r.length = p.2.2.2.2.2.1.length) (fun p => p.2.2.2.2.2.1.length * 6 + 1)
    (fun p => le_rfl) (fun p Z h => (size_dn_le _ _ _ _ _ _).trans h) (fun p Z h => h)
    (fun p Z _ => rfl) (fun p Z r _ h => (length_up _ _).trans h)
    (fun p r h => h ▸ size_colors_le r)

@[fun_prop]
theorem poly_core : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List ℕ =>
    core p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold core
  exact .iterate_inv' (fun p _ Z => size Z ≤ size p.2.2.2) (fun p => size p.2.2.2) (fun p => le_rfl)
    (fun p i Z _ h => (size_dn_le _ _ _ _ _ _).trans h) fun p i Z _ h => h

/-! ## `msolve` -/

@[fun_prop]
theorem poly_mrg : Poly fun p : Oc × ℕ × ℕ × ℕ => mrg p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [mrg]
@[fun_prop]
theorem poly_leafAt : Poly fun p : List (ℕ × ℕ) × List ℕ × Oc × ℕ =>
    leafAt p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [leafAt]
@[fun_prop]
theorem poly_mstep : Poly fun p : List (ℕ × ℕ) × List ℕ × Oc => mstep p.1 p.2 := by poly [mstep]
@[fun_prop] theorem poly_mdn : Poly fun p : List (ℕ × ℕ) × List ℕ × Oc => mdn p.1 p.2 := by poly [mdn]
@[fun_prop]
theorem poly_mup : Poly fun p : List (ℕ × ℕ) × (List ℕ × Oc) × List Col =>
    mup p.1 p.2.1 p.2.2 := by poly [mup]

/-- The three lists of `D` are at most `L` long and hold numbers up to `M`. -/
structure OInv (M L : ℕ) (D : Oc) : Prop where
  E : Le M D.E
  tr : Le M D.tr
  blk : Le M D.blk
  lE : D.E.length ≤ L
  ltr : D.tr.length ≤ L
  lblk : D.blk.length ≤ L

section Msolve
variable {M L : ℕ} {D : Oc}

theorem OInv.size_le (h : OInv M L D) : size D ≤ 3 * ((M + 2) * L + 1) + 2 := by
  have h1 := size_nat_list_le h.E h.lE
  have h2 := size_nat_list_le h.tr h.ltr
  have h3 := size_nat_list_le h.blk h.lblk
  rw [size_oc, Oc.toTuple, size_pair, size_pair]
  omega

theorem oInv_size (D : Oc) : OInv (size D) (size D) D := by
  have h0 : size D = size D.E + (size D.tr + size D.blk + 1) + 1 := rfl
  have h1 := length_lt_size D.E
  have h2 := length_lt_size D.tr
  have h3 := length_lt_size D.blk
  exact ⟨(Geo.PolyGeo.le_size _).mono (by omega), (Geo.PolyGeo.le_size _).mono (by omega),
    (Geo.PolyGeo.le_size _).mono (by omega), by omega, by omega, by omega⟩

theorem OInv.mrg (h : OInv M L D) (e1 e2 : ℕ) {p : ℕ} (hp : p ≤ M) : OInv M L (mrg D e1 e2 p) where
  E := h.E.sublist List.erase_sublist
  tr := h.tr.set hp _
  blk := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    split_ifs
    · exact h.blk.entry _
    · exact h.blk b hb
  lE := List.erase_sublist.length_le.trans h.lE
  ltr := (List.length_set ..).trans_le h.ltr
  lblk := (List.length_map _).trans_le h.lblk

theorem OInv.mstep {A : List (ℕ × ℕ)} {s : List ℕ × Oc} (h : OInv M L s.2) (hs : Le M s.1) {r : ℕ × Oc}
    (hr : mstep A s = some r) : OInv M L r.2 := by
  unfold Colr.mstep at hr
  split at hr
  · cases hr; exact h
  · obtain ⟨t, _, ht⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? hr)
    unfold leafAt at ht
    dsimp only at ht
    split_ifs at ht
    cases ht
    exact h.mrg _ _ ((hs.sublist List.filter_sublist).entry _)

end Msolve

@[fun_prop]
theorem poly_msolve : Poly fun p : List (ℕ × ℕ) × List ℕ × Oc × ℕ =>
    msolve p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold msolve
  refine .ud (fun p s => size s.1 ≤ size p.2.1 ∧ Le (size p.2.1 + size p.2.2.1) s.1 ∧
      OInv (size p.2.1 + size p.2.2.1) (size p.2.2.1) s.2)
    (fun p => size p.2.1 + (3 * ((size p.2.1 + size p.2.2.1 + 2) * size p.2.2.1 + 1) + 2) + 1)
    (fun p r => r.length = p.2.2.2) (fun p => p.2.2.2 * 6 + 1)
    (fun p => ⟨le_rfl, (Geo.PolyGeo.le_size _).mono (Nat.le_add_right _ _), ?_⟩)
    (fun p s h => ?_) (fun p s h => ?_)
    (fun p s _ => List.length_replicate) (fun p s r _ h => (length_mup _ _).trans h)
    (fun p r h => h ▸ size_colors_le r)
  · have h := oInv_size p.2.2.1
    exact ⟨h.E.mono (by omega), h.tr.mono (by omega), h.blk.mono (by omega), h.lE, h.ltr, h.lblk⟩
  · cases e : mstep p.1 s with
    | none => rw [mdn_none e]; exact h
    | some r =>
      rw [mdn_some e]
      exact ⟨(size_erase_le _ _).trans h.1, h.2.1.sublist List.erase_sublist, h.2.2.mstep h.2.1 e⟩
  · have h1 := h.1
    have h2 := h.2.2.size_le
    rw [size_prod]; omega

/-! ## The four tracks -/

@[fun_prop] theorem poly_once : Poly fun p : Oc × List Col × ℕ => once p.1 p.2.1 p.2.2 := by poly [once]
@[fun_prop]
theorem poly_guard : Poly fun p : Oc × ℕ × List Col × ℕ =>
    guard p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [Colr.guard]
@[fun_prop]
theorem poly_around : Poly fun p : List (ℕ × ℕ) × List ℕ × List ℕ × ℕ × ℕ =>
    around p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [around]
@[fun_prop]
theorem poly_reb : Poly fun p : List (ℕ × ℕ) × Oc × ℕ × List ℕ × List ℕ × ℕ × List Col × ℕ × ℕ × ℕ =>
    reb p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
      p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 := by
  poly [reb]
@[fun_prop]
theorem poly_base : Poly fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
    base p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [base]
@[fun_prop]
theorem poly_tryP : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    tryP p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2 := by
  poly [tryP]
@[fun_prop]
theorem poly_flips : Poly fun p : List (ℕ × ℕ) × Oc × List Kd × List ℕ × List ℕ × ℕ =>
    flips p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by poly [flips]

/-! ## From axes to corner colors -/

@[fun_prop] theorem poly_wsN : Poly fun p : List Col × ℕ => wsN p.1 p.2 := by poly [wsN]
@[fun_prop]
theorem poly_into : Poly fun p : ℕ × List ℕ × List ℕ × ℕ =>
    into p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [into]
@[fun_prop]
theorem poly_pleaf : Poly fun p : ℕ × List ℕ × List ℕ => pleaf p.1 p.2.1 p.2.2 := by poly [pleaf]
@[fun_prop] theorem poly_pdn : Poly fun p : ℕ × List ℕ × List ℕ => pdn p.1 p.2.1 p.2.2 := by poly [pdn]
@[fun_prop]
theorem poly_pup : Poly fun p : ℕ × List ℕ × List Col × List ℕ × List Col =>
    pup p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [pup]

@[fun_prop]
theorem poly_potL : Poly fun p : ℕ × List ℕ × List ℕ × List Col => potL p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h : Poly fun p : ℕ × List ℕ × List ℕ × List Col =>
      ud (pdn p.1 p.2.2.1) (pup p.1 p.2.2.1 p.2.2.2) (fun _ => List.replicate p.1 0) p.2.1.length p.2.1 := by
    refine .ud (fun p Y => size Y ≤ size p.2.1) (fun p => size p.2.1) (fun p r => r.length = p.1)
      (fun p => p.1 * 6 + 1) (fun p => le_rfl) (fun p Y h => ?_) (fun p Y h => h)
      (fun p Y _ => List.length_replicate) (fun p Y r _ h => (length_pup _ _ _ _ _).trans h)
      (fun p r h => h ▸ size_colors_le r)
    unfold pdn
    split
    · exact h
    · exact (size_erase_le _ _).trans h
  unfold potL
  poly

/-! ## One piece and the tests -/

@[fun_prop] theorem poly_fg : Poly fun p : List CC × ℕ => fg p.1 p.2 := by poly [fg]
@[fun_prop] theorem poly_sp : Poly fun c : CC => sp c.1 c.2 := .of_fintype _
@[fun_prop] theorem poly_neg : Poly fun c : SP => neg c := .of_fintype _
@[fun_prop] theorem poly_sg : Poly fun p : List CC × ℕ => sg p.1 p.2 := by poly [sg]
@[fun_prop] theorem poly_ip1 : Poly fun p : SP × SP => ip1 p.1 p.2 := by poly [ip1]
@[fun_prop] theorem poly_twin : Poly fun p : List CC × List ℕ => twin p.1 p.2 := by poly [twin]
@[fun_prop] theorem poly_goodL : Poly fun p : List CC × List ℕ => goodL p.1 p.2 := by poly [goodL]
@[fun_prop] theorem poly_bqL : Poly fun p : List CC × ℕ => bqL p.1 p.2 := by poly [bqL]
@[fun_prop] theorem Pc.poly_inn : Poly fun p : Pc × ℕ => p.1.inn p.2 := by poly [Pc.inn]
@[fun_prop] theorem Pc.poly_Sd : Poly Pc.Sd := by unfold Pc.Sd; poly
@[fun_prop] theorem Pc.poly_ex : Poly fun P : Pc => P.ex := by poly [Pc.ex]
@[fun_prop] theorem Pc.poly_T : Poly fun P : Pc => P.T := by poly [Pc.T]
@[fun_prop] theorem Pc.poly_KK : Poly fun P : Pc => P.KK := by poly [Pc.KK]
@[fun_prop] theorem Pc.poly_lkK : Poly fun P : Pc => P.lkK := by poly [Pc.lkK]
@[fun_prop] theorem Pc.poly_bk : Poly fun P : Pc => P.bk := by poly [Pc.bk]
@[fun_prop] theorem Pc.poly_h1 : Poly fun P : Pc => P.h1 := by poly [Pc.h1]
@[fun_prop] theorem Pc.poly_paints : Poly fun P : Pc × List CC => P.1.paints P.2 := by poly [Pc.paints]
@[fun_prop] theorem Pc.poly_cost : Poly fun P : Pc × List CC => P.1.cost P.2 := by poly [Pc.cost]
@[fun_prop] theorem Pc.poly_h2 : Poly fun P : Pc => P.h2 := by poly [Pc.h2]
@[fun_prop] theorem Pc.poly_fine1 : Poly fun P : Pc × List CC => P.1.fine1 P.2 := by poly [Pc.fine1]
@[fun_prop]
theorem Pc.poly_fine2 : Poly fun P : Pc × List CC × List CC => P.1.fine2 P.2.1 P.2.2 := by poly [Pc.fine2]

/-! ## A piece without cycle -/

@[fun_prop] theorem poly_tracksN : Poly fun p : ℕ × List ℕ => tracksN p.1 p.2 := by poly [tracksN]
@[fun_prop] theorem poly_prsN : Poly fun p : List ℕ × List ℕ => prsN p.1 p.2 := by poly [prsN]
@[fun_prop]
theorem poly_axes : Poly fun p : ℕ × List ℕ × List Col => axes p.1 p.2.1 p.2.2 := by poly [axes]
@[fun_prop]
theorem poly_fw0 : Poly fun p : ℕ × List Col × List Col => fw0 p.1 p.2.1 p.2.2 := by poly [fw0]
@[fun_prop] theorem Pc.poly_tr : Poly fun P : Pc => P.tr := by poly [Pc.tr]
@[fun_prop] theorem Pc.poly_trs : Poly fun P : Pc => P.trs := by poly [Pc.trs]
@[fun_prop] theorem Pc.poly_D : Poly fun P : Pc => P.D := by poly [Pc.D]
@[fun_prop] theorem Pc.poly_U : Poly fun P : Pc => P.U := by poly [Pc.U]
@[fun_prop] theorem Pc.poly_paintT : Poly fun P : Pc × List Col => P.1.paintT P.2 := by poly [Pc.paintT]
@[fun_prop] theorem Pc.poly_DU : Poly fun P : Pc => P.DU := by poly [Pc.DU]
@[fun_prop] theorem poly_treeC : Poly fun P : Pc => treeC P := by poly [treeC]

/-! ## A piece with one cycle -/

@[fun_prop] theorem poly_cutN : Poly fun p : List ℕ × ℕ => cutN p.1 p.2 := by poly [cutN]
@[fun_prop] theorem poly_armN : Poly fun p : ℕ × List ℕ × ℕ => armN p.1 p.2.1 p.2.2 := by poly [armN]
@[fun_prop] theorem poly_okA : Poly fun p : Pc × ℕ => okA p.1 p.2 := by poly [okA]
@[fun_prop] theorem poly_triples : Poly fun p : Pc => triples p := by poly [triples]
@[fun_prop]
theorem poly_shift : Poly fun p : Pc × List Col × ℕ × Col =>
    shift p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [shift]
@[fun_prop]
theorem poly_shut : Poly fun p : Pc × List ℕ × List ℕ × List Col =>
    shut p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [shut]
@[fun_prop] theorem poly_ltr : Poly fun p : Pc × ℕ => ltr p.1 p.2 := by poly [ltr]
@[fun_prop] theorem poly_lT : Poly fun p : Pc × ℕ => lT p.1 p.2 := by poly [lT]
@[fun_prop] theorem poly_lc1 : Poly fun p : Pc × ℕ => lc1 p.1 p.2 := by poly [lc1]
@[fun_prop] theorem poly_lc2 : Poly fun p : Pc × ℕ => lc2 p.1 p.2 := by poly [lc2]
@[fun_prop] theorem poly_lrr : Poly fun p : Pc × ℕ => lrr p.1 p.2 := by poly [lrr]
@[fun_prop] theorem poly_lA : Poly fun p : Pc × ℕ => lA p.1 p.2 := by poly [lA]
@[fun_prop] theorem poly_lH : Poly fun p : Pc × ℕ => lH p.1 p.2 := by poly [lH]
@[fun_prop] theorem poly_lAP : Poly fun p : Pc × ℕ => lAP p.1 p.2 := by poly [lAP]
@[fun_prop] theorem poly_lD : Poly fun p : Pc × ℕ => lD p.1 p.2 := by poly [lD]
@[fun_prop] theorem poly_lk : Poly fun p : Pc × ℕ => lk p.1 p.2 := by poly [Colr.lk]
@[fun_prop] theorem poly_lU : Poly fun p : Pc × ℕ => lU p.1 p.2 := by poly [lU]
@[fun_prop] theorem poly_lD4 : Poly fun p : Pc × ℕ => lD4 p.1 p.2 := by poly [lD4]
@[fun_prop] theorem poly_zer : Poly fun p : Pc => zer p := by poly [zer]
@[fun_prop] theorem poly_lat : Poly fun p : Pc × ℕ => lat p.1 p.2 := by poly [lat]
@[fun_prop] theorem poly_lfy : Poly fun p : Pc × ℕ => lfy p.1 p.2 := by poly [lfy]
@[fun_prop] theorem poly_lfz : Poly fun p : Pc × ℕ => lfz p.1 p.2 := by poly [lfz]
@[fun_prop] theorem poly_tnH : Poly fun p : Fin 3 × Col => tnH p.1 p.2 := .of_fintype _
@[fun_prop] theorem poly_lg : Poly fun p : Pc × ℕ × Fin 3 => lg p.1 p.2.1 p.2.2 := by poly [lg]
@[fun_prop]
theorem poly_lgo : Poly fun p : Pc × List ℕ × ℕ × List Col =>
    lgo p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [lgo]
@[fun_prop] theorem poly_lvlA : Poly fun p : Pc × List ℕ × ℕ => lvlA p.1 p.2.1 p.2.2 := by poly [lvlA]
@[fun_prop] theorem poly_lvlB : Poly fun p : Pc × List ℕ × ℕ => lvlB p.1 p.2.1 p.2.2 := by poly [lvlB]
@[fun_prop]
theorem poly_axN : Poly fun p : Pc × ℕ × ℕ × ℕ => axN p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [axN]
@[fun_prop] theorem poly_lW : Poly fun p : Pc × List ℕ => lW p.1 p.2 := by poly [lW]
@[fun_prop] theorem poly_lgC : Poly fun p : Pc × List ℕ => lgC p.1 p.2 := by poly [lgC]
@[fun_prop] theorem poly_lvlC : Poly fun p : Pc × List ℕ => lvlC p.1 p.2 := by poly [lvlC]
@[fun_prop] theorem poly_ringC : Poly fun p : Pc => ringC p := by poly [ringC]
@[fun_prop] theorem poly_cands : Poly fun p : Pc => cands p := by poly [cands]
@[fun_prop] theorem poly_piece : Poly fun p : Pc => piece p := by poly [piece]

/-! ## The net -/

@[fun_prop] theorem Nt.poly_pc : Poly fun p : Nt × ℕ × List ℕ => p.1.pc p.2.1 p.2.2 := by poly [Nt.pc]
@[fun_prop] theorem Nt.poly_dl : Poly fun p : Nt × ℕ × List ℕ => p.1.dl p.2.1 p.2.2 := by poly [Nt.dl]
@[fun_prop]
theorem Nt.poly_conn : Poly fun p : Nt × List ℕ × List ℕ => p.1.conn p.2.1 p.2.2 := by poly [Nt.conn]
@[fun_prop] theorem Nt.poly_top : Poly fun p : Nt × List ℕ × List ℕ => p.1.top p.2 := by poly [Nt.top]
@[fun_prop] theorem Nt.poly_nxt : Poly fun p : Nt × ℕ × List ℕ => p.1.nxt p.2.1 p.2.2 := by poly [Nt.nxt]
@[fun_prop] theorem Nt.poly_dn : Poly fun p : Nt × List ℕ × List ℕ => p.1.dn p.2 := by poly [Nt.dn]
@[fun_prop] theorem poly_tu2 : Poly fun p : (Fin 3 × Col) × CC => tu2 p.1 p.2 := .of_fintype _
@[fun_prop]
theorem Pc.poly_val : Poly fun p : Pc × List CC × List CC × Fin 3 × Col =>
    p.1.val p.2.1 p.2.2 := by poly [Pc.val]
@[fun_prop]
theorem Pc.poly_glue : Poly fun p : Pc × List CC × List CC × Fin 3 × Col =>
    p.1.glue p.2.1 p.2.2 := by poly [Pc.glue]
@[fun_prop]
theorem Nt.poly_up : Poly fun p : Nt × (List ℕ × List ℕ) × List CC =>
    p.1.up p.2.1 p.2.2 := by poly [Nt.up]

/-- The links after a piece was taken out are old links or numbers of sides. -/
theorem le_nxt {C : Nt} {M K : ℕ} {lk : List ℕ} (hq : 4 * C.q ≤ M) (h : Le M lk) : Le M (C.nxt K lk) := by
  have h1 : Le M (C.dl K lk) := fun a ha => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hs
    split_ifs
    · omega
    · exact le_getD h _ (by omega)
  unfold Nt.nxt
  dsimp only
  split_ifs
  · split
    · exact h1
    · exact (h1.set (h.entry _) _).set (h.entry _) _
  · exact h1

@[fun_prop]
theorem Nt.poly_net : Poly fun C : Nt => C.net := by
  have key : ∀ C : Nt, 4 * C.q ≤ 4 * size C ∧ C.soft0.length ≤ 4 * size C ∧ Le (4 * size C) C.soft0 := by
    intro C
    have h0 : size C = size C.q + (size C.pcs + (size C.hard + (size C.soft0 + size C.stx + 1) + 1) + 1) +
      1 := rfl
    have h1 := length_lt_size C.soft0
    rw [size_nat] at h0
    exact ⟨by omega, by omega, (Geo.PolyGeo.le_size _).mono (by omega)⟩
  unfold Nt.net
  refine .ud (fun C s => size s.1 ≤ size C.pcs.dedup ∧ s.2.length ≤ 4 * size C ∧ Le (4 * size C) s.2)
    (fun C => size C.pcs.dedup + ((4 * size C + 2) * (4 * size C) + 1) + 1)
    (fun C r => r.length = 4 * C.q) (fun C => 4 * C.q * 12 + 1)
    (fun C => ⟨le_rfl, (key C).2⟩) (fun C s h => ?_) (fun C s h => ?_)
    (fun C s _ => List.length_replicate) (fun C s r _ h => C.length_up s h)
    (fun C r h => h ▸ size_ends_le r)
  · unfold Nt.dn
    split
    · exact h
    · exact ⟨(size_erase_le _ _).trans h.1, (C.length_nxt _ _).trans_le (key C).1, le_nxt (key C).1 h.2.2⟩
  · have h1 := size_nat_list_le h.2.2 h.2.1
    have h2 := h.1
    rw [size_prod]; omega

/-! ## The whole -/

@[fun_prop] theorem poly_glN : Poly fun p : ℕ × List ℕ × ℕ => glN p.1 p.2.1 p.2.2 := by poly [glN]
@[fun_prop]
theorem poly_isL : Poly fun p : ℕ × List ℕ × ℕ × ℕ => isL p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [isL]
@[fun_prop] theorem poly_stN : Poly fun p : ℕ × List ℕ × ℕ => stN p.1 p.2.1 p.2.2 := by poly [stN]
@[fun_prop] theorem poly_sfN : Poly fun p : ℕ × List ℕ × ℕ => sfN p.1 p.2.1 p.2.2 := by poly [sfN]
@[fun_prop] theorem poly_hardN : Poly fun p : ℕ × List ℕ => hardN p.1 p.2 := by poly [hardN]
@[fun_prop] theorem poly_softN : Poly fun p : ℕ × List ℕ => softN p.1 p.2 := by poly [softN]
@[fun_prop] theorem poly_pcsN : Poly fun p : ℕ × List ℕ => pcsN p.1 p.2 := by poly [pcsN]
@[fun_prop] theorem poly_ntOf : Poly fun p : ℕ × List ℕ => ntOf p.1 p.2 := by poly [ntOf]
@[fun_prop] theorem poly_preN : Poly fun p : Nt × List CC × ℕ => preN p.1 p.2.1 p.2.2 := by poly [preN]
@[fun_prop] theorem poly_strp : Poly strp := .of_fintype _
@[fun_prop] theorem poly_mod4 : Poly mod4 := Poly.fin_mk (by poly : Poly fun s : ℕ => s % 4) _
@[fun_prop] theorem poly_fstL : Poly fun p : ℕ × List ℕ × ℕ => fstL p.1 p.2.1 p.2.2 := by poly [fstL]
@[fun_prop] theorem poly_colC : Poly fun p : ℕ × List ℕ => colC p.1 p.2 := by poly [colC]
@[fun_prop] theorem poly_colN : Poly fun p : Col => colN p := .of_fintype _

end PolyCol

open PolyCol in
/-- **The coloring is polynomial**, for all inputs. -/
theorem col_poly : Poly fun x : ℕ × List ℕ => col x.1 x.2 := by poly [col]

end Colr

end Algorithm
