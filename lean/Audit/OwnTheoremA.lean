module

public import Audit.OwnPolygon

/-! # The theorem in my own words, version A

"P is a bounded, connected region of the plane that is the closure of its interior and whose boundary consists
of h + 1 pairwise disjoint simple polygons with horizontal and vertical edges and n corners altogether.  Then at
most floor((n + h) / 4) guards at corners see all of P; g sees x if the segment from g to x lies in P."

Everything is written out with the Euclidean distance (discs), with no use of Mathlib's topology, segments or cyclic
numbers: bounded, inner point, closure, boundary point, connected.  The floor is the floor of a real number, seeing is
written with a parameter `t`.  One polygon is singled out as `outer`, the others are the holes. Corners of 180 degrees
are allowed. Only the PROOF uses the package. -/

@[expose] public section

namespace OwnA

/-- distance in the plane -/
noncomputable def d (p q : ℝ × ℝ) : ℝ := √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

def Bounded (P : Set (ℝ × ℝ)) : Prop := ∃ R : ℝ, ∀ p ∈ P, d p (0, 0) ≤ R
/-- a small disc about `p` lies in `P` -/
def InnerPoint (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∃ ε > 0, ∀ q, d p q < ε → q ∈ P
/-- every disc about `p` meets `S` -/
def Touches (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop := ∀ ε > 0, ∃ q ∈ S, d p q < ε
/-- every disc about `p` has a point in `P` and a point not in `P` -/
def BoundaryPoint (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  ∀ ε > 0, (∃ q ∈ P, d p q < ε) ∧ ∃ q, q ∉ P ∧ d p q < ε
/-- `P` is not empty and does not fall into two parts neither of which touches the other -/
def Connected (P : Set (ℝ × ℝ)) : Prop :=
  P.Nonempty ∧ ¬ ∃ A B : Set (ℝ × ℝ), A.Nonempty ∧ B.Nonempty ∧ A ∪ B = P ∧
    (∀ p ∈ A, ¬ Touches B p) ∧ ∀ p ∈ B, ¬ Touches A p

/-- the points between `a` and `b` -/
def between (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)}

/-- the number after `i`, going round -/
def nxt {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- a simple closed polygon with `n` corners; all edges horizontal or vertical -/
structure Poly (n : ℕ) where
  v : Fin n → ℝ × ℝ
  three : 3 ≤ n
  different : ∀ i j, v i = v j → i = j
  axis : ∀ i, (v i).2 = (v (nxt i)).2 ∨ (v i).1 = (v (nxt i)).1
  consecutive : ∀ i, ∀ x, x ∈ between (v i) (v (nxt i)) → x ∈ between (v (nxt i)) (v (nxt (nxt i))) →
    x = v (nxt i)
  others : ∀ i j, i ≠ j → nxt i ≠ j → nxt j ≠ i →
    ∀ x, x ∈ between (v i) (v (nxt i)) → x ∉ between (v j) (v (nxt j))

/-- the point `x` lies on the polygon -/
def Poly.On {n : ℕ} (p : Poly n) (x : ℝ × ℝ) : Prop := ∃ i, x ∈ between (p.v i) (p.v (nxt i))

/-- `P` is an orthogonal polygon with the outer polygon `outer` and the holes `hole 0, .., hole (h-1)`. -/
structure IsPolygonWithHoles (P : Set (ℝ × ℝ)) {n₀ : ℕ} (outer : Poly n₀) {h : ℕ} (n : Fin h → ℕ)
    (hole : ∀ k, Poly (n k)) : Prop where
  bounded : Bounded P
  connected : Connected P
  closure_of_interior : ∀ p, p ∈ P ↔ Touches {q | InnerPoint P q} p
  outer_apart : ∀ k x, outer.On x → ¬ (hole k).On x
  holes_apart : ∀ k l, k ≠ l → ∀ x, (hole k).On x → ¬ (hole l).On x
  boundary : ∀ p, BoundaryPoint P p ↔ outer.On p ∨ ∃ k, (hole k).On p

def Statement : Prop :=
  ∀ (P : Set (ℝ × ℝ)) (n₀ : ℕ) (outer : Poly n₀) (h : ℕ) (n : Fin h → ℕ) (hole : ∀ k, Poly (n k)),
    IsPolygonWithHoles P outer n hole →
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, (∃ i, g = outer.v i) ∨ ∃ k i, g = (hole k).v i) ∧
      (G.card : ℤ) ≤ ⌊(((n₀ + ∑ k, n k : ℕ) : ℝ) + h) / 4⌋ ∧
      ∀ x ∈ P, ∃ g ∈ G, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ((1 - t) * g.1 + t * x.1, (1 - t) * g.2 + t * x.2) ∈ P

/-! ## Mathlib's words mean the same -/
open Set

theorem between_eq (a b : ℝ × ℝ) : between a b = segment ℝ a b := by
  rw [segment_eq_image]
  ext x
  constructor
  · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, ⟨h0, h1⟩, by ext <;> simp⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, h0, h1, by ext <;> simp⟩

theorem dist_le_d (p q : ℝ × ℝ) : dist p q ≤ d p q := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.2 - q.2)]))
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 - q.1)]))

theorem d_le_dist (p q : ℝ × ℝ) : d p q ≤ 2 * dist p q := by
  have h1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have h3 : (0 : ℝ) ≤ dist p q := dist_nonneg
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h4 := sq_le_sq' (by linarith [abs_nonneg (p.1 - q.1)]) h1
  have h5 := sq_le_sq' (by linarith [abs_nonneg (p.2 - q.2)]) h2
  rw [sq_abs] at h4 h5
  nlinarith [sq_nonneg (dist p q)]

theorem innerPoint_iff {P : Set (ℝ × ℝ)} {p : ℝ × ℝ} : InnerPoint P p ↔ p ∈ interior P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, h1, h2⟩
    refine ⟨ε / 2, by linarith, fun q hq => h2 q ?_⟩
    have := d_le_dist p q
    rw [Metric.mem_ball, dist_comm] at hq; linarith
  · rintro ⟨ε, h1, h2⟩
    refine ⟨ε, h1, fun q hq => h2 ?_⟩
    rw [Metric.mem_ball, dist_comm]; exact (dist_le_d p q).trans_lt hq

theorem touches_iff {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} : Touches S p ↔ p ∈ closure S := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε h1; obtain ⟨q, h2, h3⟩ := h ε h1; exact ⟨q, h2, (dist_le_d p q).trans_lt h3⟩
  · intro h ε h1; obtain ⟨q, h2, h3⟩ := h (ε / 2) (by linarith)
    exact ⟨q, h2, by linarith [d_le_dist p q]⟩

theorem boundaryPoint_iff {P : Set (ℝ × ℝ)} {p : ℝ × ℝ} : BoundaryPoint P p ↔ p ∈ frontier P := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, ← touches_iff, ← touches_iff]
  exact ⟨fun h => ⟨fun ε h1 => (h ε h1).1, fun ε h1 => (h ε h1).2⟩, fun h ε h1 => ⟨h.1 ε h1, h.2 ε h1⟩⟩

theorem nxt_eq {n : ℕ} (i : Fin n) : nxt i = finRotate n i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [finRotate_apply]; ext; simp [nxt, Fin.val_add]

theorem Poly.own {n : ℕ} (p : Poly n) : Own.OrthogonalPolygon p.v where
  three := p.three
  different i j h := p.different i j h
  horizontal_or_vertical i := by rw [← nxt_eq]; exact p.axis i
  consecutive i := by
    simp only [Own.side, ← nxt_eq, ← between_eq]
    ext x
    refine ⟨fun h => p.consecutive i x h.1 h.2, ?_⟩
    rintro rfl
    simp only [between_eq]
    exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  others i j h1 h2 h3 := by
    simp only [Own.side, ← nxt_eq, ← between_eq] at *
    exact eq_empty_iff_forall_notMem.2 fun x h => p.others i j h1 h2 h3 x h.1 h.2

theorem Poly.on_iff {n : ℕ} (p : Poly n) (x : ℝ × ℝ) : p.On x ↔ x ∈ Own.curve p.v := by
  simp only [Poly.On, Own.curve, Own.side, mem_iUnion, ← nxt_eq, between_eq]

/-! ## Derivation from the package's theorem. The hypothesis `connected` is not used. -/

theorem statement_true : Statement := by
  intro P n₀ outer h n hole H
  obtain ⟨C₀, a1, a2, a3⟩ := outer.own.toRooms
  choose C b1 b2 b3 using fun k => (hole k).own.toRooms
  let D : Fin (h + 1) → Rooms.Polygon := Fin.cons C₀ C
  have key : Rooms.IsRegion D P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;> intro h1 <;>
        rw [Set.disjoint_left] <;> intro x <;> simp only [D, Fin.cons_zero, Fin.cons_succ, a3, b3, ← Poly.on_iff]
      · exact absurd rfl h1
      · exact H.outer_apart l x
      · exact fun h2 h3 => H.outer_apart k x h3 h2
      · exact H.holes_apart k l (fun h2 => h1 (by rw [h2])) x
    · have hc : IsClosed P := by
        have : P = closure {q | InnerPoint P q} := by ext p; rw [← touches_iff]; exact H.closure_of_interior p
        rw [this]; exact isClosed_closure
      obtain ⟨R, hR⟩ := H.bounded
      exact Metric.isCompact_of_isClosed_isBounded hc
        ((Metric.isBounded_closedBall (x := ((0, 0) : ℝ × ℝ)) (r := R)).subset fun p hp =>
          Metric.mem_closedBall.2 ((dist_le_d _ _).trans (hR p hp)))
    · ext p
      rw [← touches_iff, H.closure_of_interior p]
      have : {q | InnerPoint P q} = interior P := by ext q; exact innerPoint_iff
      rw [this]
    · ext p
      rw [← boundaryPoint_iff, H.boundary p, mem_iUnion]
      constructor
      · rintro (h1 | ⟨k, h1⟩)
        · exact ⟨0, by simp only [D, Fin.cons_zero, a3, ← Poly.on_iff]; exact h1⟩
        · exact ⟨k.succ, by simp only [D, Fin.cons_succ, b3, ← Poly.on_iff]; exact h1⟩
      · rintro ⟨i, h1⟩
        revert h1
        refine Fin.cases ?_ (fun k => ?_) i
        · simp only [D, Fin.cons_zero, a3, ← Poly.on_iff]; exact .inl
        · simp only [D, Fin.cons_succ, b3, ← Poly.on_iff]; exact fun h1 => .inr ⟨k, h1⟩
  obtain ⟨G, g1, g2, g3⟩ := orthogonal_art_gallery_with_holes h D P key
  refine ⟨G, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, j, hj⟩ := g1 g hg
    revert j
    refine Fin.cases ?_ (fun k => ?_) i
    · intro j hj
      obtain ⟨i, hi⟩ := a2 j
      exact .inl ⟨i, hj.trans hi⟩
    · intro j hj
      obtain ⟨i, hi⟩ := b2 k j
      exact .inr ⟨k, i, hj.trans hi⟩
  · rw [Int.le_floor]
    have h1 : (∑ i, (D i).N) ≤ n₀ + ∑ k, n k := by
      rw [Fin.sum_univ_succ]
      simp only [D, Fin.cons_zero, Fin.cons_succ]
      exact Nat.add_le_add a1 (Finset.sum_le_sum fun k _ => b1 k)
    have h2 : 4 * G.card ≤ (n₀ + ∑ k, n k) + h := by omega
    have h3 : (4 : ℝ) * G.card ≤ ((n₀ + ∑ k, n k : ℕ) : ℝ) + h := by exact_mod_cast h2
    rw [Int.cast_natCast]
    linarith
  · intro x hx
    obtain ⟨g, hg, hs⟩ := g3 x hx
    exact ⟨g, hg, fun t h0 h1 => hs (by rw [← between_eq]; exact ⟨t, h0, h1, rfl⟩)⟩

#print axioms statement_true

end OwnA
