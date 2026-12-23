module

public import RightAngle.Tracks
public import RightAngle.NoFour

/-! # A region with one cycle: the data and the two counts

`Ring`: the region cut open at any of three quads `a 0, a 1, a 2` which the cycle passes straight
is a tree. `a i` = the side by which the cycle leaves that quad, `(a i).nx` = its third side, the
fourth side is closed. `arm i` = the sides of the tracks that hang at the third side.
(`Ring.zb`) counts closed sides, (`Ring.gl`) is the master inequality. -/

@[expose] public section

namespace RightAngle
theorem quadZ : ∀ x0 x1 w0 w1 c0 c1 c2 c3 b : Bool, (x0 → w0) → (x1 → w1) →
    ((x0 || x1) → (c0 || c1 || c2 || c3)) →
    ((x0 && w1 && !x1 && !c0 && !c2) → b) → ((x1 && w0 && !x0 && !c1 && !c3) → b) →
    (x0 && x1).toNat + (x1 && x0).toNat +
      2 * ((x0 && (w1 && !x1)).toNat + (x1 && (w0 && !x0)).toNat) +
      2 * ((x0 && (c0 && !w1)).toNat + (x1 && (c1 && !w0)).toNat + (x0 && (c2 && !w1)).toNat +
        (x1 && (c3 && !w0)).toNat) ≤
    2 * ((x0 && c0).toNat + (x1 && c1).toNat + (x0 && c2).toNat + (x1 && c3).toNat) +
      2 * b.toNat := by decide
end RightAngle

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

/-- Take one link out. -/
def Body.cut {Q : Type*} (B : Body Q) (a : Sd Q) : Body Q where
  K := B.K
  lk s := if s = a ∨ s = B.lk a then s else B.lk s
  inv s := by
    by_cases h : s = a ∨ s = B.lk a
    · simp only [h, ite_true]
    · have h1 : ¬ (B.lk s = a ∨ B.lk s = B.lk a) := by
        rintro (h2 | h2)
        · exact h (Or.inr (by rw [← h2, B.inv]))
        · exact h (Or.inl (by rw [← B.inv s, h2, B.inv]))
      simp only [h, h1, ite_false, B.inv]
  mem s hs := by
    by_cases h : s = a ∨ s = B.lk a
    · simp [h] at hs
    · simp only [h, ite_false] at hs; exact B.mem s hs

structure Ring (Q : Type*) [Fintype Q] where
  B : Body Q
  ex : Finset (Sd Q)
  hex : ∀ e ∈ ex, B.lk e = e ∧ e.1 ∈ B.K
  cs : ∀ q ∈ B.K, ∃ s : Sd Q, s.1 = q ∧ B.lk s = s ∧ s ∉ ex
  a : Fin 3 → Sd Q
  arm : Fin 3 → Finset (Sd Q)
  inj : ∀ i j, (a i).1 = (a j).1 → i = j
  la : ∀ i, B.lk (a i) ≠ a i
  lw : ∀ i, B.lk (op (a i)) ≠ op (a i)
  so : ∀ i, B.lk (op (a i).nx) = op (a i).nx ∧ op (a i).nx ∉ ex
  tree : ∀ i, (B.cut (a i)).Tree
  armS : ∀ i, B.Sat (arm i)
  armn : ∀ i, (a i).nx ∈ arm i
  arma : ∀ i j, a j ∉ arm i
  armQ : ∀ i, ∀ s ∈ arm i, s.nx ∉ arm i → s.1 = (a i).1

/-- 1 or 0 -/
def bn (p : Prop) : ℕ := (decide p).toNat

theorem bn_ite (p : Prop) [Decidable p] : (if p then 1 else 0) = bn p := by
  unfold bn; by_cases h : p <;> simp [h]

theorem card_sd {Q : Type*} [Fintype Q] (P : Sd Q → Prop) (X : Finset (Sd Q))
    (hX : ∀ s, s ∈ X ↔ P s) :
    X.card = ∑ q : Q, (bn (P (q, 0)) + bn (P (q, 1)) + bn (P (q, 2)) + bn (P (q, 3))) := by
  have h1 : X = univ.filter P := by ext s; simp [hX]
  rw [h1, card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fin.sum_univ_four]
  simp only [bn_ite]

theorem card_qd {Q : Type*} [Fintype Q] (P : Q → Prop) (X : Finset Q)
    (hX : ∀ s, s ∈ X ↔ P s) : X.card = ∑ q : Q, bn (P q) := by
  have h1 : X = univ.filter P := by ext s; simp [hX]
  rw [h1, card_filter]
  exact Finset.sum_congr rfl fun q _ => bn_ite _

/-- closed under "opposite" -/
def OpS {Q : Type*} (X : Finset (Sd Q)) : Prop := ∀ s, op s ∈ X ↔ s ∈ X

theorem Body.Sat.ops {Q : Type*} [Fintype Q] {B : Body Q} {X : Finset (Sd Q)} (h : B.Sat X) :
    OpS X := fun _ => h.op_iff

theorem OpS.side {Q : Type*} {X : Finset (Sd Q)} (h : OpS X) {s t : Sd Q} (h1 : t.1 = s.1) :
    (t ∈ X ↔ s ∈ X) ∨ (t ∈ X ↔ s.nx ∈ X) := by
  have key : ∀ i j : Fin 4, j = i ∨ j = i + 2 ∨ j = i + 1 ∨ j = i + 1 + 2 := by decide
  obtain ⟨q, j⟩ := t
  obtain ⟨q', i⟩ := s
  simp only at h1
  subst h1
  rcases key i j with rfl | rfl | rfl | rfl
  · exact Or.inl Iff.rfl
  · exact Or.inl (h (q, i))
  · exact Or.inr Iff.rfl
  · exact Or.inr (h (q, i + 1))

namespace Ring
variable {Q : Type*} [Fintype Q] (R : Ring Q)

/-- a closed side -/
def Cl (s : Sd Q) : Prop := R.B.lk s = s ∧ s ∉ R.ex
/-- the exits in `X` -/
def E (X : Finset (Sd Q)) : Finset (Sd Q) := X.filter fun s => s ∈ R.ex
/-- the closed sides in `X` -/
def Z (X : Finset (Sd Q)) : Finset (Sd Q) := X.filter R.Cl
/-- the quads with one direction in `X`, the other in `W - X`, and no closed side in `X` -/
def bd (X W : Finset (Sd Q)) : Finset Q := univ.filter fun q =>
  ∃ s : Sd Q, s.1 = q ∧ s ∈ X ∧ s.nx ∈ W ∧ s.nx ∉ X ∧ ∀ z : Sd Q, z.1 = q → R.Cl z → z ∉ X
/-- the closed sides in `X` at quads whose other direction is not in `W` -/
def xt (X W : Finset (Sd Q)) : Finset (Sd Q) := X.filter fun s => R.Cl s ∧ s.nx ∉ W

theorem mem_E {X : Finset (Sd Q)} {s : Sd Q} : s ∈ R.E X ↔ s ∈ X ∧ s ∈ R.ex := by simp [E]
theorem mem_Z {X : Finset (Sd Q)} {s : Sd Q} : s ∈ R.Z X ↔ s ∈ X ∧ R.Cl s := by simp [Z]
theorem mem_bd {X W : Finset (Sd Q)} {q : Q} : q ∈ R.bd X W ↔ ∃ s : Sd Q, s.1 = q ∧ s ∈ X ∧
    s.nx ∈ W ∧ s.nx ∉ X ∧ ∀ z : Sd Q, z.1 = q → R.Cl z → z ∉ X := by simp [bd]
theorem mem_xt {X W : Finset (Sd Q)} {s : Sd Q} :
    s ∈ R.xt X W ↔ s ∈ X ∧ R.Cl s ∧ s.nx ∉ W := by simp [xt]

set_option maxHeartbeats 1000000 in
/-- **The count of closed sides.** -/
theorem zb {X W : Finset (Sd Q)} (hX : OpS X) (hW : OpS W) (hXW : X ⊆ W)
    (hK : ∀ s ∈ X, s.1 ∈ R.B.K) :
    (cr X X).card + 2 * (cr X (W \ X)).card + 2 * (R.xt X W).card ≤
      2 * (R.Z X).card + 2 * (R.bd X W).card := by
  rw [card_sd (fun s => (s.2 = 0 ∨ s.2 = 1) ∧ s ∈ X ∧ s.nx ∈ X) (cr X X) (fun _ => mem_cr),
    card_sd (fun s => (s.2 = 0 ∨ s.2 = 1) ∧ s ∈ X ∧ s.nx ∈ W ∧ s.nx ∉ X) (cr X (W \ X))
      (fun _ => by rw [mem_cr, mem_sdiff]),
    card_sd (fun s => s ∈ X ∧ R.Cl s ∧ s.nx ∉ W) _ (fun _ => R.mem_xt),
    card_sd (fun s => s ∈ X ∧ R.Cl s) _ (fun _ => R.mem_Z),
    card_qd (fun q => q ∈ R.bd X W) _ (fun _ => Iff.rfl),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have a1 : ((q, 2) : Sd Q) ∈ X ↔ ((q, 0) : Sd Q) ∈ X := hX (q, 0)
  have a2 : ((q, 3) : Sd Q) ∈ X ↔ ((q, 1) : Sd Q) ∈ X := hX (q, 1)
  have a3 : ((q, 2) : Sd Q) ∈ W ↔ ((q, 0) : Sd Q) ∈ W := hW (q, 0)
  have a4 : ((q, 3) : Sd Q) ∈ W ↔ ((q, 1) : Sd Q) ∈ W := hW (q, 1)
  have n0 : Sd.nx ((q, 0) : Sd Q) = (q, 1) := rfl
  have n1 : Sd.nx ((q, 1) : Sd Q) = (q, 2) := rfl
  have n2 : Sd.nx ((q, 2) : Sd Q) = (q, 3) := rfl
  have n3 : Sd.nx ((q, 3) : Sd Q) = (q, 0) := rfl
  have c1 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
  have c2 : ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
  have c3 : ((0 : Fin 4) = 0 ∨ (0 : Fin 4) = 1) := by decide
  have c4 : ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 1) := by decide
  have hall : ∀ P : Sd Q → Prop, (∃ s : Sd Q, s.1 = q ∧ P s) →
      P (q, 0) ∨ P (q, 1) ∨ P (q, 2) ∨ P (q, 3) := by
    rintro P ⟨⟨q', i⟩, rfl, h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have h := quadZ (decide (((q, 0) : Sd Q) ∈ X)) (decide (((q, 1) : Sd Q) ∈ X))
    (decide (((q, 0) : Sd Q) ∈ W)) (decide (((q, 1) : Sd Q) ∈ W)) (decide (R.Cl (q, 0)))
    (decide (R.Cl (q, 1))) (decide (R.Cl (q, 2))) (decide (R.Cl (q, 3)))
    (@decide (q ∈ R.bd X W) (Classical.propDecidable _))
    (by simpa using @hXW _) (by simpa using @hXW _)
    (by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      intro h
      have hq : q ∈ R.B.K := by rcases h with h | h <;> exact hK _ h
      have := hall R.Cl (R.cs q hq)
      tauto)
    (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      refine R.mem_bd.2 ⟨(q, 0), rfl, h1, h2, h3, ?_⟩
      intro z hz hz1 hz2
      have := hall (fun z => R.Cl z ∧ z ∈ X) ⟨z, hz, hz1, hz2⟩
      simp only [a1, a2] at this
      tauto)
    (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      refine R.mem_bd.2 ⟨(q, 1), rfl, h1, a3.2 h2, fun h => h3 (a1.1 h), ?_⟩
      intro z hz hz1 hz2
      have := hall (fun z => R.Cl z ∧ z ∈ X) ⟨z, hz, hz1, hz2⟩
      simp only [a1, a2] at this
      tauto)
  simp only [n0, n1, n2, n3, a1, a2, a3, a4, c1, c2, true_or, or_true, false_and, true_and, bn,
    Bool.decide_and, decide_not, decide_false, Bool.toNat_false, add_zero]
  omega

/-- a set without bad quads -/
theorem bd_empty {X W : Finset (Sd Q)} (h : ∀ s ∈ X, s.nx ∈ W → s.nx ∉ X →
    ∃ z : Sd Q, z.1 = s.1 ∧ R.Cl z ∧ z ∈ X) : (R.bd X W).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨s, rfl, h1, h2, h3, h4⟩ := R.mem_bd.1 hq
  obtain ⟨z, h5, h6, h7⟩ := h s h1 h2 h3
  exact h4 z h5 h6 h7

/-! ## The levels -/

/-- level `i`: the region cut open at `a i` -/
def L (i : Fin 3) : Body Q := R.B.cut (R.a i)

theorem L_lk (i : Fin 3) (s : Sd Q) :
    (R.L i).lk s = if s = R.a i ∨ s = R.B.lk (R.a i) then s else R.B.lk s := rfl

theorem sat_L (i : Fin 3) {X : Finset (Sd Q)} (h : R.B.Sat X) : (R.L i).Sat X := by
  intro s hs
  refine ⟨(h s hs).1, (h s hs).2.1, ?_⟩
  rw [L_lk]; split_ifs
  · exact hs
  · exact (h s hs).2.2

theorem sat_of_L (i : Fin 3) {X : Finset (Sd Q)} (h : (R.L i).Sat X)
    (h1 : R.a i ∈ X ↔ R.B.lk (R.a i) ∈ X) : R.B.Sat X := by
  intro s hs
  refine ⟨(h s hs).1, (h s hs).2.1, ?_⟩
  by_cases h2 : s = R.a i ∨ s = R.B.lk (R.a i)
  · rcases h2 with rfl | rfl
    · exact h1.1 hs
    · rw [R.B.inv]; exact h1.2 hs
  · have := (h s hs).2.2
    rwa [L_lk, ite_eq_right h2] at this

/-- the ends at level `i` -/
theorem en_L (i : Fin 3) (X : Finset (Sd Q)) : ((R.L i).en X).card =
    (R.E X).card + (R.Z X).card + bn (R.a i ∈ X) + bn (R.B.lk (R.a i) ∈ X) := by
  have hne := R.la i
  have h1 : (R.L i).en X = (R.E X ∪ R.Z X) ∪ (X.filter fun s => s = R.a i ∨ s = R.B.lk (R.a i)) := by
    ext s
    unfold Body.en
    rw [mem_filter, mem_union, mem_union, R.mem_E, R.mem_Z, mem_filter, L_lk]
    unfold Cl
    by_cases h2 : s = R.a i ∨ s = R.B.lk (R.a i)
    · simp only [h2, ite_true, and_true]; tauto
    · simp only [h2, ite_false, and_false, or_false]
      have := R.hex s
      tauto
  have h2 : (X.filter fun s => s = R.a i ∨ s = R.B.lk (R.a i)).card =
      bn (R.a i ∈ X) + bn (R.B.lk (R.a i) ∈ X) := by
    have h3 : (X.filter fun s => s = R.a i ∨ s = R.B.lk (R.a i)) =
        ({R.a i, R.B.lk (R.a i)} : Finset (Sd Q)).filter fun s => s ∈ X := by
      ext s; simp only [mem_filter, mem_insert, mem_singleton]; tauto
    rw [h3, card_filter, Finset.sum_pair hne.symm, bn_ite, bn_ite]
  rw [h1, card_union_of_disjoint, card_union_of_disjoint, h2]
  · ring
  · rw [Finset.disjoint_left]
    intro s h3 h4
    exact (R.mem_Z.1 h4).2.2 (R.mem_E.1 h3).2
  · rw [Finset.disjoint_left]
    intro s h3 h4
    have h5 : R.B.lk s = s := by
      rcases mem_union.1 h3 with h3 | h3
      · exact (R.hex s (R.mem_E.1 h3).2).1
      · exact (R.mem_Z.1 h3).2.1
    rcases (mem_filter.1 h4).2 with rfl | rfl
    · exact hne h5
    · rw [R.B.inv] at h5; exact hne h5.symm

theorem bn_true {p : Prop} (h : p) : bn p = 1 := by simp [bn, h]
theorem bn_false {p : Prop} (h : ¬ p) : bn p = 0 := by simp [bn, h]
theorem bn_le (p : Prop) : bn p ≤ 1 := by unfold bn; exact Bool.toNat_le _

/-- **(SP)** for a set of sides that misses some `a i` -/
theorem sp (i : Fin 3) {X : Finset (Sd Q)} (hX : (R.L i).Sat X) (hne : X.Nonempty) :
    (cr X X).card + 2 ≤
      (R.E X).card + (R.Z X).card + bn (R.a i ∈ X) + bn (R.B.lk (R.a i) ∈ X) := by
  rw [← en_L]; exact (R.tree i).sp hX hne

theorem sp0 (i : Fin 3) {X : Finset (Sd Q)} (hX : R.B.Sat X) (hne : X.Nonempty) (h : R.a i ∉ X) :
    (cr X X).card + 2 ≤ (R.E X).card + (R.Z X).card := by
  have h1 := R.sp i (R.sat_L i hX) hne
  rw [bn_false h, bn_false (fun h2 => h (hX.lk_iff.1 h2))] at h1
  exact h1

theorem cr_split {X W : Finset (Sd Q)} (h : X ⊆ W) :
    (cr X W).card = (cr X X).card + (cr X (W \ X)).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext s; simp only [mem_cr, mem_union, mem_sdiff]
    have := @h s.nx; tauto
  · rw [Finset.disjoint_left]
    intro s h1 h2
    exact (mem_sdiff.1 (mem_cr.1 h2).2.2).2 (mem_cr.1 h1).2.2

end Ring
end RightAngle
