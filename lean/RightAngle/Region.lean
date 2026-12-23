module

public import RightAngle.Seven
public import RightAngle.Trees
public import RightAngle.Induct

/-! # Proposition 7 for a region of a complex

A rainbow colouring of the `QuadTree` that shows a piece `K` gives colours to the corners of the
quads of `K`; there are no breaks. (5.1): `Rt = +1` in the `QuadTree` means opposite signed pairs. -/

@[expose] public section

namespace RightAngle

set_option synthInstance.maxHeartbeats 400000 in
theorem pair_eq_sp : ∀ x y x' y' : Col, ({x', y'} : Finset Col) = {x, y} → sp x' y' = sp x y := by
  decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
theorem pair_compl_sp : ∀ x y x' y' : Col, x ≠ y → ({x', y'} : Finset Col) = {x, y}ᶜ →
    sp x' y' = neg (sp x y) := by decide +kernel
theorem neg_neg' : ∀ x : SP, neg (neg x) = x := by decide +kernel
theorem fin4_add : ∀ i : Fin 4, i + 1 + 1 = i + 2 ∧ i + 1 + 1 + 1 = i + 3 ∧ i + 0 = i ∧
    i + 3 + 1 = i ∧ i + 2 + 1 = i + 3 ∧ i + 2 + 2 = i := by decide
theorem fin4_all {p : Fin 4 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ k, p k := by
  intro k; fin_cases k <;> assumption
theorem even_iff_val : ∀ i : Fin 4, (i = 0 ∨ i = 2) ↔ ((i.val : ℕ) : ZMod 2) = 0 := by decide
theorem val_add_one : ∀ i : Fin 4, (((i + 1).val : ℕ) : ZMod 2) = ((i.val : ℕ) : ZMod 2) + 1 := by
  decide

end RightAngle

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

/-- a set of odd size is good -/
theorem goodS_of_odd {E : Type*} (g : E → SP) {B : Finset E} (h : Odd B.card) : GoodS g B := by
  left
  by_contra hc
  push Not at hc
  have h1 : B.card = ∑ a : Col, (B.filter fun p => (g p).1 = a).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have h2 : Even (∑ a : Col, (B.filter fun p => (g p).1 = a).card) :=
    Finset.even_sum _ fun a _ => hc a
  rw [← h1] at h2
  exact (Nat.not_even_iff_odd.2 h) h2

namespace QuadComplex
variable {Q : Type*} [Fintype Q] (S : QuadComplex Q)

/-- the signed pair of a side: the pair for an even side, its opposite for an odd one -/
def spS (f : Sd Q → Col × Col) (s : Sd Q) : SP :=
  if s.Even then sp (f s).1 (f s).2 else neg (sp (f s).1 (f s).2)

/-- `f` is a colouring of the piece `K`; straight quads have no breaks -/
structure Paints (K : Finset Q) (f : Sd Q → Col × Col) : Prop where
  ne : ∀ s : Sd Q, s.1 ∈ K → (f s).1 ≠ (f s).2
  hard : ∀ s t, S.HL s t → s.1 ∈ K → f t = ((f s).2, (f s).1)
  all : ∀ q ∈ K, ∀ x : Col, ∃ i, (f (q, i)).1 = x ∨ (f (q, i)).2 = x
  str : ∀ q ∈ K, S.Straight q → ∀ i, (f (q, i)).2 = (f (q, i + 1)).1

/-- the breaks in `K` -/
def brk (K : Finset Q) (f : Sd Q → Col × Col) : ℕ :=
  (univ.filter fun s : Sd Q => s.1 ∈ K ∧ (f s).2 ≠ (f s.nx).1).card

/-- `K` has a colouring with `c` breaks and the signed pairs `g` -/
def PP (K : Finset Q) (c : ℕ) (g : Sd Q → SP) : Prop :=
  ∃ f, S.Paints K f ∧ brk K f = c ∧ ∀ s : Sd Q, s.1 ∈ K → g s = spS f s

/-- the exits -/
def ex : Finset (Sd Q) := univ.filter fun s => S.lk s ≠ s

variable {S}

theorem spS_axis (f : Sd Q → Col × Col) (s : Sd Q) : (spS f s).1 = (f s).1 + (f s).2 := by
  unfold spS; split_ifs <;> rfl

/-! ## Links out of a set that is seen -/

theorem Look.out {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    (∀ x y, S.HL x y → x.1 ∈ K → y.1 ∈ K ∨ y = s) ∧ ∀ y, S.HL s y → y.1 ∈ K := by
  induction h with
  | wall s h =>
    exact ⟨fun x y _ hx => absurd hx (notMem_empty _), fun y hy => by
      have := hy.1; rw [h] at this; cases this⟩
  | exit s h =>
    exact ⟨fun x y _ hx => absurd hx (notMem_empty _), fun y hy => absurd hy.2 h⟩
  | quad s t h1 h2 _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    simp only [mem_insert, mem_union]
    constructor
    · intro x y hxy hx
      rcases hx with hx | hx | hx | hx
      · rcases side_cases t x hx with rfl | rfl | rfl | rfl
        · exact Or.inr (hxy.inj (HL.symm ⟨h1, h2⟩))
        · exact Or.inl (Or.inr (Or.inl (ih1.2 y hxy)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl (ih2.2 y hxy))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (ih3.2 y hxy))))
      · rcases ih1.1 x y hxy hx with h | rfl
        · tauto
        · exact Or.inl (Or.inl rfl)
      · rcases ih2.1 x y hxy hx with h | rfl
        · tauto
        · exact Or.inl (Or.inl rfl)
      · rcases ih3.1 x y hxy hx with h | rfl
        · tauto
        · exact Or.inl (Or.inl rfl)
    · intro y hy
      rw [← (show S.HL s t from ⟨h1, h2⟩).inj hy]; exact Or.inl rfl

/-! ## Colours of the corners -/

/-- `X q i` is the colour of corner `i` of `q`. Across a hard link the colours agree. -/
def Fit (S : QuadComplex Q) (X : Q → Fin 4 → Col) (K : Finset Q) : Prop :=
  ∀ x y : Sd Q, S.HL x y → x.1 ∈ K → y.1 ∈ K →
    X y.1 y.2 = X x.1 (x.2 + 1) ∧ X y.1 (y.2 + 1) = X x.1 x.2

/-- Put together the colours of a quad `q` and of the parts `P k` at its sides `i0 + k`. -/
theorem glueUp {q : Q} (i0 : Fin 4) (c : Fin 4 → Col) (hc : Function.Injective c)
    (P : Fin 4 → Finset Q) (X : Fin 4 → Q → Fin 4 → Col) (hq : ∀ k, q ∉ P k)
    (hd : ∀ k l, k ≠ l → Disjoint (P k) (P l))
    (inj : ∀ k, ∀ x ∈ P k, Function.Injective (X k x)) (fit : ∀ k, S.Fit (X k) (P k))
    (base : ∀ k t, S.HL (q, i0 + k) t → t.1 ∈ P k → X k t.1 t.2 = c (k + 1) ∧ X k t.1 (t.2 + 1) = c k)
    (cl : ∀ k x y, S.HL x y → x.1 ∈ P k → y.1 ∈ P k ∨ y = (q, i0 + k))
    (side : ∀ k y, S.HL (q, i0 + k) y → y.1 ∈ P k ∨ (y.1 ≠ q ∧ ∀ l, y.1 ∉ P l)) :
    ∃ Y : Q → Fin 4 → Col, (∀ k, Y q (i0 + k) = c k) ∧ (∀ k, ∀ x ∈ P k, Y x = X k x) ∧
      Function.Injective (Y q) ∧ (∀ k, ∀ x ∈ P k, Function.Injective (Y x)) ∧
      ∀ x y : Sd Q, S.HL x y → (x.1 = q ∨ ∃ k, x.1 ∈ P k) → (y.1 = q ∨ ∃ k, y.1 ∈ P k) →
        Y y.1 y.2 = Y x.1 (x.2 + 1) ∧ Y y.1 (y.2 + 1) = Y x.1 x.2 := by
  let Y : Q → Fin 4 → Col := fun x => if x = q then fun i => c (i - i0) else
    if h : ∃ k, x ∈ P k then X h.choose x else fun _ => 0
  have Yq : ∀ k, Y q (i0 + k) = c k := by intro k; simp [Y]
  have YP : ∀ k, ∀ x ∈ P k, Y x = X k x := by
    intro k x hx
    have h1 : x ≠ q := by rintro rfl; exact hq k hx
    have h2 : ∃ k, x ∈ P k := ⟨k, hx⟩
    have h3 : h2.choose = k := by
      by_contra h
      exact Finset.disjoint_left.1 (hd _ _ h) h2.choose_spec hx
    simp only [Y, h1, ite_false]
    rw [dite_eq_left h2, h3]
  have hk : ∀ i : Fin 4, ∃ k, i = i0 + k := fun i => ⟨i - i0, by abel⟩
  have Yi : Function.Injective (Y q) := by
    intro i j h
    obtain ⟨k, rfl⟩ := hk i
    obtain ⟨l, rfl⟩ := hk j
    rw [Yq, Yq] at h
    rw [hc h]
  refine ⟨Y, Yq, YP, Yi, fun k x hx => by rw [YP k x hx]; exact inj k x hx, ?_⟩
  have e1 : ∀ k, i0 + k + 1 = i0 + (k + 1) := fun k => add_assoc _ _ _
  have main : ∀ (k : Fin 4) (y : Sd Q), S.HL (q, i0 + k) y → y.1 ∈ P k →
      Y y.1 y.2 = Y q (i0 + k + 1) ∧ Y y.1 (y.2 + 1) = Y q (i0 + k) := by
    intro k y h hy
    rw [YP k _ hy, e1, Yq, Yq]
    exact base k y h hy
  rintro ⟨x, i⟩ ⟨y, j⟩ h hx hy
  simp only at hx hy ⊢
  rcases hx with rfl | ⟨k, hx⟩
  · obtain ⟨k, rfl⟩ := hk i
    rcases side k _ h with h1 | ⟨h1, h2⟩
    · exact main k _ h h1
    · rcases hy with hy | ⟨l, hy⟩
      · exact absurd hy h1
      · exact absurd hy (h2 l)
  · rcases cl k _ _ h hx with h1 | h1
    · rw [YP k _ hx, YP k _ h1]
      exact fit k _ _ h hx h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have h2 := main k _ h.symm hx
      exact ⟨h2.2.symm, h2.1.symm⟩

theorem vec_inj {u v x y : Col} (h : [u, v, x, y].Nodup) : Function.Injective ![u, v, x, y] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    | exact Ne.symm h1 | exact Ne.symm h2 | exact Ne.symm h3
    | exact Ne.symm h4 | exact Ne.symm h5 | exact Ne.symm h6

theorem nx2 (t : Sd Q) : t.nx.nx = (t.1, t.2 + 2) := by simp [Sd.nx, (fin4_add t.2).1]
theorem nx3 (t : Sd Q) : t.nx.nx.nx = (t.1, t.2 + 3) := by simp [Sd.nx, (fin4_add t.2).2.1]

theorem Look.paint {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    ∀ (u v : Col) (g : Sd Q → Finset Col), A.Rainbow u v g → ∃ X : Q → Fin 4 → Col,
      (∀ x ∈ K, Function.Injective (X x)) ∧ S.Fit X K ∧
      (∀ t, S.HL s t → X t.1 t.2 = u ∧ X t.1 (t.2 + 1) = v) ∧
      ∀ e ∈ A.exits, (e.1 ∈ K → g e = {X e.1 e.2, X e.1 (e.2 + 1)}) ∧ (K = ∅ → g e = {u, v}) := by
  induction h with
  | wall s h =>
    intro u v g _
    refine ⟨fun _ _ => 0, by simp, fun x y _ hx => absurd hx (notMem_empty _), fun t ht => ?_,
      by simp [Side.exits]⟩
    have := ht.1; rw [h] at this; cases this
  | exit s h =>
    intro u v g hg
    refine ⟨fun _ _ => 0, by simp, fun x y _ hx => absurd hx (notMem_empty _),
      fun t ht => absurd ht.2 h, ?_⟩
    intro e he
    simp only [Side.exits, List.mem_singleton] at he
    subst he
    exact ⟨fun h' => absurd h' (notMem_empty _), fun _ => hg⟩
  | @quad s t K1 K2 K3 A1 A2 A3 h1 h2 l1 l2 l3 n1 n2 n3 d1 d2 d3 hs ih1 ih2 ih3 =>
    intro u v g hg
    obtain ⟨x, y, hxy, r1, r2, r3⟩ := hg
    obtain ⟨X1, i1, f1, b1, e1⟩ := ih1 _ _ _ r1
    obtain ⟨X2, i2, f2, b2, e2⟩ := ih2 _ _ _ r2
    obtain ⟨X3, i3, f3, b3, e3⟩ := ih3 _ _ _ r3
    have o1 := l1.out
    have o2 := l2.out
    have o3 := l3.out
    rw [nx2] at l2 b2 o2
    rw [nx3] at l3 b3 o3
    have t0 : (t.1, t.2 + 0) = t := by simp
    have hns : s.1 ≠ t.1 ∧ s.1 ∉ K1 ∧ s.1 ∉ K2 ∧ s.1 ∉ K3 := by
      simp only [mem_insert, mem_union, not_or] at hs; exact hs
    have hst : S.HL s t := ⟨h1, h2⟩
    obtain ⟨Y, Yq, YP, Yi, Yj, Yf⟩ := glueUp (S := S) (q := t.1) t.2 ![u, v, x, y] (vec_inj hxy)
      ![∅, K1, K2, K3] ![X1, X1, X2, X3]
      (fin4_all (notMem_empty _) n1 n2 n3)
      (by
        intro k l hkl
        fin_cases k <;> fin_cases l <;>
          first
          | exact absurd rfl hkl
          | exact disjoint_empty_left _
          | exact disjoint_empty_right _
          | exact d1 | exact d2 | exact d3 | exact d1.symm | exact d2.symm | exact d3.symm)
      (fin4_all (fun x hx => absurd hx (notMem_empty _)) i1 i2 i3)
      (fin4_all (fun x y _ hx => absurd hx (notMem_empty _)) f1 f2 f3)
      (fin4_all (fun w _ hw => absurd hw (notMem_empty _)) (fun w hw _ => b1 w hw)
        (fun w hw _ => b2 w hw) (fun w hw _ => b3 w hw))
      (fin4_all (fun x y _ hx => absurd hx (notMem_empty _)) o1.1 o2.1 o3.1)
      (fin4_all (fun w hw => by
          rw [t0] at hw
          have : w = s := hw.inj hst.symm
          rw [this]
          exact Or.inr ⟨hns.1, fin4_all (notMem_empty _) hns.2.1 hns.2.2.1 hns.2.2.2⟩)
        (fun w hw => Or.inl (o1.2 w hw)) (fun w hw => Or.inl (o2.2 w hw))
        (fun w hw => Or.inl (o3.2 w hw)))
    have cov : ∀ z, z ∈ insert t.1 (K1 ∪ (K2 ∪ K3)) →
        z = t.1 ∨ ∃ k, z ∈ (![∅, K1, K2, K3] : Fin 4 → Finset Q) k := by
      intro z hz
      simp only [mem_insert, mem_union] at hz
      rcases hz with hz | hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr ⟨1, hz⟩
      · exact Or.inr ⟨2, hz⟩
      · exact Or.inr ⟨3, hz⟩
    have q0 : Y t.1 t.2 = u := by have := Yq 0; rw [(fin4_add t.2).2.2.1] at this; exact this
    have q1 : Y t.1 (t.2 + 1) = v := Yq 1
    have q2 : Y t.1 (t.2 + 2) = x := Yq 2
    have q3 : Y t.1 (t.2 + 3) = y := Yq 3
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fin4_add t.2
    refine ⟨Y, ?_, fun x y hxy hx hy => Yf x y hxy (cov _ hx) (cov _ hy), ?_, ?_⟩
    · intro z hz
      rcases cov z hz with rfl | ⟨k, hk⟩
      · exact Yi
      · exact Yj k z hk
    · intro w hw
      rw [← hst.inj hw]; exact ⟨q0, q1⟩
    · intro e he
      refine ⟨fun _ => ?_, fun h => absurd h (insert_nonempty _ _).ne_empty⟩
      simp only [Side.exits, List.mem_append] at he
      rcases he with he | he | he
      · rcases (l1.exit_mem e he).2 with ⟨rfl, h3⟩ | h3
        · rw [(e1 _ he).2 h3]
          show _ = ({Y t.1 (t.2 + 1), Y t.1 (t.2 + 1 + 1)} : Finset Col)
          rw [a1, q1, q2, Finset.pair_comm]
        · rw [(e1 _ he).1 h3, YP 1 _ h3]; rfl
      · rcases (l2.exit_mem e he).2 with ⟨rfl, h3⟩ | h3
        · rw [← nx2] at he ⊢
          rw [(e2 _ he).2 h3, nx2]
          show _ = ({Y t.1 (t.2 + 2), Y t.1 (t.2 + 2 + 1)} : Finset Col)
          rw [a5, q2, q3, Finset.pair_comm]
        · rw [(e2 _ he).1 h3, YP 2 _ h3]; rfl
      · rcases (l3.exit_mem e he).2 with ⟨rfl, h3⟩ | h3
        · rw [← nx3] at he ⊢
          rw [(e3 _ he).2 h3, nx3]
          show _ = ({Y t.1 (t.2 + 3), Y t.1 (t.2 + 3 + 1)} : Finset Col)
          rw [a4, q3, q0, Finset.pair_comm]
        · rw [(e3 _ he).1 h3, YP 3 _ h3]; rfl

/-- A rainbow colouring of the tree gives colours to the corners of the piece. -/
theorem Shows.paint {K : Finset Q} {T : QuadTree (Sd Q)} (h : S.Shows K T)
    {g : Sd Q → Finset Col} (hg : T.Rainbow g) : ∃ X : Q → Fin 4 → Col,
      (∀ x ∈ K, Function.Injective (X x)) ∧ S.Fit X K ∧
      ∀ e ∈ T.exits, g e = {X e.1 e.2, X e.1 (e.2 + 1)} := by
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, l0, l1, l2, l3, n0, n1, n2, n3, d12, d13, d23, d01,
    d02, d03, rfl, rfl⟩ := h
  obtain ⟨u, v, _, ⟨x, y, hxy, r1, r2, r3⟩, r0⟩ := hg
  obtain ⟨X0, i0, f0, b0, e0⟩ := l0.paint _ _ _ r0
  obtain ⟨X1, i1, f1, b1, e1⟩ := l1.paint _ _ _ r1
  obtain ⟨X2, i2, f2, b2, e2⟩ := l2.paint _ _ _ r2
  obtain ⟨X3, i3, f3, b3, e3⟩ := l3.paint _ _ _ r3
  obtain ⟨Y, Yq, YP, Yi, Yj, Yf⟩ := glueUp (S := S) (q := q0) 0 ![u, v, x, y] (vec_inj hxy)
    ![K0, K1, K2, K3] ![X0, X1, X2, X3]
    (fin4_all n0 n1 n2 n3)
    (by
      intro k l hkl
      fin_cases k <;> fin_cases l <;>
        first
        | exact absurd rfl hkl
        | exact d12 | exact d13 | exact d23 | exact d01 | exact d02 | exact d03
        | exact d12.symm | exact d13.symm | exact d23.symm | exact d01.symm | exact d02.symm
        | exact d03.symm)
    (fin4_all i0 i1 i2 i3) (fin4_all f0 f1 f2 f3)
    (fin4_all (fun w hw _ => b0 w hw) (fun w hw _ => b1 w hw)
      (fun w hw _ => b2 w hw) (fun w hw _ => b3 w hw))
    (fin4_all l0.out.1 l1.out.1 l2.out.1 l3.out.1)
    (fin4_all (fun w hw => Or.inl (l0.out.2 w hw)) (fun w hw => Or.inl (l1.out.2 w hw))
      (fun w hw => Or.inl (l2.out.2 w hw)) (fun w hw => Or.inl (l3.out.2 w hw)))
  have cov : ∀ z, z ∈ insert q0 (K0 ∪ (K1 ∪ (K2 ∪ K3))) →
      z = q0 ∨ ∃ k, z ∈ (![K0, K1, K2, K3] : Fin 4 → Finset Q) k := by
    intro z hz
    simp only [mem_insert, mem_union] at hz
    rcases hz with hz | hz | hz | hz | hz
    · exact Or.inl hz
    · exact Or.inr ⟨0, hz⟩
    · exact Or.inr ⟨1, hz⟩
    · exact Or.inr ⟨2, hz⟩
    · exact Or.inr ⟨3, hz⟩
  have q0' : Y q0 0 = u := Yq 0
  have q1 : Y q0 1 = v := Yq 1
  have q2 : Y q0 2 = x := Yq 2
  have q3 : Y q0 3 = y := Yq 3
  refine ⟨Y, ?_, fun x y hxy hx hy => Yf x y hxy (cov _ hx) (cov _ hy), ?_⟩
  · intro z hz
    rcases cov z hz with rfl | ⟨k, hk⟩
    · exact Yi
    · exact Yj k z hk
  · intro e he
    simp only [QuadTree.exits, Side.exits, List.mem_append] at he
    rcases he with (he | he | he) | he
    · rcases (l1.exit_mem e he).2 with ⟨rfl, h3⟩ | h3
      · rw [(e1 _ he).2 h3]
        show _ = ({Y q0 1, Y q0 2} : Finset Col)
        rw [q1, q2, Finset.pair_comm]
      · rw [(e1 _ he).1 h3, YP 1 _ h3]; rfl
    · rcases (l2.exit_mem e he).2 with ⟨rfl, h3⟩ | h3
      · rw [(e2 _ he).2 h3]
        show _ = ({Y q0 2, Y q0 3} : Finset Col)
        rw [q2, q3, Finset.pair_comm]
      · rw [(e2 _ he).1 h3, YP 2 _ h3]; rfl
    · rcases (l3.exit_mem e he).2 with ⟨rfl, h3⟩ | h3
      · rw [(e3 _ he).2 h3]
        show _ = ({Y q0 3, Y q0 0} : Finset Col)
        rw [q3, q0', Finset.pair_comm]
      · rw [(e3 _ he).1 h3, YP 3 _ h3]; rfl
    · rcases (l0.exit_mem e he).2 with ⟨rfl, h3⟩ | h3
      · rw [(e0 _ he).2 h3]
        show _ = ({Y q0 0, Y q0 1} : Finset Col)
        rw [q0', q1, Finset.pair_comm]
      · rw [(e0 _ he).1 h3, YP 0 _ h3]; rfl

/-! ## Even and odd sides along a way -/

def par (s : Sd Q) : ZMod 2 := ((s.2.val : ℕ) : ZMod 2)

theorem even_par (s : Sd Q) : s.Even ↔ par s = 0 := even_iff_val s.2
theorem par_nx (s : Sd Q) : par s.nx = par s + 1 := val_add_one s.2
theorem par_glue {s t : Sd Q} (h : S.glue s = some t) : par t = par s + 1 := by
  have h1 := S.parity s t h
  rw [even_par, even_par] at h1
  have : ∀ a b : ZMod 2, (a = 0 ↔ ¬ b = 0) → b = a + 1 := by decide
  exact this _ _ h1

theorem z2 : ∀ a b c : ZMod 2, a + 1 + 1 + b = a + b ∧ a + 1 + 1 + 1 + b = a + 1 + b ∧
    (a + b) + (a + 1 + c) = b + c + 1 ∧ (a + b) + (a + c) = b + c + 1 + 1 ∧
    (a + 1 + b) + (a + c) = b + c + 1 := by decide

/-- behind a side: the parity of an exit counts the quads passed straight -/
theorem Look.way {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    ∀ p n, A.Way p n → par p = par s + n := by
  induction h with
  | wall s h => intro p n h; cases h
  | exit s h => intro p n h; cases h; simp
  | quad s t h1 _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro p n h
    have e := par_glue h1
    cases h with
    | turn_a h => rw [ih1 _ _ h, par_nx, e]; exact (z2 _ _ 0).1
    | @straight _ _ _ _ m h =>
      rw [ih2 _ _ h, par_nx, par_nx, e, Nat.cast_add, Nat.cast_one]
      have : ∀ a b : ZMod 2, a + 1 + 1 + 1 + b = a + (b + 1) := by decide
      exact this _ _
    | turn_c h =>
      rw [ih3 _ _ h, par_nx, par_nx, par_nx, e]
      have : ∀ a b : ZMod 2, a + 1 + 1 + 1 + 1 + b = a + b := by decide
      exact this _ _

section Quad
variable {t : Sd Q} {K1 K2 K3 : Finset Q} {A1 A2 A3 : Side (Sd Q)} (l1 : S.Look K1 t.nx A1)
  (l2 : S.Look K2 t.nx.nx A2) (l3 : S.Look K3 t.nx.nx.nx A3)
include l1 l2 l3

theorem quad_way {p : Sd Q} {n : ℕ} (h : (Side.quad A1 A2 A3).Way p n) :
    par p = par t + 1 + n := by
  cases h with
  | turn_a h => rw [l1.way _ _ h]; simp only [par_nx, Nat.cast_add, Nat.cast_one]
  | @straight _ _ _ _ m h =>
    rw [l2.way _ _ h]; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b : ZMod 2, a + 1 + 1 + b = a + 1 + (b + 1) := by decide
    exact this _ _
  | turn_c h =>
    rw [l3.way _ _ h]; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b : ZMod 2, a + 1 + 1 + 1 + b = a + 1 + b := by decide
    exact this _ _

theorem quad_between (i1 : ∀ p q n, A1.Between p q n → par p + par q = n + 1)
    (i2 : ∀ p q n, A2.Between p q n → par p + par q = n + 1)
    (i3 : ∀ p q n, A3.Between p q n → par p + par q = n + 1) {p q : Sd Q} {n : ℕ}
    (h : (Side.quad A1 A2 A3).Between p q n) : par p + par q = n + 1 := by
  cases h with
  | in_a h => exact i1 _ _ _ h
  | in_b h => exact i2 _ _ _ h
  | in_c h => exact i3 _ _ _ h
  | ab h h' =>
    rw [l1.way _ _ h, l2.way _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + b + (a + 1 + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | ba h h' =>
    rw [l2.way _ _ h, l1.way _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + b + (a + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | bc h h' =>
    rw [l2.way _ _ h, l3.way _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + b + (a + 1 + 1 + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | cb h h' =>
    rw [l3.way _ _ h, l2.way _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + 1 + b + (a + 1 + 1 + c) = b + c + 1 := by decide
    exact this _ _ _
  | ac h h' =>
    rw [l1.way _ _ h, l3.way _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + b + (a + 1 + 1 + 1 + c) = b + c + 1 + 1 := by decide
    exact this _ _ _
  | ca h h' =>
    rw [l3.way _ _ h, l1.way _ _ h']; simp only [par_nx, Nat.cast_add, Nat.cast_one]
    have : ∀ a b c : ZMod 2, a + 1 + 1 + 1 + b + (a + 1 + c) = b + c + 1 + 1 := by decide
    exact this _ _ _

end Quad

theorem Look.between {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    ∀ p q n, A.Between p q n → par p + par q = n + 1 := by
  induction h with
  | wall s h => intro p q n h; cases h
  | exit s h => intro p q n h; cases h
  | quad s t _ _ l1 l2 l3 _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro p q n h
    exact quad_between l1 l2 l3 ih1 ih2 ih3 h

theorem Shows.between {K : Finset Q} {T : QuadTree (Sd Q)} (h : S.Shows K T) {p q : Sd Q} {n : ℕ}
    (hb : T.Between p q n) : par p + par q = n + 1 := by
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, l0, l1, l2, l3, _, _, _, _, _, _, _, _, _, _, _,
    rfl⟩ := h
  have hp : par ((q0, 0) : Sd Q) = 0 := by simp [par]
  cases hb with
  | in_one h => exact quad_between (t := (q0, 0)) l1 l2 l3 l1.between l2.between l3.between h
  | in_two h => exact l0.between _ _ _ h
  | across h h' =>
    rw [quad_way (t := (q0, 0)) l1 l2 l3 h, l0.way _ _ h', hp, Nat.cast_add]
    have : ∀ a b : ZMod 2, 0 + 1 + a + (0 + b) = a + b + 1 := by decide
    exact this _ _
  | back h h' =>
    rw [quad_way (t := (q0, 0)) l1 l2 l3 h', l0.way _ _ h, hp, Nat.cast_add]
    have : ∀ a b : ZMod 2, 0 + a + (0 + 1 + b) = a + b + 1 := by decide
    exact this _ _

/-! ## The number of four-ways -/

theorem isClosed_look {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    A.isClosed = if S.glue s = none then 1 else 0 := by
  cases h with
  | wall _ h => simp [h, Side.isClosed]
  | exit _ h =>
    have : S.glue s ≠ none := fun h' => h (lk_none h')
    simp [this, Side.isClosed]
  | quad _ t h => simp [h, Side.isClosed]

theorem fourWay_iff (t : Sd Q) : S.FourWay t.1 ↔ S.glue t ≠ none ∧ S.glue t.nx ≠ none ∧
    S.glue t.nx.nx ≠ none ∧ S.glue t.nx.nx.nx ≠ none := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4⟩ i
    rcases side_cases t (t.1, i) rfl with h | h | h | h <;> rw [h] <;> assumption

theorem quad_four {t : Sd Q} {K1 K2 K3 : Finset Q} {A1 A2 A3 : Side (Sd Q)}
    (l1 : S.Look K1 t.nx A1) (l2 : S.Look K2 t.nx.nx A2) (l3 : S.Look K3 t.nx.nx.nx A3)
    (n1 : t.1 ∉ K1) (n2 : t.1 ∉ K2) (n3 : t.1 ∉ K3) (d1 : Disjoint K1 K2) (d2 : Disjoint K1 K3)
    (d3 : Disjoint K2 K3) (h1 : A1.fourWays 0 = (K1.filter S.FourWay).card)
    (h2 : A2.fourWays 0 = (K2.filter S.FourWay).card)
    (h3 : A3.fourWays 0 = (K3.filter S.FourWay).card) :
    (Side.quad A1 A2 A3).fourWays (if S.glue t = none then 1 else 0) =
      ((insert t.1 (K1 ∪ (K2 ∪ K3))).filter S.FourWay).card := by
  have hn : t.1 ∉ (K1 ∪ (K2 ∪ K3)).filter S.FourWay := by
    simp only [mem_filter, mem_union]; tauto
  have hd : ((K1 ∪ (K2 ∪ K3)).filter S.FourWay).card = (K1.filter S.FourWay).card +
      ((K2.filter S.FourWay).card + (K3.filter S.FourWay).card) := by
    rw [filter_union, filter_union, card_union_of_disjoint, card_union_of_disjoint]
    · exact disjoint_filter_filter d3
    · rw [disjoint_union_right]
      exact ⟨disjoint_filter_filter d1, disjoint_filter_filter d2⟩
  simp only [Side.fourWays, h1, h2, h3, isClosed_look l1, isClosed_look l2, isClosed_look l3]
  rw [filter_insert]
  have h4 := fourWay_iff (S := S) t
  by_cases h5 : S.FourWay t.1
  · obtain ⟨a1, a2, a3, a4⟩ := h4.1 h5
    rw [ite_eq_left h5, card_insert_of_notMem hn, hd]
    simp only [a1, a2, a3, a4, ite_false]
    simp; omega
  · rw [ite_eq_right h5, hd]
    have h6 : ¬ ((if S.glue t = none then 1 else 0) + (if S.glue t.nx = none then 1 else 0) +
        (if S.glue t.nx.nx = none then 1 else 0) +
        (if S.glue t.nx.nx.nx = none then 1 else 0) = 0) := by
      intro h6
      apply h5
      rw [h4]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h] at h6
    rw [ite_eq_right h6, zero_add]

theorem Look.four {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    A.fourWays 0 = (K.filter S.FourWay).card := by
  induction h with
  | wall s h => simp [Side.fourWays]
  | exit s h => simp [Side.fourWays]
  | quad s t h1 _ l1 l2 l3 n1 n2 n3 d1 d2 d3 _ ih1 ih2 ih3 =>
    have h2 := quad_four l1 l2 l3 n1 n2 n3 d1 d2 d3 ih1 ih2 ih3
    have h3 : S.glue t ≠ none := by rw [S.symm _ _ h1]; exact Option.some_ne_none _
    rw [ite_eq_right h3] at h2
    exact h2

theorem Shows.four {K : Finset Q} {T : QuadTree (Sd Q)} (h : S.Shows K T) :
    T.fourWays = (K.filter S.FourWay).card := by
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, l0, l1, l2, l3, n0, n1, n2, n3, d12, d13, d23, d01,
    d02, d03, rfl, rfl⟩ := h
  have h1 := quad_four (t := (q0, 0)) l1 l2 l3 n1 n2 n3 d12 d13 d23 l1.four l2.four l3.four
  rw [← isClosed_look l0] at h1
  show (Side.quad A1 A2 A3).fourWays A0.isClosed + A0.fourWays 0 = _
  rw [h1, l0.four]
  have : insert q0 (K0 ∪ (K1 ∪ (K2 ∪ K3))) = insert q0 (K1 ∪ (K2 ∪ K3)) ∪ K0 := by
    ext x; simp only [mem_insert, mem_union]; tauto
  rw [this, filter_union, card_union_of_disjoint]
  refine disjoint_filter_filter ?_
  rw [disjoint_insert_left, disjoint_union_left, disjoint_union_left]
  exact ⟨n0, d01.symm, d02.symm, d03.symm⟩

end QuadComplex
end RightAngle
