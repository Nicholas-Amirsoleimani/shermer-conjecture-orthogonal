module

public import Rooms.Interface

/-!
# Balance (Lemma 2 of the text, for abstract complexes)

`r s` = 1 if the room has 270 degrees at the first end of the side `s`, 0 if it has 90 degrees.
`b s` = what lies beyond the side `s`, in units of 180 degrees.
From these numbers: in every region, (links inside) + (four-ways) <= (quads).
-/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset Classical

noncomputable section

set_option linter.unusedSectionVars false

namespace Rooms
variable {Q : Type} [Fintype Q] (S : QuadComplex Q)

/-- The partner of a glued side, the side itself otherwise. -/
def mt (s : Sd Q) : Sd Q := (S.glue s).getD s

variable {S}

theorem mt_some {s t : Sd Q} (h : S.glue s = some t) : mt S s = t := by simp [mt, h]
theorem mt_none {s : Sd Q} (h : S.glue s = none) : mt S s = s := by simp [mt, h]

theorem glue_mt {s : Sd Q} (h : S.glue s ≠ none) : S.glue s = some (mt S s) := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
  rw [mt_some ht, ht]

theorem mt_mt (s : Sd Q) : mt S (mt S s) = s := by
  by_cases h : S.glue s = none
  · rw [mt_none h, mt_none h]
  · exact mt_some (S.symm _ _ (glue_mt h))

theorem glued_mt {s : Sd Q} (h : S.glue s ≠ none) : S.glue (mt S s) ≠ none := by
  rw [S.symm _ _ (glue_mt h)]; simp

theorem glued_mt_iff {s : Sd Q} : S.glue (mt S s) ≠ none ↔ S.glue s ≠ none :=
  ⟨fun h => by have := glued_mt h; rwa [mt_mt] at this, glued_mt⟩

theorem even_mt {s : Sd Q} (h : S.glue s ≠ none) : s.Even ↔ ¬ (mt S s).Even :=
  S.parity _ _ (glue_mt h)

variable (S) in
/-- `mt` as a permutation. -/
def mtE : Equiv.Perm (Sd Q) := Function.Involutive.toPerm (mt S) mt_mt

theorem nx4 (s : Sd Q) : s.nx.nx.nx.nx = s := by
  rcases s with ⟨q, i⟩
  simp only [Sd.nx, Prod.mk.injEq, true_and]
  revert i; decide

/-- The side before. -/
def pv (s : Sd Q) : Sd Q := (s.1, s.2 + 3)

theorem pv_nx (s : Sd Q) : (pv s).nx = s := by
  rcases s with ⟨q, i⟩
  simp only [Sd.nx, pv, Prod.mk.injEq, true_and]
  revert i; decide

theorem nx_pv (s : Sd Q) : pv s.nx = s := by
  rcases s with ⟨q, i⟩
  simp only [Sd.nx, pv, Prod.mk.injEq, true_and]
  revert i; decide

/-- `nx` as a permutation. -/
def nxE : Equiv.Perm (Sd Q) := ⟨Sd.nx, pv, nx_pv, pv_nx⟩

/-- The numbers of Lemma 2. -/
structure Bal (S : QuadComplex Q) where
  r : Sd Q → ℕ
  b : Sd Q → ℕ
  r_le : ∀ s, r s ≤ 1
  sum : ∀ q, ∑ i, b (q, i) = ∑ i, r (q, i)
  link : ∀ s, S.glue s ≠ none → b s + b (mt S s) = 1 + r s + r s.nx
  pos : ∀ s, S.glue s ≠ none → 1 ≤ b s
  wall : ∀ s, S.glue s = none → b s = 0
  r_glue : ∀ s, S.glue s ≠ none → r s.nx = r (mt S s)
  turn : ∀ s, S.glue s = none → S.glue s.nx = none → r s.nx = 0

variable (S) in
/-- The side `s` of a quad of `Y` is a link to a quad of `Y`. -/
def Inn (Y : Finset Q) (s : Sd Q) : Prop := s.1 ∈ Y ∧ S.glue s ≠ none ∧ (mt S s).1 ∈ Y

theorem Inn.mt {Y : Finset Q} {s : Sd Q} (h : Inn S Y s) : Inn S Y (mt S s) :=
  ⟨h.2.2, glued_mt h.2.1, by rw [mt_mt]; exact h.1⟩

theorem inn_mt_iff {Y : Finset Q} {s : Sd Q} : Inn S Y (Rooms.mt S s) ↔ Inn S Y s :=
  ⟨fun h => by have := h.mt; rwa [mt_mt] at this, Inn.mt⟩

theorem sum_inn_mt {M : Type*} [AddCommMonoid M] (Y : Finset Q) (g : Sd Q → M) :
    ∑ s with Inn S Y s, g (mt S s) = ∑ s with Inn S Y s, g s := by
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (mtE S) (fun s => if Inn S Y s then g s else 0)]
  refine sum_congr rfl fun s _ => ?_
  change _ = if Inn S Y (mt S s) then g (mt S s) else 0
  simp only [inn_mt_iff]

theorem inner_eq (Y : Finset Q) : S.inner Y = (univ.filter fun s => Inn S Y s ∧ s.Even).card := by
  unfold QuadComplex.inner
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, t, h3, h4⟩
    exact ⟨⟨h2, by simp [h3], by rwa [mt_some h3]⟩, h1⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h4, h1, _, glue_mt h2, h3⟩

theorem card_inn (Y : Finset Q) : (univ.filter fun s => Inn S Y s).card = 2 * S.inner Y := by
  have h1 : (univ.filter fun s => Inn S Y s ∧ ¬ s.Even).card = S.inner Y := by
    rw [inner_eq, card_filter, card_filter,
      ← Equiv.sum_comp (mtE S) (fun s => if Inn S Y s ∧ ¬ s.Even then 1 else 0)]
    refine sum_congr rfl fun s _ => ?_
    change (if Inn S Y (mt S s) ∧ ¬ (mt S s).Even then 1 else 0) = _
    by_cases h : Inn S Y s
    · simp only [inn_mt_iff, h, true_and, even_mt h.2.1]
    · simp [inn_mt_iff, h]
  rw [two_mul]
  nth_rewrite 1 [inner_eq]
  rw [← h1, ← card_union_of_disjoint]
  · congr 1; ext s; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
  · rw [disjoint_filter]; tauto

variable (B : Bal S)

theorem Bal.sum_inn (Y : Finset Q) :
    ∑ s with Inn S Y s, B.b s = S.inner Y + ∑ s with Inn S Y s, B.r s := by
  have h1 : ∑ s with Inn S Y s, (B.b s + B.b (mt S s)) =
      ∑ s with Inn S Y s, (1 + B.r s + B.r (mt S s)) := by
    refine sum_congr rfl fun s hs => ?_
    replace hs : Inn S Y s := (mem_filter.1 hs).2
    rw [B.link s hs.2.1, B.r_glue s hs.2.1]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_inn_mt Y B.b, sum_inn_mt Y B.r,
    sum_const, card_inn, smul_eq_mul, mul_one] at h1
  omega

/-- Balance of a set of quads. -/
theorem Bal.star (Y : Finset Q) :
    S.inner Y + ∑ s with s.1 ∈ Y ∧ ¬ Inn S Y s, B.b s = ∑ s with s.1 ∈ Y ∧ ¬ Inn S Y s, B.r s := by
  have split : ∀ g : Sd Q → ℕ, ∑ s with s.1 ∈ Y, g s =
      ∑ s with Inn S Y s, g s + ∑ s with s.1 ∈ Y ∧ ¬ Inn S Y s, g s := by
    intro g
    rw [← sum_union]
    · congr 1; ext s; simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h; by_cases h' : Inn S Y s <;> tauto
      · rintro (h | h)
        · exact h.1
        · exact h.1
    · rw [disjoint_filter]; tauto
  have h : ∑ s with s.1 ∈ Y, B.b s = ∑ s with s.1 ∈ Y, B.r s := by
    rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : q ∈ Y
    · simpa [hq] using B.sum q
    · simp [hq]
  rw [split, split, B.sum_inn] at h
  omega

/-! ### Counting in a set of quads none of which is straight -/

theorem local_count {q : Q} (h : ¬ S.Straight q) :
    3 + (if S.FourWay q then 1 else 0) ≤ ∑ i : Fin 4, ((if S.glue (q, i) ≠ none then 1 else 0) +
      (if S.glue (q, i) = none ∧ S.glue (pv (q, i)) = none then 1 else 0)) := by
  have e0 : pv (q, (0 : Fin 4)) = (q, 3) := rfl
  have e1 : pv (q, (1 : Fin 4)) = (q, 0) := rfl
  have e2 : pv (q, (2 : Fin 4)) = (q, 1) := rfl
  have e3 : pv (q, (3 : Fin 4)) = (q, 2) := rfl
  have h0 : ¬ (S.glue (q, 0) ≠ none ∧ S.glue (q, 1) = none ∧ S.glue (q, 2) ≠ none ∧
      S.glue (q, 3) = none) := fun ⟨a, b, c, d⟩ => h ⟨0, a, b, c, d⟩
  have h1 : ¬ (S.glue (q, 1) ≠ none ∧ S.glue (q, 2) = none ∧ S.glue (q, 3) ≠ none ∧
      S.glue (q, 0) = none) := fun ⟨a, b, c, d⟩ => h ⟨1, a, b, c, d⟩
  have h4 : S.FourWay q ↔ S.glue (q, 0) ≠ none ∧ S.glue (q, 1) ≠ none ∧ S.glue (q, 2) ≠ none ∧
      S.glue (q, 3) ≠ none := by
    constructor
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨a, b, c, d⟩ i
      fin_cases i
      · exact a
      · exact b
      · exact c
      · exact d
  rw [Fin.sum_univ_four, e0, e1, e2, e3, h4]
  by_cases g0 : S.glue (q, 0) = none <;> by_cases g1 : S.glue (q, 1) = none <;>
    by_cases g2 : S.glue (q, 2) = none <;> by_cases g3 : S.glue (q, 3) = none <;>
    simp [g0, g1, g2, g3] at h0 h1 ⊢

/-- (Links inside) + (four-ways) <= (quads); and what follows if there is equality. -/
theorem Bal.count {Y : Finset Q} (hY : ∀ q ∈ Y, ¬ S.Straight q) :
    S.inner Y + (Y.filter S.FourWay).card ≤ Y.card ∧ (S.inner Y = Y.card →
      ∀ s : Sd Q, s.1 ∈ Y → ¬ Inn S Y s →
        (S.glue s ≠ none → B.b s = 1) ∧
        (B.r s = 0 → S.glue s = none ∧ S.glue (pv s) = none)) := by
  let U : Finset (Sd Q) := univ.filter fun s => s.1 ∈ Y
  let D : Finset (Sd Q) := univ.filter fun s => s.1 ∈ Y ∧ ¬ Inn S Y s
  let g : Sd Q → ℕ := fun s => (if S.glue s ≠ none then 1 else 0) +
      (if S.glue s = none ∧ S.glue (pv s) = none then 1 else 0)
  have split : ∀ g : Sd Q → ℕ, ∑ s ∈ U, g s = ∑ s with Inn S Y s, g s + ∑ s ∈ D, g s := by
    intro g
    rw [← sum_union]
    · congr 1; ext s; simp only [U, D, mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h; by_cases h' : Inn S Y s <;> tauto
      · rintro (h | h)
        · exact h.1
        · exact h.1
    · rw [disjoint_filter]; tauto
  have overq : ∀ g : Sd Q → ℕ, ∑ s ∈ U, g s = ∑ q ∈ Y, ∑ i, g (q, i) := by
    intro g
    have : U = Y ×ˢ univ := by ext ⟨q, i⟩; simp [U]
    rw [this, sum_product]
  have cU : ∑ s ∈ U, 1 = 4 * Y.card := by
    rw [overq]; simp [mul_comm]
  have cI : ∑ s with Inn S Y s, 1 = 2 * S.inner Y := by
    rw [← card_inn, card_eq_sum_ones]
  have hgI : ∑ s with Inn S Y s, g s = 2 * S.inner Y := by
    rw [← cI]
    refine sum_congr rfl fun s hs => ?_
    replace hs : Inn S Y s := (mem_filter.1 hs).2
    simp [g, hs.2.1]
  have hloc : 3 * Y.card + (Y.filter S.FourWay).card ≤ ∑ s ∈ U, g s := by
    rw [overq, card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun q hq => local_count (hY q hq)
  have hpt : ∀ s ∈ D, g s ≤ B.b s + (1 - B.r s) := by
    intro s hs
    by_cases h1 : S.glue s = none
    · by_cases h2 : S.glue (pv s) = none
      · have := B.turn (pv s) h2 (by rwa [pv_nx])
        rw [pv_nx] at this
        simp [g, h1, h2, this]
      · simp [g, h1, h2]
    · have := B.pos s h1
      simp only [g, h1, ne_eq, not_false_eq_true, ite_true, false_and, ite_false]
      omega
  have hsum := sum_le_sum hpt
  have hstar := B.star Y
  change S.inner Y + ∑ s ∈ D, B.b s = ∑ s ∈ D, B.r s at hstar
  have hone : ∑ s ∈ D, (1 - B.r s) + ∑ s ∈ D, B.r s = ∑ s ∈ D, 1 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have := B.r_le s; omega
  have h4 := split fun _ => 1
  have h5 := split g
  rw [cU, cI] at h4
  rw [hgI] at h5
  have hsum' : ∑ s ∈ D, g s ≤ ∑ s ∈ D, B.b s + ∑ s ∈ D, (1 - B.r s) := by
    rw [← sum_add_distrib]; exact hsum
  refine ⟨by omega, fun heq => ?_⟩
  have hall : ∑ s ∈ D, g s = ∑ s ∈ D, (B.b s + (1 - B.r s)) := by
    have := sum_add_distrib (s := D) (f := B.b) (g := fun s => 1 - B.r s)
    omega
  have hpt' := (sum_eq_sum_iff_of_le hpt).1 hall
  intro s hs1 hs2
  have := hpt' s (by simp [D, hs1, hs2])
  have hr := B.r_le s
  constructor
  · intro h1
    have hb := B.pos s h1
    simp only [g, h1, ne_eq, not_false_eq_true, ite_true, false_and, ite_false] at this
    omega
  · intro h1
    rw [h1] at this
    by_cases h2 : S.glue s = none
    · refine ⟨h2, ?_⟩
      by_contra h3
      simp [g, h2, h3] at this
    · have hb := B.pos s h2
      simp only [g, h2, ne_eq, not_false_eq_true, ite_true, false_and, ite_false] at this
      omega

/-! ### Regions are connected -/

variable (S) in
/-- `Y` hangs together by links between its quads. -/
def Hang (Y : Finset Q) : Prop :=
  ∀ Z ⊆ Y, Z.Nonempty → Z ≠ Y → ∃ s, Inn S Y s ∧ s.1 ∈ Z ∧ (mt S s).1 ∉ Z

theorem Inn.mono {Y Z : Finset Q} (h : Z ⊆ Y) {s : Sd Q} (hs : Inn S Z s) : Inn S Y s :=
  ⟨h hs.1, hs.2.1, h hs.2.2⟩

theorem inner_insert {Z : Finset Q} {s : Sd Q} (hg : S.glue s ≠ none) (h1 : s.1 ∈ Z)
    (h2 : (mt S s).1 ∉ Z) : S.inner Z + 1 ≤ S.inner (insert (mt S s).1 Z) := by
  have key : ∀ t : Sd Q, t.Even → Inn S (insert (mt S s).1 Z) t → ¬ Inn S Z t →
      S.inner Z + 1 ≤ S.inner (insert (mt S s).1 Z) := by
    intro t ht h3 h4
    rw [inner_eq, inner_eq, ← card_insert_of_notMem (a := t)]
    · refine card_le_card fun u hu => ?_
      rcases mem_insert.1 hu with rfl | hu
      · simp [ht, h3]
      · simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact ⟨hu.1.mono (subset_insert _ _), hu.2⟩
    · simp [h4]
  have hs : Inn S (insert (mt S s).1 Z) s := ⟨mem_insert_of_mem h1, hg, mem_insert_self _ _⟩
  have hs' : ¬ Inn S Z s := fun h => h2 h.2.2
  by_cases he : s.Even
  · exact key s he hs hs'
  · refine key (mt S s) ?_ hs.mt fun h => hs' (inn_mt_iff.1 h)
    by_contra h; exact he ((even_mt hg).2 h)

theorem Hang.card_le {Y : Finset Q} (h : Hang S Y) (hne : Y.Nonempty) :
    Y.card ≤ S.inner Y + 1 := by
  have key : ∀ n, 1 ≤ n → n ≤ Y.card → ∃ Z ⊆ Y, Z.card = n ∧ n ≤ S.inner Z + 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨q, hq⟩ := hne
      exact ⟨{q}, by simpa using hq, by simp, by omega⟩
    | succ n hn ih =>
      intro hle
      obtain ⟨Z, hZ, hc, hi⟩ := ih (by omega)
      have hZn : Z.Nonempty := card_pos.1 (by omega)
      obtain ⟨s, hs, h1, h2⟩ := h Z hZ hZn (by rintro rfl; omega)
      refine ⟨insert (mt S s).1 Z, insert_subset hs.2.2 hZ, by rw [card_insert_of_notMem h2, hc], ?_⟩
      have := inner_insert hs.2.1 h1 h2
      omega
  obtain ⟨Z, hZ, hc, hi⟩ := key Y.card (card_pos.2 hne) le_rfl
  rwa [eq_of_subset_of_card_le hZ hc.ge] at hi

theorem region_hang (q : Q) : Hang S (S.region q) := by
  intro Z hZ hne hZY
  by_contra hcon
  push Not at hcon
  -- `Z` is closed under links of the region, in both directions
  have hmem : ∀ x, x ∈ S.region q ↔ Relation.ReflTransGen S.RegAdj q x := fun x => by
    simp [QuadComplex.region]
  have hsymm : ∀ x y, S.RegAdj x y → S.RegAdj y x := by
    rintro x y ⟨⟨s, t, h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨t, s, S.symm _ _ h1, h3, h2⟩, h5, h4⟩
  have hstep : ∀ x y, S.RegAdj x y → x ∈ Z → y ∈ Z := by
    rintro x y hxy hx
    have hy : y ∈ S.region q := (hmem y).2 (((hmem x).1 (hZ hx)).tail hxy)
    obtain ⟨⟨s, t, h1, h2, h3⟩, h4, h5⟩ := hxy
    subst h2 h3
    have : mt S s = t := mt_some h1
    rw [← this]
    refine hcon s ⟨hZ hx, by simp [h1], ?_⟩ hx
    rw [this]; exact hy
  obtain ⟨x, hx⟩ := hne
  have hqZ : q ∈ Z := by
    have : ∀ y, Relation.ReflTransGen S.RegAdj q y → y ∈ Z → q ∈ Z := by
      intro y hy
      induction hy with
      | refl => exact id
      | tail _ h ih => exact fun h' => ih (hstep _ _ (hsymm _ _ h) h')
    exact this x ((hmem x).1 (hZ hx)) hx
  apply hZY
  refine Subset.antisymm hZ fun y hy => ?_
  have hy := (hmem y).1 hy
  induction hy with
  | refl => exact hqZ
  | tail _ h ih => exact hstep _ _ h (ih ((hmem _).2 ‹_›))

theorem region_not_straight {q : Q} (hq : ¬ S.Straight q) : ∀ x ∈ S.region q, ¬ S.Straight x := by
  intro x hx
  have hx : Relation.ReflTransGen S.RegAdj q x := by simpa [QuadComplex.region] using hx
  cases hx with
  | refl => exact hq
  | tail _ h => exact h.2.2

theorem region_nonempty (q : Q) : (S.region q).Nonempty :=
  ⟨q, by simp [QuadComplex.region, Relation.ReflTransGen.refl]⟩

include B in
/-- Every region is of kind (T), or it has exactly one cycle. -/
theorem Bal.region {q : Q} (hq : ¬ S.Straight q) :
    S.KindT (S.region q) ∨ S.inner (S.region q) = (S.region q).card := by
  have h1 := (B.count (region_not_straight hq)).1
  have h2 := (region_hang (S := S) q).card_le (region_nonempty q)
  rcases Nat.lt_or_ge (S.inner (S.region q)) (S.region q).card with h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (by omega)

end Rooms
