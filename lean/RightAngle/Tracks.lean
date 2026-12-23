module

public import RightAngle.Complex
public import RightAngle.Trees

/-! # Tracks as classes of sides, and the basic count (SP)

`Body`: a finite set `K` of quads with some of their sides linked in pairs (`lk s = s`: no link).
A track is a class of sides under "opposite side" and "over the link". In a tree every
nonempty saturated set `X` of sides has at least (crossings inside, counted twice) + 2 ends. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle

/-! ## Connected sets have enough links -/

section Grow
variable {N E : Type*} [Fintype E] (nd : E → N) (lk : E → E)

/-- the linked sides inside `Z` -/
def LL (Z : Finset N) : Finset E := univ.filter fun p => lk p ≠ p ∧ nd p ∈ Z ∧ nd (lk p) ∈ Z

/-- `A` is connected -/
def Cn (A : Finset N) : Prop := ∀ Z ⊆ A, Z.Nonempty → Z ≠ A →
  ∃ p, nd p ∈ Z ∧ nd (lk p) ∈ A ∧ nd (lk p) ∉ Z

variable {nd lk}

theorem mem_LL {Z : Finset N} {p : E} : p ∈ LL nd lk Z ↔ lk p ≠ p ∧ nd p ∈ Z ∧ nd (lk p) ∈ Z := by
  simp [LL]

theorem LL_insert (inv : ∀ p, lk (lk p) = p) {Z : Finset N} {p : E} (h : nd p ∈ Z)
    (h' : nd (lk p) ∉ Z) :
    (LL nd lk Z).card + 2 ≤ (LL nd lk (insert (nd (lk p)) Z)).card := by
  have hne : lk p ≠ p := fun h1 => h' (h1.symm ▸ h)
  have h1 : p ∉ LL nd lk Z := fun h2 => h' (mem_filter.1 h2).2.2.2
  have h2 : lk p ∉ LL nd lk Z := fun h2 => h' (mem_filter.1 h2).2.2.1
  have h3 : p ∉ insert (lk p) (LL nd lk Z) := by
    rw [mem_insert]; rintro (h4 | h4)
    · exact hne h4.symm
    · exact h1 h4
  have h4 := card_insert_of_notMem h2
  have h5 := card_insert_of_notMem h3
  have h6 : (LL nd lk Z).card + 2 = (insert p (insert (lk p) (LL nd lk Z))).card := by omega
  rw [h6]
  refine card_le_card ?_
  intro x hx
  rw [mem_insert, mem_insert] at hx
  unfold LL
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  rcases hx with rfl | rfl | hx
  · exact ⟨hne, Or.inr h, Or.inl rfl⟩
  · rw [inv]; exact ⟨hne.symm, Or.inl rfl, Or.inr h⟩
  · obtain ⟨h5, h6, h7⟩ := (mem_filter.1 hx).2
    exact ⟨h5, Or.inr h6, Or.inr h7⟩

theorem Cn.grow (inv : ∀ p, lk (lk p) = p) {A : Finset N} (hA : Cn nd lk A) :
    ∀ (n : ℕ) (Z : Finset N), Z ⊆ A → Z.Nonempty →
    Z.card + n = A.card → (LL nd lk Z).card + 2 * n ≤ (LL nd lk A).card := by
  intro n
  induction n with
  | zero =>
    intro Z hZ _ hc
    rw [eq_of_subset_of_card_le hZ (by omega)]; omega
  | succ n ih =>
    intro Z hZ hne hc
    obtain ⟨p, h2, h3, h4⟩ := hA Z hZ hne (by rintro rfl; omega)
    have h5 := ih (insert (nd (lk p)) Z) (insert_subset h3 hZ) (insert_nonempty _ _) (by
      rw [card_insert_of_notMem h4]; omega)
    have h6 := LL_insert inv h2 h4
    omega

theorem Cn.le (inv : ∀ p, lk (lk p) = p) {A : Finset N} (hA : Cn nd lk A) (hne : A.Nonempty) :
    2 * A.card ≤ (LL nd lk A).card + 2 := by
  obtain ⟨x, hx⟩ := hne
  have hc := card_pos.2 ⟨x, hx⟩
  have := hA.grow inv (A.card - 1) {x} (singleton_subset_iff.2 hx) (singleton_nonempty _) (by
    rw [card_singleton]; omega)
  omega

theorem Cn.sparse (inv : ∀ p, lk (lk p) = p) {A : Finset N} (hA : Cn nd lk A)
    (h : (LL nd lk A).card + 2 ≤ 2 * A.card) :
    ∀ Z ⊆ A, Z.Nonempty → (LL nd lk Z).card + 2 ≤ 2 * Z.card := by
  intro Z hZ hne
  have h1 := card_le_card hZ
  have := hA.grow inv (A.card - Z.card) Z hZ hne (by omega)
  omega

end Grow

/-! ## Bodies -/

/-- the opposite side -/
def op {Q : Type*} (s : Sd Q) : Sd Q := (s.1, s.2 + 2)

theorem op_op {Q : Type*} (s : Sd Q) : op (op s) = s := by
  have : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  exact Prod.ext rfl (this _)
theorem op_ne {Q : Type*} (s : Sd Q) : op s ≠ s := by
  have : ∀ i : Fin 4, i + 2 ≠ i := by decide
  exact fun h => this s.2 (congrArg Prod.snd h)
theorem op_nx {Q : Type*} (s : Sd Q) : op s.nx = (op s).nx := by
  have : ∀ i : Fin 4, i + 1 + 2 = i + 2 + 1 := by decide
  exact Prod.ext rfl (this _)
theorem nx_nx {Q : Type*} (s : Sd Q) : s.nx.nx = op s := by
  have : ∀ i : Fin 4, i + 1 + 1 = i + 2 := by decide
  exact Prod.ext rfl (this _)

/-- crossings of directions in `X` with directions in `W` -/
def cr {Q : Type*} [Fintype Q] (X W : Finset (Sd Q)) : Finset (Sd Q) :=
  univ.filter fun s => (s.2 = 0 ∨ s.2 = 1) ∧ s ∈ X ∧ s.nx ∈ W

theorem mem_cr {Q : Type*} [Fintype Q] {X W : Finset (Sd Q)} {s : Sd Q} :
    s ∈ cr X W ↔ (s.2 = 0 ∨ s.2 = 1) ∧ s ∈ X ∧ s.nx ∈ W := by simp [cr]

structure Body (Q : Type*) where
  K : Finset Q
  lk : Sd Q → Sd Q
  inv : ∀ s, lk (lk s) = s
  mem : ∀ s, lk s ≠ s → s.1 ∈ K

namespace Body
variable {Q : Type*} [Fintype Q] (B : Body Q)

theorem lk_K {s : Sd Q} (h : s.1 ∈ B.K) : (B.lk s).1 ∈ B.K := by
  by_cases h1 : B.lk s = s
  · rw [h1]; exact h
  · refine B.mem _ ?_; rw [B.inv]; exact fun h2 => h1 h2.symm

/-- closed under "opposite" and links -/
def Sat (X : Finset (Sd Q)) : Prop := ∀ s ∈ X, s.1 ∈ B.K ∧ op s ∈ X ∧ B.lk s ∈ X

/-- the body is a tree: every part has fewer links than quads -/
def Tree : Prop := ∀ Y ⊆ B.K, Y.Nonempty → (LL Prod.fst B.lk Y).card + 2 ≤ 2 * Y.card

/-- the ends in `X` -/
def en (X : Finset (Sd Q)) : Finset (Sd Q) := X.filter fun s => B.lk s = s

variable {B}

theorem Sat.op_iff {X : Finset (Sd Q)} (h : B.Sat X) {s : Sd Q} : op s ∈ X ↔ s ∈ X :=
  ⟨fun h1 => by rw [← op_op s]; exact (h _ h1).2.1, fun h1 => (h _ h1).2.1⟩
theorem Sat.lk_iff {X : Finset (Sd Q)} (h : B.Sat X) {s : Sd Q} : B.lk s ∈ X ↔ s ∈ X :=
  ⟨fun h1 => by rw [← B.inv s]; exact (h _ h1).2.2, fun h1 => (h _ h1).2.2⟩

theorem Sat.union {X Y : Finset (Sd Q)} (h : B.Sat X) (h' : B.Sat Y) : B.Sat (X ∪ Y) := by
  intro s hs
  rcases mem_union.1 hs with h1 | h1
  · exact ⟨(h s h1).1, mem_union_left _ (h s h1).2.1, mem_union_left _ (h s h1).2.2⟩
  · exact ⟨(h' s h1).1, mem_union_right _ (h' s h1).2.1, mem_union_right _ (h' s h1).2.2⟩
theorem Sat.sdiff {X Y : Finset (Sd Q)} (h : B.Sat X) (h' : B.Sat Y) : B.Sat (X \ Y) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
  exact ⟨(h s h1).1, mem_sdiff.2 ⟨(h s h1).2.1, fun h3 => h2 (h'.op_iff.1 h3)⟩,
    mem_sdiff.2 ⟨(h s h1).2.2, fun h3 => h2 (h'.lk_iff.1 h3)⟩⟩
theorem Sat.inter {X Y : Finset (Sd Q)} (h : B.Sat X) (h' : B.Sat Y) : B.Sat (X ∩ Y) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_inter.1 hs
  exact ⟨(h s h1).1, mem_inter.2 ⟨(h s h1).2.1, (h' s h2).2.1⟩,
    mem_inter.2 ⟨(h s h1).2.2, (h' s h2).2.2⟩⟩

theorem sum4 (f : Fin 4 → ℕ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

/-- **(SP)** -/
theorem Tree.sp (hB : B.Tree) {X : Finset (Sd Q)} (hX : B.Sat X) (hne : X.Nonempty) :
    (cr X X).card + 2 ≤ (B.en X).card := by
  set Y := X.image Prod.fst with hY
  have h1 := hB Y (by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hq
    exact (hX s hs).1) (hne.image _)
  have h2 : (X.filter fun s => ¬ B.lk s = s).card ≤ (LL Prod.fst B.lk Y).card := by
    refine card_le_card fun s hs => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 hs
    exact mem_LL.2 ⟨h4, mem_image_of_mem _ h3, mem_image_of_mem _ (hX s h3).2.2⟩
  have h3 := card_filter_add_card_filter_not (s := X) (fun s => B.lk s = s)
  have h4 : X.card = 2 * Y.card + (cr X X).card := by
    have e1 : X.card = ∑ q : Q, ∑ i : Fin 4, if (q, i) ∈ X then 1 else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun q i => if (q, i) ∈ X then 1 else 0), ← card_filter]
      congr 1; ext s; simp
    have e2 : (cr X X).card = ∑ q : Q, ∑ i : Fin 4,
        if ((i = 0 ∨ i = 1) ∧ (q, i) ∈ X ∧ (q, i + 1) ∈ X) then 1 else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun q i =>
        if ((i = 0 ∨ i = 1) ∧ (q, i) ∈ X ∧ (q, i + 1) ∈ X) then 1 else 0), ← card_filter]
      rfl
    have e3 : Y.card = ∑ q : Q, if q ∈ Y then 1 else 0 := by
      rw [← card_filter]; congr 1; ext s; simp
    rw [e1, e2, e3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [sum4, sum4]
    have a1 : ((q, 2) : Sd Q) ∈ X ↔ ((q, 0) : Sd Q) ∈ X := hX.op_iff (s := (q, 0))
    have a2 : ((q, 3) : Sd Q) ∈ X ↔ ((q, 1) : Sd Q) ∈ X := hX.op_iff (s := (q, 1))
    have a3 : q ∈ Y ↔ ((q, 0) : Sd Q) ∈ X ∨ ((q, 1) : Sd Q) ∈ X := by
      constructor
      · intro hq
        obtain ⟨⟨q', i⟩, hs, rfl⟩ := mem_image.1 hq
        fin_cases i
        · exact Or.inl hs
        · exact Or.inr hs
        · exact Or.inl (a1.1 hs)
        · exact Or.inr (a2.1 hs)
      · rintro (h | h) <;> exact mem_image_of_mem _ h
    have b1 : (0 : Fin 4) + 1 = 1 := rfl
    have b2 : (1 : Fin 4) + 1 = 2 := rfl
    have b3 : (2 : Fin 4) + 1 = 3 := rfl
    have b4 : (3 : Fin 4) + 1 = 0 := rfl
    have c1 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
    have c2 : ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
    simp only [b1, b2, b3, b4, c1, c2, a1, a2, a3, false_and, ite_false, true_or, or_true, true_and]
    by_cases d1 : ((q, 0) : Sd Q) ∈ X <;> by_cases d2 : ((q, 1) : Sd Q) ∈ X <;> simp [d1, d2]
  unfold en
  omega

/-! ## Tracks -/

variable (B)

/-- the track of a side -/
def tk (s : Sd Q) : Finset (Sd Q) :=
  univ.filter fun t => Relation.ReflTransGen (fun x y => y = op x ∨ y = B.lk x) s t

variable {B}

theorem mem_tk {s t : Sd Q} :
    t ∈ B.tk s ↔ Relation.ReflTransGen (fun x y => y = op x ∨ y = B.lk x) s t := by simp [tk]

theorem self_tk (s : Sd Q) : s ∈ B.tk s := mem_tk.2 .refl

theorem step_symm (x y : Sd Q) (h : y = op x ∨ y = B.lk x) : x = op y ∨ x = B.lk y := by
  rcases h with rfl | rfl
  · exact Or.inl (op_op _).symm
  · exact Or.inr (B.inv _).symm

theorem tk_eq {s t : Sd Q} (h : t ∈ B.tk s) : B.tk t = B.tk s := by
  have h1 := mem_tk.1 h
  have h2 := QuadComplex.rtg_symm (step_symm (B := B)) h1
  ext x
  rw [mem_tk, mem_tk]
  exact ⟨h1.trans, h2.trans⟩

theorem tk_op (s : Sd Q) : B.tk (op s) = B.tk s := tk_eq (mem_tk.2 (.single (Or.inl rfl)))
theorem tk_lk (s : Sd Q) : B.tk (B.lk s) = B.tk s := tk_eq (mem_tk.2 (.single (Or.inr rfl)))

theorem Sat.tk_sub {X : Finset (Sd Q)} (hX : B.Sat X) {s : Sd Q} (hs : s ∈ X) : B.tk s ⊆ X := by
  intro t ht
  have h := mem_tk.1 ht
  induction h with
  | refl => exact hs
  | tail _ h2 ih =>
    rename_i b c h1
    have hb := ih (mem_tk.2 h1)
    rcases h2 with rfl | rfl
    · exact (hX _ hb).2.1
    · exact (hX _ hb).2.2

theorem Sat.tk_mem {X : Finset (Sd Q)} (hX : B.Sat X) {s t : Sd Q} (hs : s ∈ X)
    (h : B.tk t = B.tk s) : t ∈ X := hX.tk_sub hs (h ▸ self_tk t)

theorem sat_tk {s : Sd Q} (h : s.1 ∈ B.K) : B.Sat (B.tk s) := by
  have h1 : ∀ t ∈ B.tk s, t.1 ∈ B.K := by
    intro t ht
    have h2 := mem_tk.1 ht
    clear ht
    induction h2 with
    | refl => exact h
    | tail _ h3 ih =>
      rcases h3 with rfl | rfl
      · exact ih
      · exact B.lk_K ih
  intro t ht
  refine ⟨h1 t ht, ?_, ?_⟩
  · rw [← tk_eq ht]; exact mem_tk.2 (.single (Or.inl rfl))
  · rw [← tk_eq ht]; exact mem_tk.2 (.single (Or.inr rfl))

/-- **A track has at most two ends.** -/
theorem en_tk (s : Sd Q) : (B.en (B.tk s)).card ≤ 2 := by
  let ps : Sd Q → Q × Bool := fun s => (s.1, decide (s.2 = 0 ∨ s.2 = 2))
  have key : ∀ i j : Fin 4, decide (i = 0 ∨ i = 2) = decide (j = 0 ∨ j = 2) →
      j = i ∨ j = i + 2 := by decide
  have hps : ∀ x y, ps x = ps y → y = x ∨ y = op x := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    simp only [ps, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases key i j h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  set C := B.tk s with hC
  have hop : ∀ x ∈ C, op x ∈ C := fun x hx => by
    rw [hC, ← tk_eq hx, ← tk_op]; exact self_tk _
  have hlk : ∀ x ∈ C, B.lk x ∈ C := fun x hx => by
    rw [hC, ← tk_eq hx, ← tk_lk]; exact self_tk _
  have hmem : ∀ x, ps x ∈ C.image ps → x ∈ C := by
    intro x hx
    obtain ⟨y, hy, h⟩ := mem_image.1 hx
    rcases hps y x h with rfl | rfl
    · exact hy
    · exact hop y hy
  have h1 : Cn ps B.lk (C.image ps) := by
    rintro Z hZ ⟨z, hz⟩ hne
    obtain ⟨y, hy, hyZ⟩ : ∃ y ∈ C, ps y ∉ Z := by
      by_contra hc
      push Not at hc
      refine hne (subset_antisymm hZ fun a ha => ?_)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      exact hc y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hZ hz)
    have h2 : y ∈ B.tk x := by rw [tk_eq hx]; exact hy
    obtain ⟨a, b, h3, h4, h5, h6⟩ := QuadComplex.cross_step (Z := fun x => ps x ∈ Z)
      (mem_tk.1 h2) hz hyZ
    have ha : a ∈ C := hmem a (hZ h5)
    rcases h3 with rfl | rfl
    · exfalso; apply h6
      have : ps (op a) = ps a := by
        have : ∀ i : Fin 4, decide (i + 2 = 0 ∨ i + 2 = 2) = decide (i = 0 ∨ i = 2) := by decide
        exact Prod.ext rfl (this _)
      rw [this]; exact h5
    · exact ⟨a, h5, mem_image_of_mem _ (hlk a ha), h6⟩
  have h2 := h1.le B.inv ⟨ps s, mem_image_of_mem _ (self_tk s)⟩
  have h3 : LL ps B.lk (C.image ps) ⊆ C.filter fun x => ¬ B.lk x = x := by
    intro x hx
    obtain ⟨h4, h5, _⟩ := mem_LL.1 hx
    exact mem_filter.2 ⟨hmem x h5, h4⟩
  have h4 := card_le_card h3
  have h5 := card_filter_add_card_filter_not (s := C) (fun x => B.lk x = x)
  have h6 : C.card ≤ 2 * (C.image ps).card := by
    refine card_le_mul_card_image C 2 fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    calc _ ≤ ({x, op x} : Finset (Sd Q)).card := card_le_card fun y hy => by
          have := hps x y (mem_filter.1 hy).2.symm
          simpa using this
      _ ≤ 2 := card_le_two
  unfold en
  omega

/-- the type of the tracks (classes of sides) -/
def Trk (Q : Type*) := Finset (Sd Q)

variable (B)

/-- the track of a side, as a name -/
def tr (s : Sd Q) : Trk Q := B.tk s

/-- the tracks of `X` -/
def tks (X : Finset (Sd Q)) : Finset (Trk Q) := X.image B.tr

/-- the tracks cross -/
def Adj (t u : Trk Q) : Prop := ∃ s : Sd Q, s.1 ∈ B.K ∧ B.tr s = t ∧ B.tr s.nx = u

variable {B}

theorem tr_eq {s t : Sd Q} : B.tr t = B.tr s ↔ t ∈ B.tk s :=
  ⟨fun h => by have : B.tk t = B.tk s := h; rw [← this]; exact self_tk t, fun h => tk_eq h⟩
theorem tr_op (s : Sd Q) : B.tr (op s) = B.tr s := tk_op s
theorem tr_lk (s : Sd Q) : B.tr (B.lk s) = B.tr s := tk_lk s

theorem Adj.symm {t u : Trk Q} (h : B.Adj t u) : B.Adj u t := by
  obtain ⟨s, h1, rfl, rfl⟩ := h
  exact ⟨s.nx, h1, rfl, by rw [nx_nx, tr_op]⟩

theorem Sat.mem_tks {X : Finset (Sd Q)} (hX : B.Sat X) {s : Sd Q} : B.tr s ∈ B.tks X ↔ s ∈ X := by
  constructor
  · intro h
    obtain ⟨x, hx, h1⟩ := mem_image.1 h
    exact hX.tk_sub hx (tr_eq.1 h1.symm)
  · exact fun h => mem_image_of_mem _ h

theorem ends_le (X : Finset (Sd Q)) : (B.en X).card ≤ 2 * (B.tks X).card := by
  have h1 : (B.en X).card ≤ 2 * ((B.en X).image B.tr).card := by
    refine card_le_mul_card_image _ 2 fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    refine (card_le_card fun y hy => ?_).trans (en_tk (B := B) x)
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨tr_eq.1 h3, (mem_filter.1 h2).2⟩
  have h2 : ((B.en X).image B.tr).card ≤ (B.tks X).card :=
    card_le_card (image_subset_image (filter_subset _ _))
  omega

/-- the sum of the numbers of crossings -/
theorem sum_dg {X W : Finset (Sd Q)} (hX : B.Sat X) (hW : B.Sat W) :
    ∑ t ∈ B.tks X, ((B.tks W).filter (B.Adj t)).card ≤ (cr X W).card := by
  have h1 : ∑ t ∈ B.tks X, ((B.tks W).filter (B.Adj t)).card =
      ((B.tks X ×ˢ B.tks W).filter fun p => B.Adj p.1 p.2).card := by
    rw [card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun t _ => by rw [card_filter]
  rw [h1]
  refine (card_le_card (t := (cr X W).image fun s => (B.tr s, B.tr s.nx)) ?_).trans
    card_image_le
  rintro ⟨t, u⟩ h
  simp only [mem_filter, mem_product] at h
  obtain ⟨⟨h2, h3⟩, s, h4, rfl, rfl⟩ := h
  have h5 := hX.mem_tks.1 h2
  have h6 := hW.mem_tks.1 h3
  have key : ∀ i : Fin 4, (i = 0 ∨ i = 1) ∨ (i + 2 = 0 ∨ i + 2 = 1) := by decide
  rw [mem_image]
  rcases key s.2 with h7 | h7
  · exact ⟨s, mem_cr.2 ⟨h7, h5, h6⟩, rfl⟩
  · refine ⟨op s, mem_cr.2 ⟨h7, hX.op_iff.2 h5, ?_⟩, ?_⟩
    · rw [← op_nx]; exact hW.op_iff.2 h6
    · rw [← op_nx, tr_op, tr_op]

theorem cr_pair {X : Finset (Sd Q)} (hX : B.Sat X) {s : Sd Q} (h : s ∈ X) (h' : s.nx ∈ X) :
    2 ≤ (cr X X).card := by
  have h0 : ((s.1, 0) : Sd Q) ∈ X ∧ ((s.1, 1) : Sd Q) ∈ X := by
    have a : ∀ i : Fin 4, (0 = i ∨ 0 = i + 2 ∨ 0 = i + 1 ∨ 0 = i + 1 + 2) ∧
        (1 = i ∨ 1 = i + 2 ∨ 1 = i + 1 ∨ 1 = i + 1 + 2) := by decide
    have b : ∀ j, (j = s.2 ∨ j = s.2 + 2 ∨ j = s.2 + 1 ∨ j = s.2 + 1 + 2) →
        ((s.1, j) : Sd Q) ∈ X := by
      rintro j (rfl | rfl | rfl | rfl)
      · exact h
      · exact hX.op_iff.2 h
      · exact h'
      · exact hX.op_iff.2 h'
    exact ⟨b 0 (a s.2).1, b 1 (a s.2).2⟩
  have h1 : ({((s.1, 0) : Sd Q), (s.1, 1)} : Finset (Sd Q)) ⊆ cr X X := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_cr.2 ⟨Or.inl rfl, h0.1, h0.2⟩
    · exact mem_cr.2 ⟨Or.inr rfl, h0.2, hX.op_iff.2 h0.1⟩
  have h2 : ({((s.1, 0) : Sd Q), (s.1, 1)} : Finset (Sd Q)).card = 2 :=
    card_pair fun h => by simpa using congrArg Prod.snd h
  rw [← h2]; exact card_le_card h1

/-- In a tree no track crosses itself. -/
theorem Tree.irrefl (hB : B.Tree) (t : Trk Q) : ¬ B.Adj t t := by
  rintro ⟨s, h1, rfl, h2⟩
  have h3 := hB.sp (sat_tk h1) ⟨s, self_tk s⟩
  have h4 := cr_pair (sat_tk h1) (self_tk s) (tr_eq.1 h2)
  have h5 := en_tk (B := B) s
  omega

/-- a set of tracks as a set of sides -/
theorem exists_sides {W : Finset (Sd Q)} (hW : B.Sat W) {U : Finset (Trk Q)}
    (hU : U ⊆ B.tks W) : ∃ X ⊆ W, B.Sat X ∧ B.tks X = U := by
  refine ⟨W.filter fun s => B.tr s ∈ U, filter_subset _ _, ?_, ?_⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.1 hs
    obtain ⟨h3, h4, h5⟩ := hW s h1
    exact ⟨h3, mem_filter.2 ⟨h4, by rw [tr_op]; exact h2⟩, mem_filter.2 ⟨h5, by rw [tr_lk]; exact h2⟩⟩
  · ext t
    constructor
    · intro h
      obtain ⟨s, hs, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 hs).2
    · intro h
      obtain ⟨s, hs, rfl⟩ := mem_image.1 (hU h)
      exact mem_image_of_mem _ (mem_filter.2 ⟨hs, h⟩)

end Body
end RightAngle
