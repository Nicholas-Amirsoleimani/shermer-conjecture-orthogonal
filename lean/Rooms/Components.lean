module

public import Rooms.Turning

/-! # Theorem 3 for complexes with several components

`exists_colouring`: from Theorem 3 (connected complexes) a colouring of any complex with balance and
turning numbers whose number of breaks is smaller than the number of boundary parts. -/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Rooms
variable {Q : Type} [Fintype Q] {S : QuadComplex Q}

/-- From the turning numbers: the count which says "in the plane". -/
theorem Turned.count {P : Type*} [Fintype P] {B : Bal S} {c : Sd Q → P} {τ : P → ℤ}
    (h : Turned B c τ) : S.links + 2 ≤ Fintype.card P + Fintype.card Q := by
  have hinn : ∀ s, ¬ Inn S univ s ↔ S.glue s = none := fun s => by simp [Inn]
  have h1 := B.star univ
  have h2 : S.inner univ = S.links := by
    simp only [QuadComplex.inner, QuadComplex.links, mem_univ, true_and, and_true]
    congr 1; ext s
    simp only [mem_filter, mem_univ, true_and, Option.ne_none_iff_exists']
  simp only [mem_univ, true_and, hinn, h2] at h1
  have h3 : ∑ s with S.glue s = none, B.b s = 0 :=
    sum_eq_zero fun s hs => B.wall s (mem_filter.1 hs).2
  have h4 : 4 * Fintype.card Q = 2 * S.links + (univ.filter fun s => S.glue s = none).card := by
    have h5 := card_inn (S := S) univ
    rw [h2] at h5
    have h6 := card_filter_add_card_filter_not (s := (univ : Finset (Sd Q))) (Inn S univ)
    simp only [hinn] at h6
    rw [h5, card_univ, Fintype.card_prod, Fintype.card_fin] at h6
    omega
  have h5 : ∑ s with S.glue s = none, (1 - 2 * (B.r s : ℤ)) = 4 * ∑ j, τ j := by
    rw [mul_sum, sum_congr rfl fun j _ => (h.turn j).symm]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    by_cases h6 : S.glue s = none <;> simp [h6]
  rw [sum_sub_distrib, ← mul_sum] at h5
  have h6 : (S.links : ℤ) = ∑ s with S.glue s = none, (B.r s : ℤ) := by
    have : S.links = ∑ s with S.glue s = none, B.r s := by omega
    exact_mod_cast this
  obtain ⟨j0, hj0⟩ := h.outer
  have h7 : 2 - (Fintype.card P : ℤ) ≤ ∑ j, τ j := by
    rw [← card_univ, card_eq_sum_ones, ← add_sum_erase _ _ (mem_univ j0),
      ← add_sum_erase _ _ (mem_univ j0), hj0]
    push_cast
    have : ∑ j ∈ univ.erase j0, -(1 : ℤ) ≤ ∑ j ∈ univ.erase j0, τ j :=
      sum_le_sum fun j _ => by rcases h.tau j with h | h <;> rw [h]; norm_num
    rw [sum_neg_distrib] at this
    linarith
  have h8 : ∑ s with S.glue s = none, (1 : ℤ) = (univ.filter fun s => S.glue s = none).card := by simp
  rw [h8, ← h6] at h5
  have h9 : (4 : ℤ) * Fintype.card Q = 2 * S.links + (univ.filter fun s => S.glue s = none).card := by
    exact_mod_cast h4
  have : (S.links : ℤ) + 2 ≤ Fintype.card P + Fintype.card Q := by linarith
  exact_mod_cast this

/-! ### Closed sets of quads -/

variable (S) in
/-- No link leads out of `Y`. -/
def Clo (Y : Finset Q) : Prop := ∀ s, S.glue s ≠ none → s.1 ∈ Y → (mt S s).1 ∈ Y

theorem Clo.inn {Y : Finset Q} (h : Clo S Y) {s : Sd Q} (hs : s.1 ∈ Y) :
    Inn S Y s ↔ S.glue s ≠ none := ⟨fun h => h.2.1, fun h1 => ⟨hs, h1, h s h1 hs⟩⟩

theorem Clo.glue {Y : Finset Q} (h : Clo S Y) (s : Sd Y) :
    (res S Y).glue s = none ↔ S.glue (up s) = none := by
  rw [res_none, h.inn s.1.2, not_not]

theorem up_mt {Y : Finset Q} (h : Clo S Y) (s : Sd Y) : up (mt (res S Y) s) = mt S (up s) := by
  by_cases h1 : S.glue (up s) = none
  · rw [mt_none h1, mt_none ((h.glue s).2 h1)]
  · exact (res_some.1 (glue_mt (_root_.mt (h.glue s).1 h1))).2

/-- The numbers of Lemma 2 for a closed set. -/
def Bal.res (B : Bal S) {Y : Finset Q} (h : Clo S Y) : Bal (Rooms.res S Y) where
  r s := B.r (up s)
  b s := B.b (up s)
  r_le s := B.r_le _
  sum q := B.sum q.1
  link s hs := by
    rw [up_mt h, up_nx]; exact B.link _ (_root_.mt (h.glue s).2 hs)
  pos s hs := B.pos _ (_root_.mt (h.glue s).2 hs)
  wall s hs := B.wall _ ((h.glue s).1 hs)
  r_glue s hs := by
    rw [up_mt h, up_nx]; exact B.r_glue _ (_root_.mt (h.glue s).2 hs)
  turn s hs hs' := by
    rw [up_nx]; exact B.turn _ ((h.glue s).1 hs) (by rw [← up_nx]; exact (h.glue _).1 hs')

variable (S) in
/-- All quads that are joined to `q` by links. -/
def comp (q : Q) : Finset Q := univ.filter fun x => Relation.ReflTransGen S.Adj q x

theorem mem_comp {q x : Q} : x ∈ comp S q ↔ Relation.ReflTransGen S.Adj q x := by simp [comp]

theorem adj_symm {x y : Q} (h : S.Adj x y) : S.Adj y x := by
  obtain ⟨s, t, h1, h2, h3⟩ := h; exact ⟨t, s, S.symm _ _ h1, h3, h2⟩

theorem comp_eq {q x : Q} (h : x ∈ comp S q) : comp S x = comp S q := by
  have hs : ∀ {a b}, Relation.ReflTransGen S.Adj a b → Relation.ReflTransGen S.Adj b a :=
    fun h => by
      have : Std.Symm S.Adj := ⟨fun _ _ => adj_symm⟩
      exact Std.Symm.symm _ _ h
  ext y
  rw [mem_comp] at h
  simp only [mem_comp]
  exact ⟨fun h1 => h.trans h1, fun h1 => (hs h).trans h1⟩

theorem self_mem (q : Q) : q ∈ comp S q := mem_comp.2 .refl

theorem comp_clo (q : Q) : Clo S (comp S q) := fun s hs h =>
  mem_comp.2 ((mem_comp.1 h).tail ⟨s, _, glue_mt hs, rfl, rfl⟩)

theorem comp_hang (q : Q) : Hang S (comp S q) := by
  intro Z hZ hne hZY
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hne
  apply hZY
  refine Subset.antisymm hZ fun y hy => ?_
  rw [← comp_eq (hZ hz), mem_comp] at hy
  induction hy with
  | refl => exact hz
  | tail _ h ih =>
    obtain ⟨s, t, h1, h2, h3⟩ := h
    subst h2 h3
    have h4 : S.glue s ≠ none := by simp [h1]
    have := hcon s ((comp_clo q).inn (hZ ih) |>.2 h4) ih
    rwa [mt_some h1] at this

/-- One component is connected, in the class C and in the plane. -/
theorem component_ok {P : Type*} [Fintype P] (B : Bal S) {c : Sd Q → P}
    {τ : P → ℤ} (hc : Dims.IsParts S c) (tau : ∀ j, τ j = 1 ∨ τ j = -1)
    (turn : ∀ j, ∑ s with S.glue s = none ∧ c s = j, (1 - 2 * (B.r s : ℤ)) = 4 * τ j)
    (sep : ∀ s t, c s = c t → t.1 ∈ comp S s.1) (q : Q)
    (outer : ∃ s : Sd Q, s.1 ∈ comp S q ∧ τ (c s) = 1) :
    (res S (comp S q)).Connected ∧ (res S (comp S q)).InC ∧ (res S (comp S q)).Planar ∧
      (res S (comp S q)).links + 2 ≤
        (univ.filter fun j => ∃ s : Sd Q, s.1 ∈ comp S q ∧ c s = j).card + Fintype.card (comp S q) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = comp S q := ⟨_, rfl⟩
  have hclo : Clo S Y := hY ▸ comp_clo q
  have hhang : Hang S Y := hY ▸ comp_hang q
  have hne : Y.Nonempty := ⟨q, hY ▸ self_mem q⟩
  have hsep : ∀ s t, c s = c t → s.1 ∈ Y → t.1 ∈ Y := by
    intro s t h h1
    rw [hY] at h1 ⊢
    rw [← comp_eq h1]; exact sep s t h
  rw [← hY] at outer ⊢
  let PY := {j // ∃ s : Sd Q, s.1 ∈ Y ∧ c s = j}
  let c' : Sd Y → PY := fun s => ⟨c (up s), up s, s.1.2, rfl⟩
  have hconn := hhang.connected hne
  have hparts : Dims.IsParts (res S Y) c' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, s, h1, h2⟩
      obtain ⟨t, rfl⟩ := exists_up h1
      exact ⟨t, Subtype.ext h2⟩
    · intro s hs
      exact Subtype.ext (hc.wall _ ((hclo.glue s).1 hs))
    · intro s t hs
      obtain ⟨h1, h2⟩ := res_some.1 hs
      apply Subtype.ext
      change c (up t).nx = c (up s)
      rw [h2]; exact hc.link _ _ (glue_mt h1.2.1)
  have hturned : Turned (B.res hclo) c' (fun j => τ j.1) := by
    refine ⟨fun j => tau _, ?_, ?_⟩
    · rintro ⟨j, s0, h1, h2⟩
      rw [← turn j]
      refine sum_bij (fun s _ => up s) ?_ (fun _ _ _ _ h => up_inj h) ?_ (fun s _ => rfl)
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        exact ⟨(hclo.glue s).1 hs.1, congrArg Subtype.val hs.2⟩
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        obtain ⟨t, rfl⟩ := exists_up (hsep s0 s (h2.trans hs.2.symm) h1)
        refine ⟨t, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨(hclo.glue t).2 hs.1, Subtype.ext hs.2⟩
    · obtain ⟨s, h1, h2⟩ := outer
      exact ⟨⟨c s, s, h1, rfl⟩, h2⟩
  have hp := hturned.count
  have hinC := Bal.inC hconn hparts hp (B.res hclo) hturned
  have hplanar : (res S Y).Planar := by
    let e := Fintype.equivFin PY
    refine ⟨Fintype.card PY, fun s => e (c' s), e.surjective.comp hparts.onto, ?_, ?_, hp⟩
    · intro s hs; simp only [hparts.wall s hs]
    · intro s t hs; simp only [hparts.link s t hs]
  exact ⟨hconn, hinC, hplanar, by rw [← Fintype.card_subtype]; exact hp⟩

/-- The colors of a part, for all sides. -/
def extCol (Y : Finset Q) (f : Sd Y → Col × Col) : Sd Q → Col × Col :=
  fun s => if h : s.1 ∈ Y then f (⟨s.1, h⟩, s.2) else default

theorem extCol_up {Y : Finset Q} (f : Sd Y → Col × Col) (s : Sd Y) : extCol Y f (up s) = f s :=
  dite_eq_left s.1.2

/-- What a coloring of one component gives. `g` = the colors in the large complex. -/
theorem component_paint {P : Type*} [Fintype P] {c : Sd Q → P} (q : Q)
    {f : Sd (comp S q) → Col × Col} (hf : (res S (comp S q)).IsColouring f)
    (hp : (res S (comp S q)).links + 2 ≤
      (univ.filter fun j => ∃ s : Sd Q, s.1 ∈ comp S q ∧ c s = j).card + Fintype.card (comp S q))
    (hbr : QuadComplex.breaks f + Fintype.card (comp S q) ≤ (res S (comp S q)).links + 1)
    {g : Sd Q → Col × Col} (hg' : ∀ s, s.1 ∈ comp S q → g s = extCol (comp S q) f s) :
    (∀ s, s.1 ∈ comp S q → (g s).1 ≠ (g s).2) ∧
      (∀ s t, s.1 ∈ comp S q → S.glue s = some t → g t = ((g s).2, (g s).1)) ∧
      (∀ x ∈ comp S q, ∀ k : Col, ∃ i, (g (x, i)).1 = k ∨ (g (x, i)).2 = k) ∧
      (univ.filter fun s : Sd Q => s.1 ∈ comp S q ∧ (g s).2 ≠ (g s.nx).1).card + 1 ≤
        (univ.filter fun j => ∃ s : Sd Q, s.1 ∈ comp S q ∧ c s = j).card := by
  have hclo : Clo S (comp S q) := comp_clo q
  have hg : ∀ s : Sd (comp S q), g (up s) = f s := fun s =>
    (hg' (up s) s.1.2).trans (extCol_up f s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, rfl⟩ := exists_up hs
    rw [hg]; exact hf.ne t
  · intro s t hs h
    have h1 : t.1 ∈ comp S q := by
      have := hclo s (by simp [h]) hs; rwa [mt_some h] at this
    obtain ⟨s', rfl⟩ := exists_up hs
    obtain ⟨t', rfl⟩ := exists_up h1
    rw [hg, hg]
    refine hf.glue _ _ (res_some.2 ⟨(hclo.inn hs).2 (by simp [h]), ?_⟩)
    rw [mt_some h]
  · intro x hx k
    obtain ⟨i, hi⟩ := hf.all ⟨x, hx⟩ k
    exact ⟨i, by rw [← hg] at hi; exact hi⟩
  · have h1 : (univ.filter fun s : Sd Q => s.1 ∈ comp S q ∧ (g s).2 ≠ (g s.nx).1).card =
        QuadComplex.breaks f := by
      unfold QuadComplex.breaks
      symm
      refine card_bij (fun s _ => up s) ?_ (fun _ _ _ _ h => up_inj h) ?_
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs ⊢
        rw [← up_nx, hg, hg]; exact ⟨s.1.2, hs⟩
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        obtain ⟨t, rfl⟩ := exists_up hs.1
        refine ⟨t, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        rw [← hg, ← hg, up_nx]; exact hs.2
    rw [h1]; omega

/-- Theorem 3 for one component. -/
theorem component (T3 : Theorem3Statement) {P : Type*} [Fintype P] (B : Bal S) {c : Sd Q → P}
    {τ : P → ℤ} (hc : Dims.IsParts S c) (tau : ∀ j, τ j = 1 ∨ τ j = -1)
    (turn : ∀ j, ∑ s with S.glue s = none ∧ c s = j, (1 - 2 * (B.r s : ℤ)) = 4 * τ j)
    (sep : ∀ s t, c s = c t → t.1 ∈ comp S s.1) (q : Q)
    (outer : ∃ s : Sd Q, s.1 ∈ comp S q ∧ τ (c s) = 1) :
    ∃ g : Sd Q → Col × Col, (∀ s, s.1 ∈ comp S q → (g s).1 ≠ (g s).2) ∧
      (∀ s t, s.1 ∈ comp S q → S.glue s = some t → g t = ((g s).2, (g s).1)) ∧
      (∀ x ∈ comp S q, ∀ k : Col, ∃ i, (g (x, i)).1 = k ∨ (g (x, i)).2 = k) ∧
      (univ.filter fun s : Sd Q => s.1 ∈ comp S q ∧ (g s).2 ≠ (g s.nx).1).card + 1 ≤
        (univ.filter fun j => ∃ s : Sd Q, s.1 ∈ comp S q ∧ c s = j).card := by
  obtain ⟨h1, h2, h3, h4⟩ := component_ok B hc tau turn sep q outer
  obtain ⟨f, hf, hbr⟩ := T3 _ _ h1 h2 h3
  exact ⟨_, component_paint q hf h4 hbr fun _ _ => rfl⟩

/-- Colors that are right on every component are right. -/
theorem colouring_of_parts [Nonempty Q] {P : Type*} [Fintype P] {c : Sd Q → P}
    (sep : ∀ s t, c s = c t → t.1 ∈ comp S s.1) {f : Sd Q → Col × Col}
    (h1 : ∀ s, (f s).1 ≠ (f s).2) (h2 : ∀ s t, S.glue s = some t → f t = ((f s).2, (f s).1))
    (h3 : ∀ x (k : Col), ∃ i, (f (x, i)).1 = k ∨ (f (x, i)).2 = k)
    (h4 : ∀ q, (univ.filter fun s : Sd Q => s.1 ∈ comp S q ∧ (f s).2 ≠ (f s.nx).1).card + 1 ≤
      (univ.filter fun j => ∃ s : Sd Q, s.1 ∈ comp S q ∧ c s = j).card) :
    S.IsColouring f ∧ QuadComplex.breaks f + 1 ≤ Fintype.card P := by
  refine ⟨⟨h1, h2, fun q x => h3 q x⟩, ?_⟩
  let I : Finset (Finset Q) := univ.image (comp S)
  have hI : I.Nonempty := univ_nonempty.image _
  let A : Finset Q → Finset (Sd Q) := fun Y =>
    univ.filter fun s : Sd Q => s.1 ∈ Y ∧ (f s).2 ≠ (f s.nx).1
  let J : Finset Q → Finset P := fun Y => univ.filter fun j => ∃ s : Sd Q, s.1 ∈ Y ∧ c s = j
  have h5 : QuadComplex.breaks f ≤ ∑ Y ∈ I, (A Y).card := by
    unfold QuadComplex.breaks
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    rw [mem_biUnion]
    refine ⟨comp S s.1, mem_image_of_mem _ (mem_univ _), ?_⟩
    simp only [A, mem_filter, mem_univ, true_and]
    exact ⟨self_mem _, hs⟩
  have h6 : ∑ Y ∈ I, (J Y).card ≤ Fintype.card P := by
    rw [← card_biUnion]
    · exact card_le_univ _
    · intro Y hY Y' hY' hne
      obtain ⟨q, _, rfl⟩ := mem_image.1 hY
      obtain ⟨q', _, rfl⟩ := mem_image.1 hY'
      change Disjoint (J _) (J _)
      rw [disjoint_left]
      intro j hj hj'
      simp only [J, mem_filter, mem_univ, true_and] at hj hj'
      obtain ⟨s, h7, h8⟩ := hj
      obtain ⟨t, h9, h10⟩ := hj'
      apply hne
      rw [← comp_eq h7, ← comp_eq h9, comp_eq (sep s t (h8.trans h10.symm))]
  have h7 : ∑ Y ∈ I, ((A Y).card + 1) ≤ ∑ Y ∈ I, (J Y).card := sum_le_sum fun Y hY => by
    obtain ⟨q, _, rfl⟩ := mem_image.1 hY; exact h4 q
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h7
  have := card_pos.2 hI
  omega

/-- **Theorem 3 for a complex with components.** -/
theorem exists_colouring (T3 : Theorem3Statement) [Nonempty Q] {P : Type*} [Fintype P] (B : Bal S)
    {c : Sd Q → P} {τ : P → ℤ} (hc : Dims.IsParts S c) (tau : ∀ j, τ j = 1 ∨ τ j = -1)
    (turn : ∀ j, ∑ s with S.glue s = none ∧ c s = j, (1 - 2 * (B.r s : ℤ)) = 4 * τ j)
    (sep : ∀ s t, c s = c t → t.1 ∈ comp S s.1)
    (outer : ∀ q, ∃ s : Sd Q, s.1 ∈ comp S q ∧ τ (c s) = 1) :
    ∃ f, S.IsColouring f ∧ QuadComplex.breaks f + 1 ≤ Fintype.card P := by
  choose F h1 h2 h3 h4 using fun q => component T3 B hc tau turn sep q (outer q)
  -- one representative for every component
  let rp : Finset Q → Q := fun Y => if h : ∃ q, comp S q = Y then h.choose else Classical.arbitrary Q
  have hrp : ∀ q, comp S (rp (comp S q)) = comp S q := by
    intro q
    have h : ∃ q', comp S q' = comp S q := ⟨q, rfl⟩
    simp only [rp, h, dite_true]; exact h.choose_spec
  let f : Sd Q → Col × Col := fun s => F (rp (comp S s.1)) s
  have hf : ∀ s q, s.1 ∈ comp S q → f s = F (rp (comp S q)) s := by
    intro s q h; simp only [f, comp_eq h]
  have hmem : ∀ q, q ∈ comp S (rp (comp S q)) := fun q => by rw [hrp]; exact self_mem q
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s; exact h1 _ s (hmem _)
  · intro s t h
    have h5 : t.1 ∈ comp S s.1 := by
      have := comp_clo (S := S) s.1 s (by simp [h]) (self_mem _); rwa [mt_some h] at this
    rw [hf t s.1 h5]; exact h2 _ s t (hmem _) h
  · intro q x
    obtain ⟨i, hi⟩ := h3 _ q (hmem q) x
    exact ⟨i, hi⟩
  · let I : Finset (Finset Q) := univ.image (comp S)
    have hI : I.Nonempty := univ_nonempty.image _
    let A : Finset Q → Finset (Sd Q) := fun Y =>
      univ.filter fun s : Sd Q => s.1 ∈ comp S (rp Y) ∧ (F (rp Y) s).2 ≠ (F (rp Y) s.nx).1
    let J : Finset Q → Finset P := fun Y => univ.filter fun j => ∃ s : Sd Q, s.1 ∈ comp S (rp Y) ∧ c s = j
    have h5 : QuadComplex.breaks f ≤ ∑ Y ∈ I, (A Y).card := by
      unfold QuadComplex.breaks
      refine le_trans (card_le_card ?_) card_biUnion_le
      intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs
      rw [mem_biUnion]
      refine ⟨comp S s.1, mem_image_of_mem _ (mem_univ _), ?_⟩
      simp only [A, mem_filter, mem_univ, true_and]
      exact ⟨hmem _, hs⟩
    have h6 : ∑ Y ∈ I, (J Y).card ≤ Fintype.card P := by
      rw [← card_biUnion]
      · exact card_le_univ _
      · intro Y hY Y' hY' hne
        obtain ⟨q, _, rfl⟩ := mem_image.1 hY
        obtain ⟨q', _, rfl⟩ := mem_image.1 hY'
        change Disjoint (J _) (J _)
        rw [disjoint_left]
        intro j hj hj'
        simp only [J, mem_filter, mem_univ, true_and, hrp] at hj hj'
        obtain ⟨s, h7, h8⟩ := hj
        obtain ⟨t, h9, h10⟩ := hj'
        apply hne
        have h11 := sep s t (h8.trans h10.symm)
        rw [← comp_eq h7, ← comp_eq h9, comp_eq h11]
    have h7 : ∑ Y ∈ I, ((A Y).card + 1) ≤ ∑ Y ∈ I, (J Y).card :=
      sum_le_sum fun Y _ => h4 (rp Y)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h7
    have := card_pos.2 hI
    omega

end Rooms
