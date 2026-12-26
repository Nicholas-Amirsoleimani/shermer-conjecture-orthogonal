module

public import Rooms.Components
public import Algorithm.Geo.Defs

/-!
# Connected parts of a complex

Not needed to read the final theorem.  The coloring part `col` colors connected complexes.  Here: the
function `comp` finds the quads of a connected part (`mem_comp_ok`), `sub` makes the glue table of a part
(`CxRep.sub`), and `colorAll` puts the colors of all parts together (`colorAll_ok`).

`Rooms.comp S x` is the part of `x` as a set of quads, `comp q Gl (nm x)` is the list of its numbers.
-/

@[expose] public section

namespace Algorithm.Geo

open RightAngle Finset
open Rooms (res up Bal Dims.IsParts extCol)

/-! ## Rounds -/

/-- If a set can only grow in a round, nothing changes any more after as many rounds as there are
elements. -/
theorem iter_closed {α : Type*} [Fintype α] (g : Finset α → Finset α) (hg : ∀ A, A ⊆ g A)
    (A : Finset α) : g (g^[Fintype.card α] A) = g^[Fintype.card α] A := by
  classical
  have key : ∀ k, k ≤ (g^[k] A).card ∨ g (g^[k] A) = g^[k] A := by
    intro k
    induction k with
    | zero => exact .inl (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : g (g^[k] A) = g^[k] A
      · right; rw [h, h]
      · left
        have h1 : k ≤ (g^[k] A).card := ih.resolve_right h
        have h2 : (g^[k] A).card < (g (g^[k] A)).card :=
          card_lt_card ((hg _).ssubset_of_ne (Ne.symm h))
        omega
  rcases key (Fintype.card α) with h | h
  · have h1 : g^[Fintype.card α] A = univ :=
      eq_univ_of_card _ (le_antisymm (card_le_univ _) h)
    rw [h1]
    exact univ_subset_iff.1 (hg univ)
  · exact h

/-! ## The list of the quads of a part -/

section Part
variable {Q : Type} [Fintype Q] {S : QuadComplex Q} {q : ℕ} {Gl : List ℕ} {nm : Q → ℕ}

/-- `adj` says whether two quads have a link. -/
theorem adj_ok (hc : CxRep S q Gl nm) (a b : Q) : adj Gl (nm a) (nm b) = true ↔ S.Adj a b := by
  simp only [adj, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have h3 : gt Gl (4 * nm a + i) = code nm (S.glue (a, ⟨i, hi⟩)) := hc.glue (a, ⟨i, hi⟩)
    rw [h3] at h1 h2
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (mt code_eq_zero.2 h1)
    rw [ht, code_some, Nat.add_sub_cancel, side_div] at h2
    exact ⟨_, t, ht, rfl, hc.inj h2⟩
  · rintro ⟨s, t, h1, rfl, rfl⟩
    refine ⟨s.2, s.2.2, ?_⟩
    rw [hc.glue, h1, code_some, Nat.add_sub_cancel, side_div]
    exact ⟨Nat.succ_ne_zero _, rfl⟩

/-- One round on sets of quads. -/
noncomputable def growF (S : QuadComplex Q) (A : Finset Q) : Finset Q :=
  open Classical in univ.filter fun y => y ∈ A ∨ ∃ a ∈ A, S.Adj a y

theorem mem_growF {A : Finset Q} {y : Q} : y ∈ growF S A ↔ y ∈ A ∨ ∃ a ∈ A, S.Adj a y := by
  classical
  simp [growF]

/-- The table `M` after a round belongs to the set after a round. -/
theorem grow_ok (hc : CxRep S q Gl nm) {M : List ℕ} {A : Finset Q}
    (h : ∀ y, gt M (nm y) = 1 ↔ y ∈ A) (y : Q) :
    gt (grow q Gl M) (nm y) = 1 ↔ y ∈ growF S A := by
  rw [grow, gt_table _ (hc.lt y), mem_growF, ← h y]
  have h1 : ((List.range q).any fun a => decide (gt M a = 1) && adj Gl a (nm y)) = true ↔
      ∃ a ∈ A, S.Adj a y := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, h2, h3⟩
      obtain ⟨x, rfl⟩ := hc.surj ha
      exact ⟨x, (h x).1 h2, (adj_ok hc x y).1 h3⟩
    · rintro ⟨x, h2, h3⟩
      exact ⟨nm x, hc.lt x, (h x).2 h2, (adj_ok hc x y).2 h3⟩
  rw [← h1]
  split_ifs with h2
  · exact iff_of_true rfl h2
  · exact iff_of_false (by simp) h2

/-- The rounds reach exactly the quads that are joined to `x`. -/
theorem mem_iter_growF (x y : Q) :
    y ∈ (growF S)^[Fintype.card Q] {x} ↔ y ∈ Rooms.comp S x := by
  have hsub : ∀ A, A ⊆ growF S A := fun A z hz => mem_growF.2 (.inl hz)
  constructor
  · have key : ∀ k y, y ∈ (growF S)^[k] {x} → y ∈ Rooms.comp S x := by
      intro k
      induction k with
      | zero => intro y hy; rw [Finset.mem_singleton.1 hy]; exact Rooms.self_mem x
      | succ k ih =>
        intro y hy
        rw [Function.iterate_succ_apply', mem_growF] at hy
        rcases hy with hy | ⟨a, ha, h⟩
        · exact ih y hy
        · exact Rooms.mem_comp.2 ((Rooms.mem_comp.1 (ih a ha)).tail h)
    exact key _ y
  · intro h
    have h0 : ∀ k, x ∈ (growF S)^[k] {x} := by
      intro k
      induction k with
      | zero => exact Finset.mem_singleton_self x
      | succ k ih => rw [Function.iterate_succ_apply']; exact hsub _ ih
    have h1 := Rooms.mem_comp.1 h
    induction h1 with
    | refl => exact h0 _
    | tail h2 h3 ih =>
      rw [← iter_closed (growF S) hsub]
      exact mem_growF.2 (.inr ⟨_, ih (Rooms.mem_comp.2 h2), h3⟩)

theorem lt_of_mem_comp {b x : ℕ} (h : b ∈ comp q Gl x) : b < q := by
  simp only [comp, List.mem_filter, List.mem_range] at h; exact h.1

/-- **`comp` finds the part of `x`.** -/
theorem mem_comp_ok (hc : CxRep S q Gl nm) (x y : Q) :
    nm y ∈ comp q Gl (nm x) ↔ y ∈ Rooms.comp S x := by
  have key : ∀ k y, gt ((grow q Gl)^[k] ((List.range q).map fun b => if b = nm x then 1 else 0))
      (nm y) = 1 ↔ y ∈ (growF S)^[k] {x} := by
    intro k
    induction k with
    | zero =>
      intro y
      simp only [Function.iterate_zero, id_eq]
      rw [gt_table _ (hc.lt y), Finset.mem_singleton]
      by_cases h : y = x
      · simp [h]
      · simp [h, hc.inj.ne h]
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact grow_ok hc ih y
  rw [← mem_iter_growF, ← key, hc.card]
  simp [comp, hc.lt y]

/-- Two quads of one part have the same list. -/
theorem comp_num_eq (hc : CxRep S q Gl nm) {x y : Q} (h : y ∈ Rooms.comp S x) :
    comp q Gl (nm y) = comp q Gl (nm x) := by
  have key : ∀ b < q, b ∈ comp q Gl (nm y) ↔ b ∈ comp q Gl (nm x) := by
    intro b hb
    obtain ⟨z, rfl⟩ := hc.surj hb
    rw [mem_comp_ok hc, mem_comp_ok hc, Rooms.comp_eq h]
  unfold comp at key ⊢
  simp only [List.mem_filter, List.mem_range] at key
  refine List.filter_congr fun b hb => ?_
  have hb' := List.mem_range.1 hb
  have := key b hb'
  simp only [hb', true_and] at this
  exact Bool.eq_iff_iff.2 this

/-- The list is increasing. -/
theorem sorted_comp (q : ℕ) (Gl : List ℕ) (x : ℕ) : (comp q Gl x).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem length_comp (hc : CxRep S q Gl nm) (x : Q) :
    (comp q Gl (nm x)).length = (Rooms.comp S x).card := by
  classical
  have h1 : (comp q Gl (nm x)).Nodup := (sorted_comp q Gl _).imp fun h => ne_of_lt h
  rw [← List.toFinset_card_of_nodup h1, ← card_image_of_injective _ hc.inj]
  congr 1
  ext b
  rw [List.mem_toFinset, mem_image]
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := hc.surj (lt_of_mem_comp h)
    exact ⟨y, (mem_comp_ok hc x y).1 h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (mem_comp_ok hc x y).2 hy

end Part

/-! ## New numbers -/

/-- The element `b` of an increasing list stands at the place `place Y b`. -/
theorem place_ok {b : ℕ} : ∀ {Y : List ℕ}, Y.Pairwise (· < ·) → b ∈ Y → Y[place Y b]? = some b
  | [], _, h => absurd h (by simp)
  | a :: Y, hY, h => by
    rw [List.pairwise_cons] at hY
    rcases List.mem_cons.1 h with rfl | h
    · have h1 : place (b :: Y) b = 0 := by
        rw [place, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · simp
        · simpa using (hY.1 a ha).le
      rw [h1]; rfl
    · have h1 : place (a :: Y) b = place Y b + 1 := by
        simp [place, hY.1 b h]
      rw [h1, List.getElem?_cons_succ]
      exact place_ok hY.2 h

theorem place_lt {Y : List ℕ} {b : ℕ} (hY : Y.Pairwise (· < ·)) (h : b ∈ Y) :
    place Y b < Y.length := (List.getElem?_eq_some_iff.1 (place_ok hY h)).1

theorem place_inj {Y : List ℕ} {a b : ℕ} (hY : Y.Pairwise (· < ·)) (ha : a ∈ Y) (hb : b ∈ Y)
    (h : place Y a = place Y b) : a = b := by
  have h1 := place_ok hY ha
  rw [h, place_ok hY hb] at h1
  exact (Option.some.inj h1).symm

theorem length_sub (Gl Y : List ℕ) : (sub Gl Y).length = 4 * Y.length :=
  length_flatMap' _ _ fun _ _ => by simp

/-- An entry of the new table. -/
theorem gt_sub {Gl Y : List ℕ} {b i : ℕ} (hY : Y.Pairwise (· < ·)) (h : b ∈ Y) (hi : i < 4) :
    gt (sub Gl Y) (4 * place Y b + i) = if gt Gl (4 * b + i) = 0 then 0 else
      4 * place Y ((gt Gl (4 * b + i) - 1) / 4) + (gt Gl (4 * b + i) - 1) % 4 + 1 := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 (place_ok hY h)
  rw [gt, List.getD_eq_getElem?_getD, sub, flatMap_get' _ _ (fun _ _ => by simp) h1 hi, h2]
  simp [hi]

/-- **The table of a part belongs to the part.** -/
theorem CxRep.sub {Q : Type} [Fintype Q] {S : QuadComplex Q} {q : ℕ} {Gl : List ℕ} {nm : Q → ℕ}
    (hc : CxRep S q Gl nm) (x : Q) :
    CxRep (res S (Rooms.comp S x)) (comp q Gl (nm x)).length
      (Algorithm.Geo.sub Gl (comp q Gl (nm x))) fun y => place (comp q Gl (nm x)) (nm y.1) := by
  have hY := sorted_comp q Gl (nm x)
  have hm : ∀ y : Rooms.comp S x, nm y.1 ∈ comp q Gl (nm x) := fun y => (mem_comp_ok hc x _).2 y.2
  have hclo := Rooms.comp_clo (S := S) x
  refine ⟨?_, fun y => place_lt hY (hm y), ?_, length_sub _ _, ?_⟩
  · intro y z h
    exact Subtype.ext (hc.inj (place_inj hY (hm y) (hm z) h))
  · rw [length_comp hc, Fintype.card_coe]
  · intro s
    have h1 : gt Gl (4 * nm s.1.1 + s.2) = code nm (S.glue (up s)) := hc.glue (up s)
    rw [gt_sub hY (hm s.1) s.2.2, h1]
    cases h2 : S.glue (up s) with
    | none => rw [(hclo.glue s).2 h2]; simp
    | some t =>
      have h3 : S.glue (up s) ≠ none := by simp [h2]
      have h4 : Rooms.Inn S (Rooms.comp S x) (up s) := (hclo.inn s.1.2).2 h3
      have h5 : Rooms.mt S (up s) = t := Rooms.mt_some h2
      obtain ⟨t', rfl⟩ := Rooms.exists_up (h5 ▸ h4.2.2 : t.1 ∈ Rooms.comp S x)
      rw [Rooms.res_some.2 ⟨h4, h5.symm⟩]
      simp only [code_some, Nat.add_sub_cancel, side_div, side_mod, Nat.succ_ne_zero, ite_false]
      rfl

/-! ## The colors of all parts together -/

section Color
variable {Q : Type} [Fintype Q] {S : QuadComplex Q} {q : ℕ} {Gl : List ℕ} {nm : Q → ℕ}

/-- The colors of the side `s` are the colors that `col` gives it in the part of `x`, for every `x` of
the same part. -/
theorem getD_colorAll (col : ℕ → List ℕ → List (ℕ × ℕ)) (hc : CxRep S q Gl nm) {x : Q} (s : Sd Q)
    (h : s.1 ∈ Rooms.comp S x) :
    (colorAll col q Gl).getD (4 * nm s.1 + s.2) (0, 0) =
      (col (comp q Gl (nm x)).length (sub Gl (comp q Gl (nm x)))).getD
        (4 * place (comp q Gl (nm x)) (nm s.1) + s.2) (0, 0) := by
  rw [← comp_num_eq hc h]
  exact getD_table4 (fun b i => (col (comp q Gl b).length (sub Gl (comp q Gl b))).getD
    (4 * place (comp q Gl b) b + i) (0, 0)) (0, 0) (hc.lt s.1) s.2.2

open Classical in
/-- **The colors of all parts together are a coloring with fewer breaks than boundary parts.**  The
hypotheses after `hc` are the conclusions of `Model.facts`. -/
theorem colorAll_ok {col : ℕ → List ℕ → List (ℕ × ℕ)} (hcol : ColorSpec col) [Nonempty Q]
    (hc : CxRep S q Gl nm) {P : Type*} [Fintype P] (B : Bal S) {c : Sd Q → P} {τ : P → ℤ}
    (hp : Dims.IsParts S c) (tau : ∀ j, τ j = 1 ∨ τ j = -1)
    (turn : ∀ j, ∑ s with S.glue s = none ∧ c s = j, (1 - 2 * (B.r s : ℤ)) = 4 * τ j)
    (sep : ∀ s t, c s = c t → t.1 ∈ Rooms.comp S s.1)
    (outer : ∀ x, ∃ s : Sd Q, s.1 ∈ Rooms.comp S x ∧ τ (c s) = 1) :
    ∃ f, S.IsColouring f ∧ QuadComplex.breaks f + 1 ≤ Fintype.card P ∧
      ∀ s : Sd Q, (colorAll col q Gl).getD (4 * nm s.1 + s.2) (0, 0) =
        (colN (f s).1, colN (f s).2) := by
  have h := fun x => Rooms.component_ok B hp tau turn sep x (outer x)
  choose F hF hbr hg using fun x => hcol _ (res S (Rooms.comp S x)) _ _ _ (hc.sub x)
    (h x).1 (h x).2.1 (h x).2.2.1
  -- the color of a side: from the part of its own quad
  let f : Sd Q → Col × Col := fun s => F s.1 (⟨s.1, Rooms.self_mem s.1⟩, s.2)
  have hf : ∀ s : Sd Q, (colorAll col q Gl).getD (4 * nm s.1 + s.2) (0, 0) =
      (colN (f s).1, colN (f s).2) := fun s =>
    (getD_colorAll col hc s (Rooms.self_mem s.1)).trans (hg s.1 (⟨s.1, Rooms.self_mem s.1⟩, s.2))
  -- the same color comes from every quad of the part
  have hf' : ∀ x (s : Sd Q), s.1 ∈ Rooms.comp S x → f s = extCol (Rooms.comp S x) (F x) s := by
    intro x s hs
    have h1 := (getD_colorAll col hc s hs).trans (hg x (⟨s.1, hs⟩, s.2))
    rw [hf s, Prod.mk.injEq] at h1
    have h2 : f s = F x (⟨s.1, hs⟩, s.2) := Prod.ext (colN_inj h1.1) (colN_inj h1.2)
    exact h2.trans (Rooms.extCol_up (F x) (⟨s.1, hs⟩, s.2)).symm
  have key := fun x => Rooms.component_paint x (hF x) (h x).2.2.2 (hbr x) (g := f) (hf' x)
  obtain ⟨h1, h2⟩ := Rooms.colouring_of_parts sep
    (fun s => (key s.1).1 s (Rooms.self_mem _)) (fun s t => (key s.1).2.1 s t (Rooms.self_mem _))
    (fun x k => (key x).2.2.1 x (Rooms.self_mem _) k) fun x => (key x).2.2.2
  exact ⟨f, h1, h2, hf⟩

end Color

end Algorithm.Geo
