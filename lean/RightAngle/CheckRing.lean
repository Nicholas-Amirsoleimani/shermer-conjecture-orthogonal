module

public import RightAngle.RingRegion

/-! # Test of the words of Complex.lean: a pinwheel (not used in the proof)

A ring of four quads, each passed straight by the ring and with a leaf quad at its outer side:
8 quads, 8 links, `h = 1`, two boundary parts. It is connected, in the class C, of kind (R), in the
plane; so Theorem 3 gives a colouring with at most one break. The ring quads are 0, 1, 2, 3
(counterclockwise round the hole), the leaf at quad `j` is `j + 4`. -/

@[expose] public section

namespace RightAngle.CheckRing

/-- The gluing. Quads 0, 2: front side 0, inner 1, back 2, outer 3. Quads 1, 3: 1, 2, 3, 0. -/
def gl : Fin 8 × Fin 4 → Option (Fin 8 × Fin 4)
  | (0, 0) => some (1, 3) | (1, 3) => some (0, 0)
  | (1, 1) => some (2, 2) | (2, 2) => some (1, 1)
  | (2, 0) => some (3, 3) | (3, 3) => some (2, 0)
  | (3, 1) => some (0, 2) | (0, 2) => some (3, 1)
  | (0, 3) => some (4, 0) | (4, 0) => some (0, 3)
  | (1, 0) => some (5, 1) | (5, 1) => some (1, 0)
  | (2, 3) => some (6, 0) | (6, 0) => some (2, 3)
  | (3, 0) => some (7, 1) | (7, 1) => some (3, 0)
  | _ => none

/-- The boundary part of the first end of a side: 0 = the hole, 1 = outside. -/
def bd : Fin 8 × Fin 4 → Fin 2
  | (0, 1) => 0 | (0, 2) => 0 | (1, 2) => 0 | (1, 3) => 0
  | (2, 1) => 0 | (2, 2) => 0 | (3, 2) => 0 | (3, 3) => 0
  | _ => 1

def nb (q q' : Fin 8) : Prop := ∃ i j, gl (q, i) = some (q', j)
instance (q q' : Fin 8) : Decidable (nb q q') := by unfold nb; infer_instance

theorem gl_symm : ∀ s t, gl s = some t → gl t = some s := by decide +kernel
theorem gl_par : ∀ s t, gl s = some t → ((s.2 = 0 ∨ s.2 = 2) ↔ ¬ (t.2 = 0 ∨ t.2 = 2)) := by
  decide +kernel
theorem not_str : ∀ q : Fin 8, ¬ ∃ i, gl (q, i) ≠ none ∧ gl (q, i + 1) = none ∧
    gl (q, i + 2) ≠ none ∧ gl (q, i + 3) = none := by decide +kernel
theorem not_four : ∀ q : Fin 8, ¬ ∀ i, gl (q, i) ≠ none := by decide +kernel
theorem to_zero : ∀ q : Fin 8, ∃ a b c, (q = a ∨ nb q a) ∧ (a = b ∨ nb a b) ∧ (b = c ∨ nb b c) ∧
    (c = 0 ∨ nb c 0) := by decide +kernel
theorem nb_symm : ∀ q q' : Fin 8, nb q q' → nb q' q := by decide +kernel
theorem even_card : (Finset.univ.filter fun s : Fin 8 × Fin 4 =>
    (s.2 = 0 ∨ s.2 = 2) ∧ gl s ≠ none).card = 8 := by decide +kernel
theorem ring_pass : ∀ q ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∃ i s t m, gl (q, i) = some s ∧
    gl (q, i + 2) = some t ∧ s.1 ≠ q ∧ t.1 ≠ q ∧ m ≠ q ∧ nb s.1 m ∧ nb m t.1 := by decide +kernel
theorem bd_wall : ∀ s, gl s = none → bd (s.1, s.2 + 1) = bd s := by decide +kernel
theorem bd_glue : ∀ s t, gl s = some t → bd (t.1, t.2 + 1) = bd s := by decide +kernel
theorem bd_surj : Function.Surjective bd := by decide +kernel

/-- The number of elements does not depend on how a property is decided. -/
theorem card_congr' {α : Type*} [Fintype α] {p q : α → Prop} {_ : DecidablePred p}
    {_ : DecidablePred q} (h : ∀ a, p a ↔ q a) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  congr 1; ext a; simp [h a]

open Finset Classical

/-- The pinwheel. -/
def P : QuadComplex (Fin 8) := ⟨gl, gl_symm, gl_par⟩

theorem adj {q q' : Fin 8} (h : nb q q') : P.Adj q q' := by
  obtain ⟨i, j, h⟩ := h; exact ⟨(q, i), (q', j), h, rfl, rfl⟩

theorem ns (q : Fin 8) : ¬ P.Straight q := not_str q

theorem reach0 (q : Fin 8) : Relation.ReflTransGen P.RegAdj q 0 := by
  have st : ∀ {x y : Fin 8}, (x = y ∨ nb x y) → Relation.ReflTransGen P.RegAdj x y := by
    rintro x y (rfl | h)
    · exact .refl
    · exact .single ⟨adj h, ns _, ns _⟩
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := to_zero q
  exact ((st h1).trans (st h2)).trans ((st h3).trans (st h4))

theorem reg_symm {q q' : Fin 8} (h : P.RegAdj q q') : P.RegAdj q' q := by
  obtain ⟨⟨s, t, h1, rfl, rfl⟩, h2, h3⟩ := h
  exact ⟨⟨t, s, P.symm _ _ h1, rfl, rfl⟩, h3, h2⟩

theorem reach (q q' : Fin 8) : Relation.ReflTransGen P.RegAdj q q' :=
  (reach0 q).trans <| by
    have := reach0 q'
    induction this using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head h _ ih => exact ih.tail (reg_symm h)

/-- All eight quads are one region. -/
theorem region_all (q : Fin 8) : P.region q = univ := by
  ext q'; simpa [QuadComplex.region] using reach q q'

theorem connected : P.Connected := ⟨⟨0⟩, fun q q' =>
  Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ (reach q q')⟩

theorem links_eq : P.links = 8 := by
  unfold QuadComplex.links
  exact Eq.trans (card_congr' fun _ => Iff.rfl) even_card

theorem kindR (q : Fin 8) : P.KindR (P.region q) := by
  rw [region_all]
  refine ⟨?_, fun q _ => not_four q, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin]
    unfold QuadComplex.inner
    refine Eq.trans ?_ even_card
    refine card_congr' fun s => and_congr Iff.rfl ?_
    show (s.1 ∈ univ ∧ ∃ t, gl s = some t ∧ t.1 ∈ univ) ↔ gl s ≠ none
    simp [Option.ne_none_iff_exists']
  · refine le_trans (by decide : 3 ≤ ({0, 1, 2, 3} : Finset (Fin 8)).card)
      (Finset.card_le_card fun q hq => Finset.mem_filter.2 ⟨mem_univ _, ?_⟩)
    obtain ⟨i, s, t, m, h1, h2, h3, h4, h5, h6, h7⟩ := ring_pass q hq
    exact ⟨i, s, t, h1, h2, mem_univ _, h3, mem_univ _, h4,
      .tail (.single ⟨adj h6, mem_univ _, h3, mem_univ _, h5⟩)
        ⟨adj h7, mem_univ _, h5, mem_univ _, h4⟩⟩

/-- It is not of kind (T): the two kinds are different. -/
theorem not_kindT (q : Fin 8) : ¬ P.KindT (P.region q) := by
  intro h; have := h.1; have := (kindR q).1; omega

theorem inC : P.InC := fun q _ => Or.inr (kindR q)

theorem planar : P.Planar :=
  ⟨2, bd, bd_surj, bd_wall, bd_glue, by rw [links_eq, Fintype.card_fin]⟩

/-- Theorem 3 on the pinwheel. -/
theorem one_break : ∃ f, P.IsColouring f ∧ QuadComplex.breaks f ≤ 1 := by
  obtain ⟨f, h1, h2⟩ := theorem3 _ P connected inC planar
  rw [links_eq, Fintype.card_fin] at h2
  exact ⟨f, h1, by omega⟩

end RightAngle.CheckRing
