module

public import Rooms.Dims

/-! # Parts of a complex

`res S Y`: the quads of `Y` with the links between them. -/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Rooms
variable {Q : Type} [Fintype Q] {S : QuadComplex Q}

/-- A set of quads that is closed under links is everything. -/
theorem closed_eq_univ (h : S.Connected) {V : Finset Q} (hV : V.Nonempty)
    (hcl : ∀ s, S.glue s ≠ none → s.1 ∈ V → (mt S s).1 ∈ V) (x : Q) : x ∈ V := by
  obtain ⟨v, hv⟩ := hV
  have := h.2 v x
  induction this with
  | refl => exact hv
  | tail _ h ih =>
    obtain ⟨s, t, h1, h2, h3⟩ := h
    subst h2 h3
    have := hcl s (by simp [h1]) ih
    rwa [mt_some h1] at this

/-- No link leads out of `Z`, so none leads out of `Y \ Z`. -/
theorem no_link_symm {Y Z : Finset Q} (h : ∀ s, Inn S Y s → s.1 ∈ Z → (mt S s).1 ∈ Z)
    {s : Sd Q} (hs : Inn S Y s) (h1 : s.1 ∈ Y \ Z) : (mt S s).1 ∈ Y \ Z := by
  rw [mem_sdiff] at h1 ⊢
  refine ⟨hs.2.2, fun h2 => h1.2 ?_⟩
  have := h _ hs.mt h2
  rwa [mt_mt] at this

/-- The side of the large complex. -/
def up {Y : Finset Q} (s : Sd Y) : Sd Q := (s.1.1, s.2)

theorem up_nx {Y : Finset Q} (s : Sd Y) : up s.nx = (up s).nx := rfl
theorem up_inj {Y : Finset Q} : Function.Injective (up (Y := Y)) := by
  rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ h
  simp only [up, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

theorem exists_up {Y : Finset Q} {s : Sd Q} (h : s.1 ∈ Y) : ∃ t : Sd Y, up t = s :=
  ⟨(⟨s.1, h⟩, s.2), rfl⟩

variable (S) in
/-- The quads of `Y` with the links between them. -/
def res (Y : Finset Q) : QuadComplex Y where
  glue s := if h : Inn S Y (up s) then some (⟨(mt S (up s)).1, h.2.2⟩, (mt S (up s)).2) else none
  symm := by
    intro s t h
    split_ifs at h with h1
    have h2 : up t = mt S (up s) := by rw [← Option.some.inj h]; rfl
    have h3 : Inn S Y (up t) := by rw [h2]; exact h1.mt
    rw [dite_eq_left h3]
    congr 1
    apply up_inj
    change mt S (up t) = up s
    rw [h2, mt_mt]
  parity := by
    intro s t h
    split_ifs at h with h1
    have h2 : up t = mt S (up s) := by rw [← Option.some.inj h]; rfl
    have := even_mt h1.2.1
    rw [← h2] at this
    exact this

theorem res_none {Y : Finset Q} {s : Sd Y} : (res S Y).glue s = none ↔ ¬ Inn S Y (up s) := by
  simp only [res]; split_ifs with h <;> simp [h]

theorem res_some {Y : Finset Q} {s t : Sd Y} :
    (res S Y).glue s = some t ↔ Inn S Y (up s) ∧ up t = mt S (up s) := by
  simp only [res]
  split_ifs with h
  · simp only [Option.some.injEq, h, true_and]
    constructor
    · rintro rfl; rfl
    · intro h2; apply up_inj; rw [h2]; rfl
  · simp [h]

theorem res_links (Y : Finset Q) : (res S Y).links = S.inner Y := by
  rw [inner_eq]
  unfold QuadComplex.links
  refine card_bij (fun s _ => up s) ?_ (fun _ _ _ _ h => up_inj h) ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and, ne_eq, res_none, not_not] at hs ⊢
    exact ⟨hs.2, hs.1⟩
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨t, rfl⟩ := exists_up hs.1.1
    refine ⟨t, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, ne_eq, res_none, not_not]
    exact ⟨hs.2, hs.1⟩

theorem Hang.connected {Y : Finset Q} (h : Hang S Y) (hne : Y.Nonempty) : (res S Y).Connected := by
  refine ⟨hne.to_subtype, fun x y => ?_⟩
  by_contra hxy
  let Z : Finset Q := univ.filter fun q => ∃ hq : q ∈ Y, Relation.ReflTransGen (res S Y).Adj x ⟨q, hq⟩
  have hZ : ∀ q, q ∈ Z ↔ ∃ hq : q ∈ Y, Relation.ReflTransGen (res S Y).Adj x ⟨q, hq⟩ := by
    intro q; simp [Z]
  obtain ⟨s, h1, h2, h3⟩ := h Z (fun q hq => ((hZ q).1 hq).1) ⟨x.1, (hZ _).2 ⟨x.2, .refl⟩⟩ (by
    intro h
    have : y.1 ∈ Z := by rw [h]; exact y.2
    exact hxy ((hZ _).1 this).2)
  apply h3
  obtain ⟨h4, h5⟩ := (hZ _).1 h2
  refine (hZ _).2 ⟨h1.2.2, h5.tail ?_⟩
  exact ⟨(⟨s.1, h4⟩, s.2), (⟨(mt S s).1, h1.2.2⟩, (mt S s).2), res_some.2 ⟨h1, rfl⟩, rfl, rfl⟩

end Rooms
