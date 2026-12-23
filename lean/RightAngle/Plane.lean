module

public import RightAngle.Complex
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The plane: every flow has a potential

A *flow* gives every side a number of Z/2, the same to the two sides of a link, 0 to a side without
link, with the sum 0 at every quad (= a sum of cycles of links). `QuadComplex.potential`: in a
complex that is connected and `Planar`, a flow is the change of a function `phi` along the
boundary: `phi` belongs to the first end of a side, it is constant on every part of the boundary, and
`f s = phi s + phi s.nx`. This is what the curve theorem of Jordan is used for. The proof only
compares dimensions. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace QuadComplex
variable {Q : Type*} [Fintype Q] (S : QuadComplex Q)

theorem glue_ne {s t : Sd Q} (h : S.glue s = some t) : s ≠ t := by
  rintro rfl
  have := S.parity _ _ h
  tauto

theorem nx4 (s : Sd Q) : s.nx.nx.nx.nx = s := by
  obtain ⟨q, i⟩ := s
  simp only [Sd.nx]
  congr 1
  revert i; decide

/-- `f` is a flow with the outflow `d q` at the quad `q`. -/
structure Flow (f : Sd Q → ZMod 2) (d : Q → ZMod 2) : Prop where
  zero : ∀ s, S.glue s = none → f s = 0
  link : ∀ s t, S.glue s = some t → f t = f s
  sum : ∀ q, ∑ i, f (q, i) = d q

variable {S}

theorem Flow.add {f g : Sd Q → ZMod 2} {d e : Q → ZMod 2} (h : S.Flow f d) (h' : S.Flow g e) :
    S.Flow (fun s => f s + g s) fun q => d q + e q where
  zero s hs := by rw [h.zero s hs, h'.zero s hs, add_zero]
  link s t hs := by rw [h.link s t hs, h'.link s t hs]
  sum q := by rw [Finset.sum_add_distrib, h.sum, h'.sum]

/-- one link -/
theorem flow_link {s t : Sd Q} (h : S.glue s = some t) :
    S.Flow (fun x => (if x = s then 1 else 0) + (if x = t then 1 else 0))
      fun q => (if q = s.1 then 1 else 0) + (if q = t.1 then 1 else 0) where
  zero x hx := by
    have h1 : x ≠ s := by rintro rfl; rw [h] at hx; cases hx
    have h2 : x ≠ t := by rintro rfl; rw [S.symm _ _ h] at hx; cases hx
    simp [h1, h2]
  link x y hx := by
    have h1 : y = s ↔ x = t := by
      constructor
      · rintro rfl
        have := S.symm _ _ hx
        rw [h] at this; exact (Option.some.inj this).symm
      · rintro rfl
        have := S.symm _ _ h
        rw [hx] at this; exact Option.some.inj this
    have h2 : y = t ↔ x = s := by
      constructor
      · rintro rfl
        have := S.symm _ _ hx
        rw [S.symm _ _ h] at this; exact (Option.some.inj this).symm
      · rintro rfl
        rw [hx] at h; exact Option.some.inj h
    simp only [h1, h2]; exact add_comm _ _
  sum q := by
    rw [Finset.sum_add_distrib]
    have : ∀ x : Sd Q, ∑ i, (if ((q, i) : Sd Q) = x then (1 : ZMod 2) else 0) =
        if q = x.1 then 1 else 0 := by
      intro x
      obtain ⟨q', j⟩ := x
      by_cases h1 : q = q'
      · subst h1; simp
      · simp [h1]
    rw [this, this]

/-- A path gives a flow from its first to its last quad which lives on links of the path. -/
theorem exists_flow {r : Q → Q → Prop} (hr : ∀ x y, r x y → S.Adj x y) {q q' : Q}
    (h : Relation.ReflTransGen r q q') : ∃ f, S.Flow f (fun x => (if x = q then 1 else 0) +
      (if x = q' then 1 else 0)) ∧
      ∀ s, f s ≠ 0 → ∃ t, S.glue s = some t ∧ (r s.1 t.1 ∨ r t.1 s.1) := by
  induction h with
  | refl =>
    refine ⟨fun _ => 0, ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun x => ?_⟩, fun s hs => absurd rfl hs⟩
    rw [Finset.sum_const_zero]
    split_ifs <;> decide
  | @tail y z _ hyz ih =>
    obtain ⟨f, hf, hs⟩ := ih
    obtain ⟨s, t, h1, h2, h3⟩ := hr _ _ hyz
    refine ⟨fun x => f x + ((if x = s then 1 else 0) + (if x = t then 1 else 0)), ?_, ?_⟩
    · have h4 := hf.add (flow_link h1)
      refine ⟨h4.zero, h4.link, fun x => ?_⟩
      rw [h4.sum, h2, h3]
      have : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
      exact this _ _ _
    · intro x hx
      beta_reduce at hx
      by_cases h4 : f x = 0
      · rw [h4, zero_add] at hx
        by_cases h5 : x = s
        · subst h5; exact ⟨t, h1, Or.inl (by rw [h2, h3]; exact hyz)⟩
        · by_cases h6 : x = t
          · subst h6; exact ⟨s, S.symm _ _ h1, Or.inr (by rw [h2, h3]; exact hyz)⟩
          · simp [h5, h6] at hx
      · exact hs x h4

variable (S)

abbrev F2 := ZMod 2

/-- the functions which are constant on every part of the boundary -/
def Bd : Submodule F2 (Sd Q → F2) where
  carrier := {p | (∀ s, S.glue s = none → p s.nx = p s) ∧ ∀ s t, S.glue s = some t → p t.nx = p s}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun s hs => by simp [h1 s hs, h3 s hs], fun s t hs => by simp [h2 s t hs, h4 s t hs]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨fun s hs => by simp [h1 s hs], fun s t hs => by simp [h2 s t hs]⟩

/-- the functions on the links -/
def La : Submodule F2 (Sd Q → F2) where
  carrier := {p | (∀ s, S.glue s = none → p s = 0) ∧ ∀ s t, S.glue s = some t → p t = p s}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun s hs => by simp [h1 s hs, h3 s hs], fun s t hs => by simp [h2 s t hs, h4 s t hs]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨fun s hs => by simp [h1 s hs], fun s t hs => by simp [h2 s t hs]⟩

/-- the outflow -/
def out : (Sd Q → F2) →ₗ[F2] (Q → F2) where
  toFun f q := ∑ i, f (q, i)
  map_add' f g := by funext q; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext q; simp [Finset.mul_sum]

/-- the change along a side -/
def chg : (Sd Q → F2) →ₗ[F2] (Sd Q → F2) where
  toFun p s := p s + p s.nx
  map_add' f g := by funext s; simp; ring
  map_smul' c f := by funext s; simp; ring

variable {S}

theorem two_zero : ∀ a : F2, a + a = 0 := by decide

theorem const_of {p : Sd Q → F2} (hp : p ∈ S.Bd) (h0 : ∀ s, p s + p s.nx = 0) {r : Q → Q → Prop}
    (hr : ∀ x y, r x y → S.Adj x y) {q q' : Q} (h : Relation.ReflTransGen r q q') :
    ∀ i j, p (q', i) = p (q, j) := by
  have h1 : ∀ s, p s.nx = p s := fun s => by
    have : ∀ a b : F2, a + b = 0 → b = a := by decide
    exact this _ _ (h0 s)
  have h2 : ∀ (x : Q) i, p (x, i) = p (x, 0) := by
    intro x
    have e0 : p (x, 1) = p (x, 0) := h1 (x, 0)
    have e1 : p (x, 2) = p (x, 1) := h1 (x, 1)
    have e2 : p (x, 3) = p (x, 2) := h1 (x, 2)
    intro i
    fin_cases i
    · rfl
    · exact e0
    · exact e1.trans e0
    · exact e2.trans (e1.trans e0)
  induction h with
  | refl => intro i j; rw [h2, h2 q j]
  | @tail y z _ hyz ih =>
    obtain ⟨s, t, h3, h4, h5⟩ := hr _ _ hyz
    intro i j
    have h6 := hp.2 s t h3
    rw [h1] at h6
    have h7 : p (z, i) = p t := by
      rw [h2, ← h5]; exact (h2 t.1 t.2).symm
    have h8 : p s = p (q, j) := by
      have := ih s.2 j
      rw [← h4] at this; exact this
    rw [h7, h6, h8]

/-- The comparison of dimensions. -/
theorem compare_dim {W X : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    [AddCommGroup X] [Module F2 X] [FiniteDimensional F2 X] (U L : Submodule F2 W)
    (D : W →ₗ[F2] W) (O : W →ₗ[F2] X) (h1 : ∀ p ∈ U, D p ∈ L) (h2 : ∀ p ∈ U, O (D p) = 0)
    (a2 : Module.finrank F2 (LinearMap.ker (D.domRestrict U)) ≤ 1)
    (a6 : Module.finrank F2 X ≤ Module.finrank F2 (LinearMap.range (O.domRestrict L)) + 1)
    (a7 : Module.finrank F2 L + 2 ≤ Module.finrank F2 U + Module.finrank F2 X) :
    ∀ f ∈ L, O f = 0 → ∃ p ∈ U, D p = f := by
  have a3 := LinearMap.finrank_range_add_finrank_ker (D.domRestrict U)
  have a5 := LinearMap.finrank_range_add_finrank_ker (O.domRestrict L)
  have b1 : LinearMap.range (D.domRestrict U) ≤ Submodule.map L.subtype
      (LinearMap.ker (O.domRestrict L)) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨D p.1, h1 _ p.2⟩, h2 _ p.2, rfl⟩
  have b2 := Submodule.finrank_map_subtype_eq L (LinearMap.ker (O.domRestrict L))
  have b3 := Submodule.eq_of_le_of_finrank_le b1 (by omega)
  intro f hf hO
  have : f ∈ LinearMap.range (D.domRestrict U) := by
    rw [b3]; exact ⟨⟨f, hf⟩, hO, rfl⟩
  obtain ⟨p, hp⟩ := this
  exact ⟨p.1, p.2, hp⟩

/-- **In the plane every flow has a potential.** -/
theorem potential (hc : S.Connected) (hp : S.Planar) {f : Sd Q → F2} (hf : S.Flow f 0) :
    ∃ p ∈ S.Bd, ∀ s, f s = p s + p s.nx := by
  obtain ⟨⟨q0⟩, hc⟩ := hc
  obtain ⟨n, c, hs, h1, h2, h3⟩ := hp
  -- the dimension of `Bd`
  have a1 : n ≤ Module.finrank F2 S.Bd := by
    let L : (Fin n → F2) →ₗ[F2] S.Bd :=
      { toFun := fun x => ⟨fun s => x (c s), fun s hs => by simp only [h1 s hs],
          fun s t hs => by simp only [h2 s t hs]⟩
        map_add' := fun x y => rfl
        map_smul' := fun x y => rfl }
    have hL : Function.Injective L := by
      intro x y hxy
      funext i
      obtain ⟨s, rfl⟩ := hs i
      exact congrFun (congrArg Subtype.val hxy) s
    have := LinearMap.finrank_le_finrank_of_injective hL
    simpa using this
  -- the kernel of the change on `Bd`
  have a2 : Module.finrank F2 (LinearMap.ker (chg.domRestrict S.Bd)) ≤ 1 := by
    let L : LinearMap.ker (chg.domRestrict S.Bd) →ₗ[F2] F2 :=
      { toFun := fun x => x.1.1 (q0, 0)
        map_add' := fun x y => rfl
        map_smul' := fun x y => rfl }
    have hL : Function.Injective L := by
      intro x y hxy
      have hker : ∀ z : LinearMap.ker (chg.domRestrict S.Bd), ∀ s,
          z.1.1 s = z.1.1 (q0, 0) := by
        intro z s
        have hz : chg.domRestrict S.Bd z.1 = 0 := LinearMap.mem_ker.1 z.2
        exact const_of (S := S) z.1.2 (fun s => congrFun hz s) (fun _ _ h => h) (hc q0 s.1) s.2 0
      apply Subtype.ext
      apply Subtype.ext
      funext s
      rw [hker x, hker y]; exact hxy
    have := LinearMap.finrank_le_finrank_of_injective hL
    simpa using this
  -- the dimension of `La`
  have a4 : Module.finrank F2 S.La ≤ S.links := by
    let I := {s : Sd Q // s.Even ∧ S.glue s ≠ none}
    let L : S.La →ₗ[F2] (I → F2) :=
      { toFun := fun x s => x.1 s.1
        map_add' := fun x y => rfl
        map_smul' := fun x y => rfl }
    have hL : Function.Injective L := by
      intro x y hxy
      apply Subtype.ext
      funext s
      rcases hg : S.glue s with _ | t
      · rw [x.2.1 s hg, y.2.1 s hg]
      · by_cases he : s.Even
        · exact congrFun hxy ⟨s, he, by rw [hg]; exact Option.some_ne_none _⟩
        · have h4 := S.symm _ _ hg
          have ht : t.Even := by
            by_contra ht; exact he ((S.parity _ _ hg).2 ht)
          have h5 := congrFun hxy ⟨t, ht, by rw [h4]; exact Option.some_ne_none _⟩
          rw [← x.2.2 s t hg, ← y.2.2 s t hg]; exact h5
    have h4 := LinearMap.finrank_le_finrank_of_injective hL
    rw [Module.finrank_fintype_fun_eq_card] at h4
    refine h4.trans (le_of_eq ?_)
    unfold links
    exact Fintype.card_subtype _
  -- the outflow on `La`
  have a6 : Module.finrank F2 (Q → F2) ≤
      Module.finrank F2 (LinearMap.range (out.domRestrict S.La)) + 1 := by
    have b1 : (⊤ : Submodule F2 (Q → F2)) ≤
        LinearMap.range (out.domRestrict S.La) ⊔ Submodule.span F2 {Pi.single q0 1} := by
      intro x _
      have b2 : x = ∑ q, x q • ((Pi.single q 1 : Q → F2) + Pi.single q0 1) +
          (∑ q, x q) • Pi.single q0 (1 : F2) := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        rw [add_assoc, ← add_smul, two_zero, zero_smul, add_zero]
        funext y
        simp [Finset.sum_apply, Pi.single_apply]
      rw [b2]
      refine Submodule.add_mem_sup (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      obtain ⟨g, hg, _⟩ := exists_flow (S := S) (fun _ _ h => h) (hc q q0)
      refine ⟨⟨g, hg.zero, hg.link⟩, ?_⟩
      funext y
      show ∑ i, g (y, i) = _
      rw [hg.sum y]
      simp [Pi.single_apply]
    have b3 := Submodule.finrank_mono b1
    rw [finrank_top] at b3
    have b4 := Submodule.finrank_add_le_finrank_add_finrank
      (LinearMap.range (out.domRestrict S.La))
      (Submodule.span F2 {(Pi.single q0 1 : Q → F2)})
    have b5 : Module.finrank F2 (Submodule.span F2 {(Pi.single q0 1 : Q → F2)}) ≤ 1 := by
      have := finrank_span_le_card (R := F2) ({(Pi.single q0 1 : Q → F2)} : Set (Q → F2))
      simpa using this
    omega
  -- compare
  have a7 : Module.finrank F2 S.La + 2 ≤ Module.finrank F2 S.Bd +
      Module.finrank F2 (Q → F2) := by
    rw [Module.finrank_fintype_fun_eq_card]; omega
  obtain ⟨p, hp, h⟩ := compare_dim S.Bd S.La chg out (by
      intro p hp
      constructor
      · intro s hs
        show p s + p s.nx = 0
        rw [hp.1 s hs, two_zero]
      · intro s t hs
        show p t + p t.nx = p s + p s.nx
        rw [hp.2 s t hs, hp.2 t s (S.symm _ _ hs), add_comm]) (by
      intro p _
      funext q
      show ∑ i, (p (q, i) + p (q, i + 1)) = 0
      rw [Finset.sum_add_distrib, Fin.sum_univ_four, Fin.sum_univ_four]
      have : ∀ a b c d : F2, a + b + c + d + (b + c + d + a) = 0 := by decide
      exact this _ _ _ _) a2 a6 a7 f ⟨hf.zero, hf.link⟩ (by funext q; exact hf.sum q)
  exact ⟨p, hp, fun s => (congrFun h s).symm⟩

end QuadComplex
end RightAngle
