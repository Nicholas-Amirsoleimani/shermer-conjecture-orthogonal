module

public import Rooms.Balance
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Counting dimensions over Z/2

The first half (flows, `Bd`, `La`, `compare_dim`) is taken over from `RightAngle/Plane.lean` of the
folder rightangle (23 December 2026), cut into lemmas. New here:
* `parts_le`: a connected complex has at most `links - quads + 2` boundary parts;
* `potential`: if there are as many as that, every flow is the change of a function on the parts. -/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Rooms
namespace Dims
variable {Q : Type} [Fintype Q] (S : QuadComplex Q)

/-- `f` is a flow with the outflow `d q` at the quad `q`. -/
structure Flow (f : Sd Q → ZMod 2) (d : Q → ZMod 2) : Prop where
  zero : ∀ s, S.glue s = none → f s = 0
  link : ∀ s t, S.glue s = some t → f t = f s
  sum : ∀ q, ∑ i, f (q, i) = d q

variable {S}

theorem Flow.add {f g : Sd Q → ZMod 2} {d e : Q → ZMod 2} (h : Flow S f d) (h' : Flow S g e) :
    Flow S (fun s => f s + g s) fun q => d q + e q where
  zero s hs := by rw [h.zero s hs, h'.zero s hs, add_zero]
  link s t hs := by rw [h.link s t hs, h'.link s t hs]
  sum q := by rw [Finset.sum_add_distrib, h.sum, h'.sum]

/-- one link -/
theorem flow_link {s t : Sd Q} (h : S.glue s = some t) :
    Flow S (fun x => (if x = s then 1 else 0) + (if x = t then 1 else 0))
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
    (h : Relation.ReflTransGen r q q') : ∃ f, Flow S f (fun x => (if x = q then 1 else 0) +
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

theorem const_of {p : Sd Q → F2} (hp : p ∈ (Bd S)) (h0 : ∀ s, p s + p s.nx = 0) {r : Q → Q → Prop}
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

theorem finrank_ker_le (hc : S.Connected) :
    Module.finrank F2 (LinearMap.ker (chg.domRestrict (Bd S))) ≤ 1 := by
  obtain ⟨⟨q0⟩, hc⟩ := hc
  let L : LinearMap.ker (chg.domRestrict (Bd S)) →ₗ[F2] F2 :=
    { toFun := fun x => x.1.1 (q0, 0)
      map_add' := fun x y => rfl
      map_smul' := fun x y => rfl }
  have hL : Function.Injective L := by
    intro x y hxy
    have hker : ∀ z : LinearMap.ker (chg.domRestrict (Bd S)), ∀ s,
        z.1.1 s = z.1.1 (q0, 0) := by
      intro z s
      have hz : chg.domRestrict (Bd S) z.1 = 0 := LinearMap.mem_ker.1 z.2
      exact const_of (S := S) z.1.2 (fun s => congrFun hz s) (fun _ _ h => h) (hc q0 s.1) s.2 0
    apply Subtype.ext
    apply Subtype.ext
    funext s
    rw [hker x, hker y]; exact hxy
  have := LinearMap.finrank_le_finrank_of_injective hL
  simpa using this

theorem finrank_La_le  :
    Module.finrank F2 (La S) ≤ S.links := by
  let I := {s : Sd Q // s.Even ∧ S.glue s ≠ none}
  let L : (La S) →ₗ[F2] (I → F2) :=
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
  unfold QuadComplex.links
  exact Fintype.card_subtype _

theorem finrank_out_ge (hc : S.Connected) :
    Module.finrank F2 (Q → F2) ≤ Module.finrank F2 (LinearMap.range (out.domRestrict (La S))) + 1 := by
  obtain ⟨⟨q0⟩, hc⟩ := hc
  have b1 : (⊤ : Submodule F2 (Q → F2)) ≤
      LinearMap.range (out.domRestrict (La S)) ⊔ Submodule.span F2 {Pi.single q0 1} := by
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
    (LinearMap.range (out.domRestrict (La S)))
    (Submodule.span F2 {(Pi.single q0 1 : Q → F2)})
  have b5 : Module.finrank F2 (Submodule.span F2 {(Pi.single q0 1 : Q → F2)}) ≤ 1 := by
    have := finrank_span_le_card (R := F2) ({(Pi.single q0 1 : Q → F2)} : Set (Q → F2))
    simpa using this
  omega

theorem chg_mem {p : Sd Q → F2} (hp : p ∈ Bd S) : chg p ∈ La S := by
  constructor
  · intro s hs
    show p s + p s.nx = 0
    rw [hp.1 s hs, two_zero]
  · intro s t hs
    show p t + p t.nx = p s + p s.nx
    rw [hp.2 s t hs, hp.2 t s (S.symm _ _ hs), add_comm]

theorem out_chg (p : Sd Q → F2) : out (chg p) = 0 := by
  funext q
  show ∑ i, (p (q, i) + p (q, i + 1)) = 0
  rw [Finset.sum_add_distrib, Fin.sum_univ_four, Fin.sum_univ_four]
  have : ∀ a b c d : F2, a + b + c + d + (b + c + d + a) = 0 := by decide
  exact this _ _ _ _

variable (S) in
/-- The names of the boundary parts: constant along walls and across links. -/
structure IsParts {P : Type*} (c : Sd Q → P) : Prop where
  onto : Function.Surjective c
  wall : ∀ s, S.glue s = none → c s.nx = c s
  link : ∀ s t, S.glue s = some t → c t.nx = c s

variable {P : Type*} [Fintype P] {c : Sd Q → P}

/-- functions on the parts are functions on the sides -/
def pull (hc : IsParts S c) : (P → F2) →ₗ[F2] Bd S where
  toFun x := ⟨fun s => x (c s), fun s hs => by simp only [hc.wall s hs],
    fun s t hs => by simp only [hc.link s t hs]⟩
  map_add' x y := rfl
  map_smul' x y := rfl

theorem pull_inj (hc : IsParts S c) : Function.Injective (pull hc) := by
  intro x y hxy
  funext i
  obtain ⟨s, rfl⟩ := hc.onto i
  exact congrFun (congrArg Subtype.val hxy) s

theorem finrank_Bd_le (h : S.Connected) :
    Module.finrank F2 (Bd S) + Fintype.card Q ≤ S.links + 2 := by
  have a2 := finrank_ker_le h
  have a4 := finrank_La_le (S := S)
  have a6 := finrank_out_ge h
  have a3 := LinearMap.finrank_range_add_finrank_ker (chg.domRestrict (Bd S))
  have a5 := LinearMap.finrank_range_add_finrank_ker (out.domRestrict (La S))
  have b1 : LinearMap.range (chg.domRestrict (Bd S)) ≤ Submodule.map (La S).subtype
      (LinearMap.ker (out.domRestrict (La S))) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨chg p.1, chg_mem p.2⟩, out_chg _, rfl⟩
  have b2 := Submodule.finrank_map_subtype_eq (La S) (LinearMap.ker (out.domRestrict (La S)))
  have b3 := Submodule.finrank_mono b1
  rw [Module.finrank_fintype_fun_eq_card] at a6
  omega

/-- A connected complex has at most `links - quads + 2` boundary parts. -/
theorem parts_le (h : S.Connected) (hc : IsParts S c) :
    Fintype.card P + Fintype.card Q ≤ S.links + 2 := by
  have h1 := LinearMap.finrank_le_finrank_of_injective (pull_inj hc)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have := finrank_Bd_le h
  omega

/-- **In the plane every flow has a potential.** -/
theorem potential (h : S.Connected) (hc : IsParts S c)
    (hp : S.links + 2 ≤ Fintype.card P + Fintype.card Q) {f : Sd Q → F2} (hf : Flow S f 0) :
    ∃ g : P → F2, ∀ s, f s = g (c s) + g (c s.nx) := by
  have h1 := LinearMap.finrank_range_of_inj (pull_inj hc)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := finrank_Bd_le h
  have h0 := Submodule.finrank_le (LinearMap.range (pull hc))
  have h3 : LinearMap.range (pull hc) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm h0 (by omega))
  obtain ⟨p, hp, h⟩ := compare_dim (Bd S) (La S) chg out (fun p hp => chg_mem hp)
    (fun p _ => out_chg p) (finrank_ker_le h) (finrank_out_ge h) (by
      rw [Module.finrank_fintype_fun_eq_card]
      have := finrank_La_le (S := S)
      omega) f ⟨hf.zero, hf.link⟩ (by funext q; exact hf.sum q)
  have h4 : (⟨p, hp⟩ : Bd S) ∈ LinearMap.range (pull hc) := by rw [h3]; trivial
  obtain ⟨g, hg⟩ := h4
  refine ⟨g, fun s => ?_⟩
  have h5 : ∀ s, g (c s) = p s := fun s => congrFun (congrArg Subtype.val hg) s
  rw [h5, h5]
  exact (congrFun h s).symm

end Dims
end Rooms
