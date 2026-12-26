module

public import Rooms.ModelBal
public import Rooms.Components
public import Rooms.Turn

/-! # From Theorem 3 to guards for a room in general position

A corner is named by an element of `W ⊕ W`: `inl E` = the black end of `E`, `inr E` = the white
end. -/

@[expose] public section

open RightAngle RightAngle.QuadComplex Finset

set_option linter.unusedSectionVars false

namespace Rooms
namespace Pos
variable {W : Type*} {c : Pos W} [Fintype W] [DecidableEq W] {σ : Equiv.Perm W}

namespace Model
variable (M : Model c σ)

theorem use_ne (hne : ∀ E, σ E ≠ E) (E : W) : ∃ s, M.use E = some s := by
  rcases h : M.use E with _ | s
  · exact absurd (M.use_none E h).1 (hne E)
  · exact ⟨s, rfl⟩

open Classical in
/-- Sum over the horizontal walls. -/
theorem sum_even (hne : ∀ E, σ E ≠ E) (g : W → ℤ) :
    ∑ s with M.C.glue s = none ∧ s.Even, g (M.cw s) = ∑ E, g E := by
  choose u hu using M.use_ne hne
  symm
  refine sum_bij (fun E _ => u E) ?_ ?_ ?_ ?_
  · intro E _
    obtain ⟨h1, h2, _⟩ := M.use_some E _ (hu E)
    simp only [mem_filter, mem_univ, true_and]; exact ⟨h2, h1⟩
  · intro E _ F _ h
    have h1 := (M.use_some E _ (hu E)).2.2.1
    have h2 := (M.use_some F _ (hu F)).2.2.1
    rw [← h1, ← h2]; exact congrArg _ h
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine ⟨M.cw s, mem_univ _, ?_⟩
    have := M.use_all s hs.2 hs.1
    rw [hu] at this; exact Option.some.inj this
  · intro E _
    rw [(M.use_some E _ (hu E)).2.2.1]

open Classical in
/-- Sum over the vertical walls: every wall is the side of exactly one quad. -/
theorem sum_odd (hne : ∀ E, σ E ≠ E) (g : W → ℤ) :
    ∑ s with M.C.glue s = none ∧ ¬ s.Even, g (M.cw s) = ∑ E, g E := by
  -- all odd sides, by the even side before; glued odd sides, by the partner
  have h1 : ∑ s with ¬ Sd.Even s, g (M.cw s) = ∑ s with Sd.Even s, g (M.cw s.nx) := by
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (nxE (Q := M.Q))]
    refine sum_congr rfl fun s _ => ?_
    change (if ¬ s.nx.Even then g (M.cw s.nx) else 0) = _
    simp only [even_nx, not_not]
  have h2 : ∑ s with M.C.glue s ≠ none ∧ ¬ Sd.Even s, g (M.cw s) =
      ∑ s with M.C.glue s ≠ none ∧ Sd.Even s, g (M.cw s.nx) := by
    rw [sum_filter, sum_filter, ← Equiv.sum_comp (mtE M.C)]
    refine sum_congr rfl fun s _ => ?_
    change (if M.C.glue (mt M.C s) ≠ none ∧ ¬ (mt M.C s).Even then g (M.cw (mt M.C s)) else 0) = _
    by_cases h : M.C.glue s = none
    · have : M.C.glue (mt M.C s) = none := by rw [mt_none h]; exact h
      simp [h, this]
    · have h3 := glued_mt h
      have h4 := even_mt h
      have h5 := (M.glue_cw _ _ (glue_mt h)).1
      simp only [h, h3, h4, h5, ne_eq, not_false_eq_true, true_and]
  have split : ∀ (p : Sd M.Q → Prop) (f : Sd M.Q → ℤ), ∑ s with p s, f s =
      ∑ s with M.C.glue s = none ∧ p s, f s + ∑ s with M.C.glue s ≠ none ∧ p s, f s := by
    intro p f
    rw [← sum_union]
    · congr 1; ext s; simp only [mem_filter, mem_univ, true_and, mem_union]; tauto
    · rw [disjoint_filter]; tauto
  have s1 : ∑ s with ¬ Sd.Even s, g (M.cw s) = ∑ s with M.C.glue s = none ∧ ¬ Sd.Even s, g (M.cw s) +
      ∑ s with M.C.glue s ≠ none ∧ ¬ Sd.Even s, g (M.cw s) := by
    convert split (fun s => ¬ Sd.Even s) (fun s => g (M.cw s))
  have s2 := split Sd.Even (fun s => g (M.cw s.nx))
  have h3 : ∑ s with M.C.glue s = none ∧ ¬ Sd.Even s, g (M.cw s) =
      ∑ s with M.C.glue s = none ∧ Sd.Even s, g (M.cw s.nx) := by linarith
  rw [h3]
  have h4 := M.sum_even hne (fun E => g (σ E))
  rw [Equiv.sum_comp σ g] at h4
  rw [← h4]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs
  rw [M.even_none hs.2 hs.1]

end Model

open Classical in
/-- What `component_ok` and `colouring_of_parts` need, for ANY model of a room in general position. -/
theorem Model.facts [Nonempty W] (M : Model c σ) (hL : c.Layout σ) {P : Type*} [Fintype P]
    {lam : W → P} (l0 : Function.Surjective lam) (l1 : ∀ E, lam (σ E) = lam E)
    (l2 : ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (σ x) ↔ p x) → (p E ↔ p F)) :
    Nonempty M.Q ∧ ∃ τ : P → ℤ,
      Dims.IsParts M.C (fun s => lam (M.cw s)) ∧ (∀ j, τ j = 1 ∨ τ j = -1) ∧
      (∀ j, ∑ s with M.C.glue s = none ∧ lam (M.cw s) = j,
        (1 - 2 * ((M.bal hL.ne).r s : ℤ)) = 4 * τ j) ∧
      (∀ s t, lam (M.cw s) = lam (M.cw t) → t.1 ∈ comp M.C s.1) ∧
      ∀ q, ∃ s : Sd M.Q, s.1 ∈ comp M.C q ∧ τ (lam (M.cw s)) = 1 := by
  have hne := hL.ne
  let B := M.bal hne
  let k : Sd M.Q → P := fun s => lam (M.cw s)
  have hNQ : Nonempty M.Q := by
    obtain ⟨E⟩ := ‹Nonempty W›
    obtain ⟨s, _⟩ := M.use_ne hne E; exact ⟨s.1⟩
  -- the highest horizontal edge of every polygon
  have htop : ∀ j : P, ∃ E, lam E = j ∧ ∀ F, lam F = j → c.YB F ≤ c.YB E := by
    intro j
    obtain ⟨E0, h0⟩ := l0 j
    obtain ⟨E, h1, h2⟩ := exists_max_image (univ.filter fun E => lam E = j) c.YB ⟨E0, by simp [h0]⟩
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact ⟨E, h1, h2⟩
  choose top ht1 ht2 using htop
  let τ : P → ℤ := fun j => if c.X (σ (top j)) < c.X (top j) then 1 else -1
  have hparts : Dims.IsParts M.C k := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      obtain ⟨E, rfl⟩ := l0 j
      obtain ⟨s, hs⟩ := M.use_ne hne E
      exact ⟨s, congrArg lam (M.use_some E s hs).2.2.1⟩
    · intro s hs
      by_cases h : s.Even
      · change lam _ = lam _; rw [M.even_none h hs, l1]
      · change lam _ = lam _; rw [M.odd_none s h hs]
    · intro s t hs
      change lam _ = lam _; rw [(M.glue_cw s t hs).2]
  have hturn : ∀ j, ∑ s with M.C.glue s = none ∧ k s = j, (1 - 2 * (B.r s : ℤ)) = 4 * τ j := by
    intro j
    have h1 : ∑ E with lam E = j, c.kap σ E = 4 * τ j := by
      have := hL.turning l1 l2 (E := top j) (fun F hF => ht2 j F (hF.trans (ht1 j)))
      rw [ht1] at this
      rw [this]; simp only [τ]; split_ifs <;> rfl
    rw [← h1]
    have e1 := M.sum_even hne (fun E => if lam E = j then 1 - 2 * (c.rB σ E : ℤ) else 0)
    have e2 := M.sum_odd hne (fun E => if lam E = j then 1 - 2 * (c.rW σ E : ℤ) else 0)
    have e3 : ∑ s with M.C.glue s = none ∧ k s = j, (1 - 2 * (B.r s : ℤ)) =
        ∑ s with M.C.glue s = none ∧ s.Even,
          (if lam (M.cw s) = j then 1 - 2 * (c.rB σ (M.cw s) : ℤ) else 0) +
        ∑ s with M.C.glue s = none ∧ ¬ s.Even,
          (if lam (M.cw s) = j then 1 - 2 * (c.rW σ (M.cw s) : ℤ) else 0) := by
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      change (if M.C.glue s = none ∧ lam (M.cw s) = j then 1 - 2 * (M.rf s : ℤ) else 0) = _
      by_cases h1 : M.C.glue s = none <;> by_cases h2 : s.Even <;> by_cases h3 : lam (M.cw s) = j
      · simp [h1, h2, h3, M.rf_even h2]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, M.rf_odd h2]
      all_goals simp [h1, h2, h3]
    rw [e3, e1, e2, ← Equiv.sum_comp σ (fun E => if lam E = j then 1 - 2 * (c.rW σ E : ℤ) else 0),
      ← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun E _ => ?_
    simp only [l1, kap]
    split_ifs
    · ring
    · rfl
  have hsep : ∀ s t, k s = k t → t.1 ∈ comp M.C s.1 := by
    intro s t h
    obtain ⟨k', h1, h2⟩ := M.label (Finset M.Q) (fun q => comp M.C q) (by
      intro s t hs
      refine (comp_eq ?_).symm
      have := comp_clo (S := M.C) s.1 s (by simp [hs]) (self_mem _)
      rwa [mt_some hs] at this)
    have h3 := l2 _ _ h (fun x => k' x = k' (M.cw s)) (fun x => by simp only [h1])
    have h4 : k' (M.cw t) = k' (M.cw s) := h3.1 rfl
    rw [h2, h2] at h4
    rw [← h4]; exact self_mem _
  have houter : ∀ q, ∃ s : Sd M.Q, s.1 ∈ comp M.C q ∧ τ (k s) = 1 := by
    intro q
    obtain ⟨s, h1, h2⟩ := exists_max_image (univ.filter fun s : Sd M.Q => s.1 ∈ comp M.C q)
      (fun s => c.YB (M.cw s)) ⟨(q, 0), by simp [self_mem]⟩
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    refine ⟨s, h1, ?_⟩
    -- the top of the polygon of `s` has the same height
    have h3 : top (k s) = M.cw s := by
      obtain ⟨u, hu⟩ := M.use_ne hne (top (k s))
      have h4 := (M.use_some _ _ hu).2.2.1
      have h5 : u.1 ∈ comp M.C q := by
        rw [← comp_eq h1]
        refine hsep s u ?_
        change _ = lam _
        rw [h4, ht1]
      have h6 := h2 u h5
      rw [h4] at h6
      exact hL.injY (le_antisymm h6 (ht2 _ _ rfl))
    obtain ⟨u, hu⟩ := M.use_ne hne (M.cw s)
    obtain ⟨u1, u2, u3, u4⟩ := M.use_some _ _ hu
    have h5 : u.1 ∈ comp M.C q := by
      rw [← comp_eq h1]
      refine hsep s u ?_
      change _ = lam _
      rw [u3]
    have h6 : c.X (σ (M.cw s)) < c.X (M.cw s) := by
      rw [← u4, ← u3]
      rcases even_cases u1 with e | e
      · exfalso
        have h7 := (M.good u.1).abr
        have h8 := (M.good u.1).floor
        have h9 := h2 (u.1, 2) h5
        rw [e] at u3 u4
        rw [nx0] at u4
        simp only [ccw, b, w] at h7
        rw [u4, u3, hL.hor] at h7
        rw [u4, u3] at h8
        nlinarith
      · rw [e]; exact (M.good u.1).ceil
    simp only [τ, h3, h6, ite_true]
  exact ⟨hNQ, τ, hparts, fun j => by simp only [τ]; split_ifs <;> simp, hturn, hsep, houter⟩

/-- The corner of the room at the first end of a side. -/
noncomputable def Model.cn (M : Model c σ) (s : Sd M.Q) : W ⊕ W := open Classical in
  if s.Even then .inl (M.cw s) else .inr (M.cw s)

theorem Model.cn_even (M : Model c σ) {s : Sd M.Q} (h : s.Even) : M.cn s = .inl (M.cw s) := ite_eq_left h
theorem Model.cn_odd (M : Model c σ) {s : Sd M.Q} (h : ¬ s.Even) : M.cn s = .inr (M.cw s) := ite_eq_right h

open Classical in
/-- The corners at which some quad has the color `x`. -/
noncomputable def Model.cls (M : Model c σ) (f : Sd M.Q → Col × Col) (x : Col) : Finset (W ⊕ W) :=
  univ.filter fun v => ∃ s, (M.cn s = v ∧ (f s).1 = x) ∨ (M.cn s.nx = v ∧ (f s).2 = x)

open Classical in
/-- The four classes together: every corner once, and once more for every break. -/
theorem Model.sum_cls (M : Model c σ) {f : Sd M.Q → Col × Col} (hf : M.C.IsColouring f) :
    ∑ x, (M.cls f x).card ≤ 2 * Fintype.card W + QuadComplex.breaks f := by
  obtain ⟨LB, LW, _, a2, a3, a4⟩ := M.colour f hf.glue (fun E => ((M.use E).map f).getD default)
    (fun E s hs => by simp [hs])
  -- one of the four colours is used at most a quarter of the time
  let G : Col → Finset (W ⊕ W) := fun x =>
    univ.filter fun v => Sum.elim (fun E => x ∈ LB E) (fun E => x ∈ LW E) v
  have hG : ∑ x, (G x).card = ∑ E, ((LB E).card + (LW E).card) := by
    simp only [G, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [sum_add_distrib, sum_add_distrib]
    have e : ∀ (s : Finset Col) (d : ∀ x, Decidable (x ∈ s)),
        ∑ x, @ite ℕ (x ∈ s) (d x) 1 0 = s.card := by
      intro s d; rw [← card_filter]; congr 1; ext x; simp
    congr 1
    · rw [sum_comm]; exact sum_congr rfl fun E _ => e _ _
    · rw [sum_comm]; exact sum_congr rfl fun E _ => e _ _
  refine le_trans (sum_le_sum fun x _ => card_le_card (t := G x) ?_) (hG.trans_le a4)
  intro v hv
  obtain ⟨s, h⟩ := (mem_filter.1 hv).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_cases he : s.Even
  · have he' : ¬ s.nx.Even := by rw [even_nx]; exact fun h1 => h1 he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Model.cn, he, ite_true, Sum.elim_inl]; exact (a2 s he).1
    · simp only [Model.cn, he', ite_false, Sum.elim_inr]; exact (a2 s he).2
  · have he' : s.nx.Even := by rw [even_nx]; exact he
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Model.cn, he, ite_false, Sum.elim_inr]; exact (a3 s he).1
    · simp only [Model.cn, he', ite_true, Sum.elim_inl]; exact (a3 s he).2

open Classical in
/-- Every generic point of the room lies in a good quad with a corner in the class of `x0`. -/
theorem Model.cls_see (M : Model c σ) {f : Sd M.Q → Col × Col} (hf : M.C.IsColouring f) (x0 : Col) :
    ∀ x, c.Gen x → ∑ E, cr (c.b E) (c.w (σ E)) x ≠ 0 →
      ∃ E A R L, c.Good E A R L ∧ InQuad (c.b E) (c.w A) (c.b R) (c.w L) x ∧
        (∀ y, c.Gen y → InQuad (c.b E) (c.w A) (c.b R) (c.w L) y →
          ∑ E, cr (c.b E) (c.w (σ E)) y ≠ 0) ∧
        (.inl E ∈ M.cls f x0 ∨ .inr A ∈ M.cls f x0 ∨ .inl R ∈ M.cls f x0 ∨ .inr L ∈ M.cls f x0) := by
  intro x hx hx1
  rw [M.tile x hx] at hx1
  obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero hx1
  have hq' : InQuad (c.b (M.cw (q, 0))) (c.w (M.cw (q, 1))) (c.b (M.cw (q, 2))) (c.w (M.cw (q, 3))) x := by
    by_contra h; simp [h] at hq
  refine ⟨_, _, _, _, M.good q, hq', ?_, ?_⟩
  · intro y hy hy1
    rw [M.tile y hy]
    refine ne_of_gt (lt_of_lt_of_le ?_ (single_le_sum (f := fun q => if InQuad (c.b (M.cw (q, 0)))
      (c.w (M.cw (q, 1))) (c.b (M.cw (q, 2))) (c.w (M.cw (q, 3))) y then (1 : ℤ) else 0)
      (fun q _ => by positivity) (mem_univ q)))
    simp [hy1]
  obtain ⟨i, hi⟩ := hf.all q x0
  have h5 : M.cn (q, i) ∈ M.cls f x0 ∨ M.cn (Sd.nx (q, i)) ∈ M.cls f x0 := by
    rcases hi with h | h
    · exact .inl (mem_filter.2 ⟨mem_univ _, (q, i), .inl ⟨rfl, h⟩⟩)
    · exact .inr (mem_filter.2 ⟨mem_univ _, (q, i), .inr ⟨rfl, h⟩⟩)
  have c0 : M.cn (q, 0) = .inl (M.cw (q, 0)) := M.cn_even (.inl rfl)
  have c1 : M.cn (q, 1) = .inr (M.cw (q, 1)) :=
    M.cn_odd (by change ¬ ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2); decide)
  have c2 : M.cn (q, 2) = .inl (M.cw (q, 2)) := M.cn_even (.inr rfl)
  have c3 : M.cn (q, 3) = .inr (M.cw (q, 3)) :=
    M.cn_odd (by change ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2); decide)
  have n1 : Sd.nx (q, (1 : Fin 4)) = (q, 2) := by simp only [Sd.nx, Prod.mk.injEq, true_and]; decide
  have n2 : Sd.nx (q, (2 : Fin 4)) = (q, 3) := by simp only [Sd.nx, Prod.mk.injEq, true_and]; decide
  rw [← c0, ← c1, ← c2, ← c3]
  rcases fin4 i with rfl | rfl | rfl | rfl
  · rw [nx0] at h5; tauto
  · rw [n1] at h5; tauto
  · rw [n2] at h5; tauto
  · rw [nx3] at h5; tauto

open Classical in
/-- **Guards for a room in general position.** `lam` names the polygons. -/
theorem Layout.guards (T3 : Theorem3Statement) [Nonempty W] (hL : c.Layout σ) {P : Type*} [Fintype P]
    {lam : W → P} (l0 : Function.Surjective lam) (l1 : ∀ E, lam (σ E) = lam E)
    (l2 : ∀ E F, lam E = lam F → ∀ p : W → Prop, (∀ x, p (σ x) ↔ p x) → (p E ↔ p F)) :
    ∃ G : Finset (W ⊕ W), 4 * G.card + 1 ≤ 2 * Fintype.card W + Fintype.card P ∧
      ∀ x, c.Gen x → ∑ E, cr (c.b E) (c.w (σ E)) x ≠ 0 →
        ∃ E A R L, c.Good E A R L ∧ InQuad (c.b E) (c.w A) (c.b R) (c.w L) x ∧
          (∀ y, c.Gen y → InQuad (c.b E) (c.w A) (c.b R) (c.w L) y →
            ∑ E, cr (c.b E) (c.w (σ E)) y ≠ 0) ∧
          (.inl E ∈ G ∨ .inr A ∈ G ∨ .inl R ∈ G ∨ .inr L ∈ G) := by
  obtain ⟨M⟩ := hL.cuttable.model
  have hne := hL.ne
  let B := M.bal hne
  let k : Sd M.Q → P := fun s => lam (M.cw s)
  have hNQ : Nonempty M.Q := by
    obtain ⟨E⟩ := ‹Nonempty W›
    obtain ⟨s, _⟩ := M.use_ne hne E; exact ⟨s.1⟩
  -- the highest horizontal edge of every polygon
  have htop : ∀ j : P, ∃ E, lam E = j ∧ ∀ F, lam F = j → c.YB F ≤ c.YB E := by
    intro j
    obtain ⟨E0, h0⟩ := l0 j
    obtain ⟨E, h1, h2⟩ := exists_max_image (univ.filter fun E => lam E = j) c.YB ⟨E0, by simp [h0]⟩
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact ⟨E, h1, h2⟩
  choose top ht1 ht2 using htop
  let τ : P → ℤ := fun j => if c.X (σ (top j)) < c.X (top j) then 1 else -1
  have hparts : Dims.IsParts M.C k := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      obtain ⟨E, rfl⟩ := l0 j
      obtain ⟨s, hs⟩ := M.use_ne hne E
      exact ⟨s, congrArg lam (M.use_some E s hs).2.2.1⟩
    · intro s hs
      by_cases h : s.Even
      · change lam _ = lam _; rw [M.even_none h hs, l1]
      · change lam _ = lam _; rw [M.odd_none s h hs]
    · intro s t hs
      change lam _ = lam _; rw [(M.glue_cw s t hs).2]
  have hturn : ∀ j, ∑ s with M.C.glue s = none ∧ k s = j, (1 - 2 * (B.r s : ℤ)) = 4 * τ j := by
    intro j
    have h1 : ∑ E with lam E = j, c.kap σ E = 4 * τ j := by
      have := hL.turning l1 l2 (E := top j) (fun F hF => ht2 j F (hF.trans (ht1 j)))
      rw [ht1] at this
      rw [this]; simp only [τ]; split_ifs <;> rfl
    rw [← h1]
    have e1 := M.sum_even hne (fun E => if lam E = j then 1 - 2 * (c.rB σ E : ℤ) else 0)
    have e2 := M.sum_odd hne (fun E => if lam E = j then 1 - 2 * (c.rW σ E : ℤ) else 0)
    have e3 : ∑ s with M.C.glue s = none ∧ k s = j, (1 - 2 * (B.r s : ℤ)) =
        ∑ s with M.C.glue s = none ∧ s.Even,
          (if lam (M.cw s) = j then 1 - 2 * (c.rB σ (M.cw s) : ℤ) else 0) +
        ∑ s with M.C.glue s = none ∧ ¬ s.Even,
          (if lam (M.cw s) = j then 1 - 2 * (c.rW σ (M.cw s) : ℤ) else 0) := by
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      change (if M.C.glue s = none ∧ lam (M.cw s) = j then 1 - 2 * (M.rf s : ℤ) else 0) = _
      by_cases h1 : M.C.glue s = none <;> by_cases h2 : s.Even <;> by_cases h3 : lam (M.cw s) = j
      · simp [h1, h2, h3, M.rf_even h2]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, M.rf_odd h2]
      all_goals simp [h1, h2, h3]
    rw [e3, e1, e2, ← Equiv.sum_comp σ (fun E => if lam E = j then 1 - 2 * (c.rW σ E : ℤ) else 0),
      ← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun E _ => ?_
    simp only [l1, kap]
    split_ifs
    · ring
    · rfl
  have hsep : ∀ s t, k s = k t → t.1 ∈ comp M.C s.1 := by
    intro s t h
    obtain ⟨k', h1, h2⟩ := M.label (Finset M.Q) (fun q => comp M.C q) (by
      intro s t hs
      refine (comp_eq ?_).symm
      have := comp_clo (S := M.C) s.1 s (by simp [hs]) (self_mem _)
      rwa [mt_some hs] at this)
    have h3 := l2 _ _ h (fun x => k' x = k' (M.cw s)) (fun x => by simp only [h1])
    have h4 : k' (M.cw t) = k' (M.cw s) := h3.1 rfl
    rw [h2, h2] at h4
    rw [← h4]; exact self_mem _
  have houter : ∀ q, ∃ s : Sd M.Q, s.1 ∈ comp M.C q ∧ τ (k s) = 1 := by
    intro q
    obtain ⟨s, h1, h2⟩ := exists_max_image (univ.filter fun s : Sd M.Q => s.1 ∈ comp M.C q)
      (fun s => c.YB (M.cw s)) ⟨(q, 0), by simp [self_mem]⟩
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    refine ⟨s, h1, ?_⟩
    -- the top of the polygon of `s` has the same height
    have h3 : top (k s) = M.cw s := by
      obtain ⟨u, hu⟩ := M.use_ne hne (top (k s))
      have h4 := (M.use_some _ _ hu).2.2.1
      have h5 : u.1 ∈ comp M.C q := by
        rw [← comp_eq h1]
        refine hsep s u ?_
        change _ = lam _
        rw [h4, ht1]
      have h6 := h2 u h5
      rw [h4] at h6
      exact hL.injY (le_antisymm h6 (ht2 _ _ rfl))
    obtain ⟨u, hu⟩ := M.use_ne hne (M.cw s)
    obtain ⟨u1, u2, u3, u4⟩ := M.use_some _ _ hu
    have h5 : u.1 ∈ comp M.C q := by
      rw [← comp_eq h1]
      refine hsep s u ?_
      change _ = lam _
      rw [u3]
    have h6 : c.X (σ (M.cw s)) < c.X (M.cw s) := by
      rw [← u4, ← u3]
      rcases even_cases u1 with e | e
      · exfalso
        have h7 := (M.good u.1).abr
        have h8 := (M.good u.1).floor
        have h9 := h2 (u.1, 2) h5
        rw [e] at u3 u4
        rw [nx0] at u4
        simp only [ccw, b, w] at h7
        rw [u4, u3, hL.hor] at h7
        rw [u4, u3] at h8
        nlinarith
      · rw [e]; exact (M.good u.1).ceil
    simp only [τ, h3, h6, ite_true]
  obtain ⟨f, hf, hbr⟩ := exists_colouring T3 B hparts (fun j => by simp only [τ]; split_ifs <;> simp)
    hturn hsep houter
  obtain ⟨LB, LW, _, a2, a3, a4⟩ := M.colour f hf.glue (fun E => ((M.use E).map f).getD default)
    (fun E s hs => by simp [hs])
  -- one of the four colours is used at most a quarter of the time
  let G : Col → Finset (W ⊕ W) := fun x =>
    univ.filter fun v => Sum.elim (fun E => x ∈ LB E) (fun E => x ∈ LW E) v
  have hG : ∑ x, (G x).card = ∑ E, ((LB E).card + (LW E).card) := by
    simp only [G, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [sum_add_distrib, sum_add_distrib]
    have e : ∀ (s : Finset Col) (d : ∀ x, Decidable (x ∈ s)),
        ∑ x, @ite ℕ (x ∈ s) (d x) 1 0 = s.card := by
      intro s d; rw [← card_filter]; congr 1; ext x; simp
    congr 1
    · rw [sum_comm]; exact sum_congr rfl fun E _ => e _ _
    · rw [sum_comm]; exact sum_congr rfl fun E _ => e _ _
  obtain ⟨x0, hx0⟩ : ∃ x, 4 * (G x).card ≤ ∑ x, (G x).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ x : Col, ∑ y, (G y).card < ∑ x : Col, 4 * (G x).card :=
      sum_lt_sum_of_nonempty univ_nonempty fun x _ => hcon x
    rw [sum_const, ← mul_sum] at h1
    have : (univ : Finset Col).card = 4 := by decide
    rw [this, smul_eq_mul] at h1
    exact lt_irrefl _ h1
  refine ⟨G x0, by omega, ?_⟩
  intro x hx hx1
  rw [M.tile x hx] at hx1
  obtain ⟨q, _, hq⟩ := exists_ne_zero_of_sum_ne_zero hx1
  have hq' : InQuad (c.b (M.cw (q, 0))) (c.w (M.cw (q, 1))) (c.b (M.cw (q, 2))) (c.w (M.cw (q, 3))) x := by
    by_contra h; simp [h] at hq
  refine ⟨_, _, _, _, M.good q, hq', ?_, ?_⟩
  · intro y hy hy1
    rw [M.tile y hy]
    refine ne_of_gt (lt_of_lt_of_le ?_ (single_le_sum (f := fun q => if InQuad (c.b (M.cw (q, 0)))
      (c.w (M.cw (q, 1))) (c.b (M.cw (q, 2))) (c.w (M.cw (q, 3))) y then (1 : ℤ) else 0)
      (fun q _ => by positivity) (mem_univ q)))
    simp [hy1]
  have m1 : ∀ E, .inl E ∈ G x0 ↔ x0 ∈ LB E := fun E => by simp [G]
  have m2 : ∀ E, .inr E ∈ G x0 ↔ x0 ∈ LW E := fun E => by simp [G]
  rw [m1, m2, m1, m2]
  have b0 := a2 (q, 0) (.inl rfl)
  have b2 := a2 (q, 2) (.inr rfl)
  have b1 := a3 (q, 1) (by simp only [Sd.Even]; decide)
  have b3 := a3 (q, 3) (by simp only [Sd.Even]; decide)
  rw [nx3] at b3
  rw [nx0] at b0
  change _ ∧ _ ∈ LB (M.cw (q, 2)) at b1
  change _ ∧ _ ∈ LW (M.cw (q, 3)) at b2
  obtain ⟨i, hi⟩ := hf.all q x0
  rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases hi with rfl | rfl <;> tauto

end Pos
end Rooms
