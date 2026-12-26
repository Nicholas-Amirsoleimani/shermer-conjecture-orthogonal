module

public import Algorithm.Colr.Names

/-!
# `fill` and `core`

`Nm.fill_ok`: if every set between `Ks` and `Zs` has a track outside `Ks` with at most two conditions and
forbidden colors, `fill` extends a good coloring of `Ks` to a good coloring of `Zs` (`Occ.greedy` as a
function).  `Nm.core_ok`: every track of the `core` has at least three conditions, and every larger set has
a track outside the core with at most two.
-/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace Algorithm.Colr
open RightAngle

section
variable {V ι β : Type*} {O : Occ V ι β} {Adj : V → V → Prop} {T0 : Finset V} {D : Oc}
  {P : List (ℕ × ℕ)} {v : V → ℕ} {n : ι → ℕ} {bn : β → ℕ} {k : List Kd} {Zs : Finset V}
  {Z : List ℕ} {phi : List Col}

/-- Setting one entry of the table is `update` on the tracks of `T0`. -/
theorem Nm.clr_set {t : V} (N : Nm O Adj T0 D P v n bn) (ht : t ∈ T0) (hl : v t < phi.length) (c : Col) :
    ∀ u ∈ T0, clr (phi.set (v t) c) (v u) = Function.update (fun u => clr phi (v u)) t c u := by
  intro u hu
  by_cases h : u = t
  · subst h; rw [clr_set_self hl, Function.update_self]
  · rw [clr_set_ne fun e => h (N.v_inj _ hu _ ht e.symm), Function.update_of_ne h]

/-- `fill` extends a good coloring of `Ks` to `Zs`. -/
theorem Nm.fill_ok (N : Nm O Adj T0 D P v n bn) (hs : ∀ t u, Adj t u → Adj u t) (hi : ∀ t, ¬ Adj t t)
    {F : List (List Col)} {keep : List ℕ} {phi0 : List Col}
    {Ks Zs : Finset V} (hKZ : Ks ⊆ Zs) (hZ : Zs ⊆ T0)
    (h1 : Rl v keep Ks) (h2 : Rl v Z Zs) (hl : ∀ t ∈ T0, v t < phi0.length)
    (h0 : O.GoodOn Adj (KK k bn) Ks fun t => clr phi0 (v t))
    (hk : ∀ Y, Ks ⊆ Y → Y ⊆ Zs → Y ≠ Ks → ∃ t ∈ Y, t ∉ Ks ∧
      (Y.filter (Adj t)).card + (O.rel (KK k bn) Y t).card + (F.getD (v t) []).length ≤ 2) :
    O.GoodOn Adj (KK k bn) Zs (fun t => clr (fill P D k F keep phi0 Z) (v t)) ∧
    (∀ t ∈ Ks, clr (fill P D k F keep phi0 Z) (v t) = clr phi0 (v t)) ∧
    (∀ t ∈ Zs, t ∉ Ks → clr (fill P D k F keep phi0 Z) (v t) ∉ F.getD (v t) []) ∧
    (fill P D k F keep phi0 Z).length = phi0.length := by
  have H : ∀ (m : ℕ) (Z : List ℕ) (Zs : Finset V), (Zs \ Ks).card ≤ m → Ks ⊆ Zs → Zs ⊆ T0 → Rl v Z Zs →
      (∀ Y, Ks ⊆ Y → Y ⊆ Zs → Y ≠ Ks → ∃ t ∈ Y, t ∉ Ks ∧
        (Y.filter (Adj t)).card + (O.rel (KK k bn) Y t).card + (F.getD (v t) []).length ≤ 2) →
      ∀ f, f = ud (dn P D k F keep) (up P D k F keep) (fun _ => phi0) m Z →
      O.GoodOn Adj (KK k bn) Zs (fun t => clr f (v t)) ∧ (∀ t ∈ Ks, clr f (v t) = clr phi0 (v t)) ∧
      (∀ t ∈ Zs, t ∉ Ks → clr f (v t) ∉ F.getD (v t) []) ∧ f.length = phi0.length := by
    intro m
    induction m with
    | zero =>
      intro Z Zs hm hKZ hZ h2 hk f hf
      have : Zs = Ks := (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 hm))).antisymm hKZ
      subst this
      rw [ud_zero] at hf
      subst hf
      exact ⟨h0, fun _ _ => rfl, fun t ht h => absurd ht h, rfl⟩
    | succ m ih =>
      intro Z Zs hm hKZ hZ h2 hk f hf
      cases hp : pick P D k F keep Z with
      | none =>
        have : Zs = Ks := by
          by_contra hne
          obtain ⟨t, ht, htK, hc⟩ := hk Zs hKZ Subset.rfl hne
          refine pick_none.1 hp (v t) ((h2.2 _).2 ⟨t, ht, rfl⟩)
            (fun h => htK ((h1.mem_iff N.v_inj (hKZ.trans hZ) (hZ ht)).1 h)) ?_
          rwa [N.ct_eq hZ h2 (hZ ht)]
        subst this
        rw [ud_fix (dn_none hp) (up_none hp)] at hf
        subst hf
        exact ⟨h0, fun _ _ => rfl, fun t ht h => absurd ht h, rfl⟩
      | some x =>
        obtain ⟨hx, hxk, hc⟩ := pick_some hp
        obtain ⟨t, ht, rfl⟩ := (h2.2 x).1 hx
        have ht0 := hZ ht
        have htK : t ∉ Ks := fun h => hxk ((h1.2 _).2 ⟨t, h, rfl⟩)
        rw [N.ct_eq hZ h2 ht0] at hc
        rw [ud_succ, dn_some hp] at hf
        obtain ⟨i1, i2, i3, i4⟩ := ih (Z.erase (v t)) (Zs.erase t) (by
            have : (Zs.erase t \ Ks) = (Zs \ Ks).erase t := by
              ext u; simp only [mem_sdiff, mem_erase]; tauto
            rw [this, card_erase_of_mem (mem_sdiff.2 ⟨ht, htK⟩)]
            omega)
          (subset_erase.2 ⟨hKZ, htK⟩) ((erase_subset _ _).trans hZ)
          (h2.erase (fun a ha b hb => N.v_inj a (hZ ha) b (hZ hb)) ht)
          (fun Y y1 y2 y3 => hk Y y1 (y2.trans (erase_subset _ _)) y3) _ rfl
        generalize ud (dn P D k F keep) (up P D k F keep) (fun _ => phi0) m (Z.erase (v t)) = g
          at hf i1 i2 i3 i4
        have hset := N.clr_set ht0 (by rw [i4]; exact hl t ht0 : v t < g.length)
        obtain ⟨c, hcX, hg⟩ := O.step hs hi ht (F.getD (v t) []).toFinset i1
          ((Nat.add_le_add_left (List.toFinset_card_le _) _).trans hc)
        obtain ⟨c', -, hcF, hg', hu⟩ := up_some hp (phi := g) ⟨c, by
            have := hg.ne0 t ht
            rwa [Function.update_self] at this, fun h => hcX (List.mem_toFinset.2 h),
          (N.good_iff hZ h2).2 (hg.congr fun u hu => hset c u (hZ hu))⟩
        rw [hu] at hf
        subst hf
        have hne : ∀ u ∈ T0, u ≠ t → clr (g.set (v t) c') (v u) = clr g (v u) := fun u hu h => by
          rw [hset c' u hu, Function.update_of_ne h]
        refine ⟨(N.good_iff hZ h2).1 hg', fun u hu => ?_, fun u hu huK => ?_, by simpa using i4⟩
        · rw [hne u (hZ (hKZ hu)) fun e => htK (e ▸ hu), i2 u hu]
        · by_cases e : u = t
          · subst e
            rwa [hset c' u ht0, Function.update_self]
          · rw [hne u (hZ hu) e]
            exact i3 u (mem_erase.2 ⟨e, hu⟩) huK
  refine H Z.length Z Zs ?_ hKZ hZ h2 hk _ rfl
  rw [h2.card fun a ha b hb => N.v_inj a (hZ ha) b (hZ hb)]
  exact card_le_card sdiff_subset

/-- The core: at least three conditions on every track of it, and every larger set has a track with at
most two outside of it. -/
theorem Nm.core_ok (N : Nm O Adj T0 D P v n bn) (hZ : Zs ⊆ T0) (h : Rl v Z Zs) :
    ∃ Us ⊆ Zs, Rl v (core P D k Z) Us ∧
    (∀ t ∈ Us, 3 ≤ (Us.filter (Adj t)).card + (O.rel (KK k bn) Us t).card) ∧
    ∀ Y, Us ⊆ Y → Y ⊆ Zs → Y ≠ Us → ∃ t ∈ Y, t ∉ Us ∧
      (Y.filter (Adj t)).card + (O.rel (KK k bn) Y t).card ≤ 2 := by
  have H : ∀ (m : ℕ) (Z : List ℕ) (Zs : Finset V), Zs.card ≤ m → Zs ⊆ T0 → Rl v Z Zs →
      ∃ Us ⊆ Zs, Rl v ((dn P D k [] [])^[m] Z) Us ∧
      (∀ t ∈ Us, 3 ≤ (Us.filter (Adj t)).card + (O.rel (KK k bn) Us t).card) ∧
      ∀ Y, Us ⊆ Y → Y ⊆ Zs → Y ≠ Us → ∃ t ∈ Y, t ∉ Us ∧
        (Y.filter (Adj t)).card + (O.rel (KK k bn) Y t).card ≤ 2 := by
    intro m
    induction m with
    | zero =>
      intro Z Zs hm hZ h
      have : Zs = ∅ := card_eq_zero.1 (Nat.le_zero.1 hm)
      subst this
      exact ⟨∅, Subset.rfl, h, by simp, fun Y _ y2 y3 => absurd (subset_empty.1 y2) y3⟩
    | succ m ih =>
      intro Z Zs hm hZ h
      cases hp : pick P D k [] [] Z with
      | none =>
        refine ⟨Zs, Subset.rfl, ?_, fun t ht => ?_, fun Y y1 y2 y3 => absurd (y2.antisymm y1) y3⟩
        · rwa [Function.iterate_fixed (dn_none hp)]
        · have h1 := pick_none.1 hp (v t) ((h.2 _).2 ⟨t, ht, rfl⟩) (by simp)
          rw [N.ct_eq hZ h (hZ ht)] at h1
          simp only [List.getD_nil, List.length_nil] at h1
          omega
      | some x =>
        obtain ⟨hx, -, hc⟩ := pick_some hp
        obtain ⟨t, ht, rfl⟩ := (h.2 x).1 hx
        rw [N.ct_eq hZ h (hZ ht)] at hc
        rw [Function.iterate_succ_apply, dn_some hp]
        obtain ⟨Us, u1, u2, u3, u4⟩ := ih (Z.erase (v t)) (Zs.erase t)
          (by rw [card_erase_of_mem ht]; omega) ((erase_subset _ _).trans hZ)
          (h.erase (fun a ha b hb => N.v_inj a (hZ ha) b (hZ hb)) ht)
        refine ⟨Us, u1.trans (erase_subset _ _), u2, u3, fun Y y1 y2 y3 => ?_⟩
        by_cases htY : t ∈ Y
        · refine ⟨t, htY, fun h => (mem_erase.1 (u1 h)).1 rfl, ?_⟩
          exact (O.conds_mono Adj y2 _ t).trans ((Nat.le_add_right _ _).trans hc)
        · exact u4 Y y1 (subset_erase.2 ⟨y2, htY⟩) y3
  exact H Z.length Z Zs (h.card fun a ha b hb => N.v_inj a (hZ ha) b (hZ hb)).ge hZ h

end

end Algorithm.Colr
