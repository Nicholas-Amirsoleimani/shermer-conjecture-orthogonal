module

public import RightAngle.Greedy

/-! # Counting crossings and ends (section 3, Lemmas 2 and 3)

`Sys` is what the counting needs to know about the tracks of a tree of quads. -/

@[expose] public section

open Finset Classical

noncomputable section

namespace RightAngle

/-- An abstract system of tracks. -/
structure Sys (V ι : Type*) where
  /-- the tracks -/
  T : Finset V
  /-- the tracks cross -/
  Adj : V → V → Prop
  /-- the exits, and the track of an exit -/
  E : Finset ι
  tr : ι → V
  /-- `cl t u`: the track `t` ends at a closed side, at its crossing with `u` -/
  cl : V → V → Prop
  /-- the crossing of `t` and `u` is a four-way -/
  fw : V → V → Prop
  symm : ∀ t u, Adj t u → Adj u t
  irrefl : ∀ t, ¬ Adj t t
  tr_mem : ∀ e ∈ E, tr e ∈ T
  adj_mem : ∀ t u, Adj t u → t ∈ T
  /-- the crossing graph is a forest -/
  sparse : ∀ Z ⊆ T, Z.Nonempty → ∑ t ∈ Z, (Z.filter (Adj t)).card + 2 ≤ 2 * Z.card
  /-- a track has two ends -/
  ends : ∀ t ∈ T, (E.filter fun e => tr e = t).card + (T.filter (cl t)).card ≤ 2
  cl_adj : ∀ t u, cl t u → Adj t u
  fw_adj : ∀ t u, fw t u → Adj t u
  adj_cl : ∀ t u, Adj t u → cl t u ∨ cl u t ∨ fw t u
  cl_asymm : ∀ t u, cl t u → ¬ cl u t
  fw_cl : ∀ t u, fw t u → ¬ cl t u
  fw_symm : ∀ t u, fw t u → fw u t
  /-- at most one four-way -/
  fw_unique : ∀ t u t' u', fw t u → fw t' u' → t' = t ∧ u' = u ∨ t' = u ∧ u' = t

namespace Sys
variable {V ι β : Type*} (S : Sys V ι)

/-- The exits as entries of the blocks `blk`. -/
def occ (blk : ι → β) : Occ V ι β := ⟨S.E, S.tr, blk⟩

/-- the number of crossings of `t` with tracks of `U` -/
def dg (U : Finset V) (t : V) : ℕ := (U.filter (S.Adj t)).card
/-- the number of open ends of `t` -/
def o (t : V) : ℕ := (S.E.filter fun e => S.tr e = t).card
/-- the number of closed ends of `t` at crossings with tracks of `U` -/
def clo (U : Finset V) (t : V) : ℕ := (U.filter (S.cl t)).card
/-- `w_U(t)` -/
def w (U : Finset V) (t : V) : ℕ := S.dg U t + S.o t
/-- twice the number of four-ways inside `U` -/
def X (U : Finset V) : ℕ := ∑ t ∈ U, (U.filter (S.fw t)).card

theorem dg_eq (U : Finset V) (t : V) :
    S.dg U t = S.clo U t + (U.filter fun u => S.cl u t).card + (U.filter (S.fw t)).card := by
  unfold dg clo
  rw [← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases S.adj_cl t u h2 with h | h | h <;> tauto
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨h1, S.cl_adj _ _ h2⟩
      · exact ⟨h1, S.symm _ _ (S.cl_adj _ _ h2)⟩
      · exact ⟨h1, S.fw_adj _ _ h2⟩
  · rw [Finset.disjoint_left]
    intro u hu
    simp only [mem_filter, mem_union] at hu ⊢
    rintro ⟨_, h⟩
    rcases hu with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact S.fw_cl _ _ h h'
    · exact S.fw_cl _ _ (S.fw_symm _ _ h) h'
  · rw [Finset.disjoint_left]
    intro u hu
    simp only [mem_filter] at hu ⊢
    rintro ⟨_, h⟩
    exact S.cl_asymm _ _ hu.2 h

theorem sum_dg (U : Finset V) : ∑ t ∈ U, S.dg U t = 2 * ∑ t ∈ U, S.clo U t + S.X U := by
  have h : ∑ t ∈ U, (U.filter fun u => S.cl u t).card = ∑ t ∈ U, S.clo U t := by
    simp only [clo, card_filter]
    exact Finset.sum_comm
  simp only [dg_eq, Finset.sum_add_distrib, h, X]
  ring

theorem sum_dg_le {U : Finset V} (hU : U ⊆ S.T) (hne : U.Nonempty) :
    ∑ t ∈ U, S.dg U t + 2 ≤ 2 * U.card := S.sparse U hU hne

theorem X_eq_zero {U : Finset V} (h : ∀ t ∈ U, ∀ u ∈ U, ¬ S.fw t u) : S.X U = 0 := by
  unfold X
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun u hu => h t ht u hu

theorem X_le_two (U : Finset V) : S.X U ≤ 2 := by
  by_cases h : ∀ t ∈ U, ∀ u ∈ U, ¬ S.fw t u
  · rw [S.X_eq_zero h]; norm_num
  push Not at h
  obtain ⟨a, _, b, _, hab⟩ := h
  have : S.X U = ((U ×ˢ U).filter fun p => S.fw p.1 p.2).card := by
    unfold X
    rw [card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun t _ => by rw [card_filter]
  rw [this]
  calc _ ≤ ({(a, b), (b, a)} : Finset (V × V)).card := by
        refine card_le_card ?_
        rintro ⟨t, u⟩ h
        have := S.fw_unique _ _ _ _ hab (mem_filter.1 h).2
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        exact this
    _ ≤ 2 := card_le_two

theorem clo_mono {U Z : Finset V} (h : U ⊆ Z) (t : V) : S.clo U t ≤ S.clo Z t :=
  card_le_card (filter_subset_filter _ h)

theorem dg_mono {U Z : Finset V} (h : U ⊆ Z) (t : V) : S.dg U t ≤ S.dg Z t :=
  card_le_card (filter_subset_filter _ h)

theorem o_add_clo {U : Finset V} (hU : U ⊆ S.T) {t : V} (ht : t ∈ U) : S.o t + S.clo U t ≤ 2 :=
  (Nat.add_le_add_left (S.clo_mono hU t) _).trans (S.ends t (hU ht))

theorem sum_o_add_clo {U : Finset V} (hU : U ⊆ S.T) :
    ∑ t ∈ U, S.o t + ∑ t ∈ U, S.clo U t ≤ 2 * U.card := by
  rw [← Finset.sum_add_distrib]
  calc _ ≤ ∑ t ∈ U, 2 := Finset.sum_le_sum fun t ht => S.o_add_clo hU ht
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Lemma 2** in one line. -/
theorem sum_w_le {U : Finset V} (hU : U ⊆ S.T) (hne : U.Nonempty) :
    2 * ∑ t ∈ U, S.w U t + 2 ≤ 6 * U.card + S.X U := by
  have h1 := S.sum_dg U
  have h2 := S.sum_dg_le hU hne
  have h3 := S.sum_o_add_clo hU
  simp only [w, Finset.sum_add_distrib]
  omega

/-- Lemma 2, first part: at most `3|U|`. -/
theorem sum_w_le' {U : Finset V} (hU : U ⊆ S.T) (hne : U.Nonempty) :
    ∑ t ∈ U, S.w U t ≤ 3 * U.card := by
  have h1 := S.sum_w_le hU hne
  have h2 := S.X_le_two U
  omega

/-- Without four-way in `U` some track has `w ≤ 2`. -/
theorem exists_w_le {U : Finset V} (hU : U ⊆ S.T) (hne : U.Nonempty)
    (h : ∀ t ∈ U, ∀ u ∈ U, ¬ S.fw t u) : ∃ t ∈ U, S.w U t ≤ 2 := by
  by_contra hc
  push Not at hc
  have h1 := S.sum_w_le hU hne
  rw [S.X_eq_zero h] at h1
  have h2 : ∑ t ∈ U, 3 ≤ ∑ t ∈ U, S.w U t := Finset.sum_le_sum fun t ht => hc t ht
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

/-- `U` is tight. -/
structure Tight (U : Finset V) : Prop where
  sub : U ⊆ S.T
  ne : U.Nonempty
  sum : 3 * U.card ≤ ∑ t ∈ U, S.w U t

variable {S}

theorem tight_of_forall {U : Finset V} (hU : U ⊆ S.T) (hne : U.Nonempty)
    (h : ∀ t ∈ U, 3 ≤ S.w U t) : S.Tight U := by
  refine ⟨hU, hne, ?_⟩
  have h2 : ∑ t ∈ U, 3 ≤ ∑ t ∈ U, S.w U t := Finset.sum_le_sum fun t ht => h t ht
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

namespace Tight
variable {U : Finset V} (h : S.Tight U)
include h

theorem w_eq (h3 : ∀ t ∈ U, 3 ≤ S.w U t) {t : V} (ht : t ∈ U) : S.w U t = 3 := by
  have h1 := S.sum_w_le' h.sub h.ne
  by_contra hc
  have : ∑ t ∈ U, 3 < ∑ t ∈ U, S.w U t :=
    Finset.sum_lt_sum (fun t ht => h3 t ht) ⟨t, ht, lt_of_le_of_ne (h3 t ht) (Ne.symm hc)⟩
  rw [Finset.sum_const, smul_eq_mul] at this
  omega

theorem sum_dg : ∑ t ∈ U, S.dg U t + 2 = 2 * U.card := by
  have h0 := h.sum
  have h1 := S.sum_dg U
  have h2 := S.sum_dg_le h.sub h.ne
  have h3 := S.sum_o_add_clo h.sub
  have h4 := S.X_le_two U
  simp only [w, Finset.sum_add_distrib] at h0
  omega

theorem exists_fw : ∃ a ∈ U, ∃ b ∈ U, S.fw a b := by
  by_contra hc
  push Not at hc
  have h0 := h.sum
  have h1 := S.sum_w_le h.sub h.ne
  rw [S.X_eq_zero hc] at h1
  omega

theorem o_add_clo {t : V} (ht : t ∈ U) : S.o t + S.clo U t = 2 := by
  have h0 := h.sum
  have h1 := S.sum_dg U
  have h2 := S.sum_dg_le h.sub h.ne
  have h4 := S.X_le_two U
  simp only [w, Finset.sum_add_distrib] at h0
  by_contra hc
  have : ∑ t ∈ U, (S.o t + S.clo U t) < ∑ t ∈ U, 2 :=
    Finset.sum_lt_sum (fun t ht => S.o_add_clo h.sub ht)
      ⟨t, ht, lt_of_le_of_ne (S.o_add_clo h.sub ht) hc⟩
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at this
  omega

/-- Every closed end of a track of `U` lies at a crossing with a track of `U`. -/
theorem cl_mem {t u : V} (ht : t ∈ U) (hu : S.cl t u) : u ∈ U := by
  have h1 := h.o_add_clo ht
  have h2 := S.ends t (h.sub ht)
  have h3 : S.clo U t = (S.T.filter (S.cl t)).card :=
    le_antisymm (S.clo_mono h.sub t) (by unfold o at h1; omega)
  have h4 : U.filter (S.cl t) = S.T.filter (S.cl t) :=
    eq_of_subset_of_card_le (filter_subset_filter _ h.sub) h3.ge
  have : u ∈ S.T.filter (S.cl t) :=
    mem_filter.2 ⟨S.adj_mem _ _ (S.symm _ _ (S.cl_adj _ _ hu)), hu⟩
  rw [← h4] at this
  exact (mem_filter.1 this).1

/-- A tight set is connected. -/
theorem conn {Z : Finset V} (hZ : Z ⊆ U) (hne : Z.Nonempty) (hZU : Z ≠ U) :
    ∃ t ∈ Z, ∃ u ∈ U, u ∉ Z ∧ S.Adj t u := by
  by_contra hc
  push Not at hc
  have hne' : (U \ Z).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h' => hZU (Subset.antisymm hZ h')
  have h1 := S.sum_dg_le (hZ.trans h.sub) hne
  have h2 := S.sum_dg_le (sdiff_subset.trans h.sub) hne'
  have h3 := h.sum_dg
  have h4 : ∑ t ∈ Z, S.dg U t = ∑ t ∈ Z, S.dg Z t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold dg
    congr 1
    ext u
    simp only [mem_filter]
    constructor
    · rintro ⟨h5, h6⟩
      by_contra h7
      exact hc t ht u h5 (fun h8 => h7 ⟨h8, h6⟩) h6
    · rintro ⟨h5, h6⟩
      exact ⟨hZ h5, h6⟩
  have h5 : ∑ t ∈ U \ Z, S.dg U t = ∑ t ∈ U \ Z, S.dg (U \ Z) t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [mem_sdiff] at ht
    unfold dg
    congr 1
    ext u
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨h5, h6⟩
      exact ⟨⟨h5, fun h7 => hc u h7 t ht.1 ht.2 (S.symm _ _ h6)⟩, h6⟩
    · rintro ⟨⟨h5, _⟩, h6⟩
      exact ⟨h5, h6⟩
  have h6 := Finset.sum_sdiff hZ (f := S.dg U)
  have h7 := card_sdiff_add_card_eq_card hZ
  omega

/-- **Lemma 3.** -/
theorem exists_w_le {Z : Finset V} (hUZ : U ⊆ Z) (hZ : Z ⊆ S.T) (hne : Z ≠ U) :
    ∃ t ∈ Z, t ∉ U ∧ S.w Z t ≤ 2 := by
  by_contra hc
  push Not at hc
  have hne' : (Z \ U).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h' => hne (Subset.antisymm h' hUZ)
  have h1 := S.sum_w_le' hZ (h.ne.mono hUZ)
  have h2 := h.sum
  have h3 : ∑ t ∈ Z \ U, 3 ≤ ∑ t ∈ Z \ U, S.w Z t :=
    Finset.sum_le_sum fun t ht => hc t (mem_sdiff.1 ht).1 (mem_sdiff.1 ht).2
  rw [Finset.sum_const, smul_eq_mul] at h3
  have h4 := Finset.sum_sdiff hUZ (f := S.w Z)
  have h5 := card_sdiff_add_card_eq_card hUZ
  have h6 : ∀ t ∈ U, S.w U t ≤ S.w Z t := fun t _ => Nat.add_le_add_right (S.dg_mono hUZ t) _
  -- no crossing between `U` and the rest
  have h7 : ∀ t ∈ U, ∀ u ∈ Z, u ∉ U → ¬ S.Adj t u := by
    intro t ht u hu huU htu
    have : S.w U t < S.w Z t := by
      refine Nat.add_lt_add_right (card_lt_card ?_) _
      refine (ssubset_iff_of_subset (filter_subset_filter _ hUZ)).2
        ⟨u, mem_filter.2 ⟨hu, htu⟩, fun h => huU (mem_filter.1 h).1⟩
    have := Finset.sum_lt_sum h6 ⟨t, ht, this⟩
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := h.exists_fw
  obtain ⟨t, ht, ht2⟩ := S.exists_w_le (sdiff_subset.trans hZ) hne' (by
    intro t ht u _ htu
    rcases S.fw_unique _ _ _ _ hab htu with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (mem_sdiff.1 ht).2 ha
    · exact (mem_sdiff.1 ht).2 hb)
  have ht' := mem_sdiff.1 ht
  have := hc t ht'.1 ht'.2
  have h8 : S.dg Z t = S.dg (Z \ U) t := by
    unfold dg
    congr 1
    ext u
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨h8, h9⟩
      exact ⟨⟨h8, fun h => h7 u h t ht'.1 ht'.2 (S.symm _ _ h9)⟩, h9⟩
    · rintro ⟨⟨h8, _⟩, h9⟩
      exact ⟨h8, h9⟩
  unfold w at this ht2
  omega

end Tight
end Sys
end RightAngle
