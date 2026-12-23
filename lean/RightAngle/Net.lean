module

public import RightAngle.Signed

/-! # Lemma 4 and the induction, for abstract pieces

A *net*: pieces `N` (the regions and every single straight quad), each with its sides `E`; `lk`
links sides in pairs (`lk p = p`: no link). A link costs `1 + <g_p, g_q>`. The piece that is taken
out is one whose removal leaves the rest connected, so there is only one part `R`; for (beta) the
part `R'` is `R` with one more link. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
variable {N E : Type*} [Fintype N] [Fintype E]

structure Net (nd : E → N) where
  X : Finset N
  lk : E → E
  inv : ∀ p, lk (lk p) = p
  mem : ∀ p, lk p ≠ p → nd p ∈ X

namespace Net
variable {nd : E → N} (M : Net nd)

/-- `A` is connected by links. -/
def Conn (A : Finset N) : Prop :=
  ∀ Z ⊆ A, Z.Nonempty → Z ≠ A → ∃ p, nd p ∈ Z ∧ nd (M.lk p) ∈ A ∧ nd (M.lk p) ∉ Z

/-- The sides `a, b` are linked to each other or both linked to pieces of `A`. -/
def Joined (A : Finset N) (a b : E) : Prop :=
  M.lk a = b ∨ (M.lk a ≠ a ∧ M.lk b ≠ b ∧ nd (M.lk a) ∈ A ∧ nd (M.lk b) ∈ A)

/-- No crossing at the pieces of kind (T); `ord K` is the order of the exits of `K`. -/
def NoCross (tree : N → Prop) (ord : N → List E) : Prop :=
  ∀ K, tree K → ∀ a c b d, [a, c, b, d].Sublist (ord K) → ∀ A ⊆ M.X, ∀ B ⊆ M.X, Disjoint A B →
    K ∉ A → K ∉ B → M.Conn A → M.Conn B → M.Joined A a b → M.Joined B c d → False

/-- `1 + <g_p, g_q>` for a linked side, 0 for the others -/
def tm (g : E → SP) (p : E) : ℤ := if M.lk p = p then 0 else 1 + ip (g p) (g (M.lk p))

/-- twice the cost of a painting -/
def cost (c : N → ℕ) (g : E → SP) : ℤ := 2 * ∑ K ∈ M.X, (c K : ℤ) + ∑ p, M.tm g p

/-- the linked sides -/
def Lk : Finset E := univ.filter fun p => M.lk p ≠ p

/-- twice `h` -/
def bound (h : N → ℤ) : ℤ := 2 * ∑ K ∈ M.X, h K + M.Lk.card - 2 * M.X.card + 2

theorem lk_ne {p : E} (h : M.lk p ≠ p) : M.lk (M.lk p) ≠ M.lk p := by
  rw [M.inv]; exact fun h' => h h'.symm

theorem mem' {p : E} (h : M.lk p ≠ p) : nd (M.lk p) ∈ M.X := M.mem _ (M.lk_ne h)

/-- Take out the piece `K`. -/
def del (K : N) : Net nd where
  X := M.X.erase K
  lk p := if nd p = K ∨ nd (M.lk p) = K then p else M.lk p
  inv p := by
    by_cases h : nd p = K ∨ nd (M.lk p) = K
    · simp [h]
    · have h' : ¬ (nd (M.lk p) = K ∨ nd (M.lk (M.lk p)) = K) := by rw [M.inv]; tauto
      rw [ite_eq_right h, ite_eq_right h', M.inv]
  mem p hp := by
    by_cases h : nd p = K ∨ nd (M.lk p) = K
    · simp [h] at hp
    · rw [ite_eq_right h] at hp
      exact mem_erase.2 ⟨fun h' => h (Or.inl h'), M.mem p hp⟩

/-- One more link, between two sides `u, v` which have none. -/
def add (u v : E) (huv : u ≠ v) (hu : M.lk u = u) (hv : M.lk v = v) (mu : nd u ∈ M.X)
    (mv : nd v ∈ M.X) : Net nd where
  X := M.X
  lk p := if p = u then v else if p = v then u else M.lk p
  inv p := by
    by_cases h1 : p = u
    · subst h1; simp [huv.symm]
    · by_cases h2 : p = v
      · subst h2; simp [h1]
      · have h3 : M.lk p ≠ u := fun h => h1 (by rw [← M.inv p, h, hu])
        have h4 : M.lk p ≠ v := fun h => h2 (by rw [← M.inv p, h, hv])
        simp [h1, h2, h3, h4, M.inv]
  mem p hp := by
    by_cases h1 : p = u
    · rw [h1]; exact mu
    · by_cases h2 : p = v
      · rw [h2]; exact mv
      · simp only [h1, h2, ite_false] at hp; exact M.mem p hp

theorem Conn.union {M : Net nd} {A : Finset N} (h : M.Conn A) {p : E} (hp : nd p ∈ A) :
    M.Conn (insert (nd (M.lk p)) A) := by
  intro Z hZ hne hZA
  by_cases h1 : nd (M.lk p) ∈ A
  · rw [insert_eq_of_mem h1] at hZ hZA ⊢
    exact h Z hZ hne hZA
  by_cases h2 : nd (M.lk p) ∈ Z
  · by_cases h3 : (Z.erase (nd (M.lk p))).Nonempty
    · have h4 : Z.erase (nd (M.lk p)) ⊆ A := by
        intro x hx
        rw [mem_erase] at hx
        exact (mem_insert.1 (hZ hx.2)).resolve_left hx.1
      have h5 : Z.erase (nd (M.lk p)) ≠ A := by
        rintro h6
        apply hZA
        rw [← h6, insert_erase h2]
      obtain ⟨q, q1, q2, q3⟩ := h _ h4 h3 h5
      exact ⟨q, (mem_erase.1 q1).2, mem_insert_of_mem q2, fun h6 =>
        q3 (mem_erase.2 ⟨fun h7 => h1 (h7 ▸ q2), h6⟩)⟩
    · rw [not_nonempty_iff_eq_empty] at h3
      refine ⟨M.lk p, h2, by rw [M.inv]; exact mem_insert_of_mem hp, ?_⟩
      rw [M.inv]
      intro h6
      have : nd p ∈ Z.erase (nd (M.lk p)) := mem_erase.2 ⟨fun h7 => h1 (h7 ▸ hp), h6⟩
      rw [h3] at this
      exact absurd this (notMem_empty _)
  · have h4 : Z ⊆ A := fun x hx => (mem_insert.1 (hZ hx)).resolve_left (fun h6 => h2 (h6 ▸ hx))
    by_cases h5 : Z = A
    · subst h5
      exact ⟨p, hp, mem_insert_self _ _, h2⟩
    · obtain ⟨q, q1, q2, q3⟩ := h _ h4 hne h5
      exact ⟨q, q1, mem_insert_of_mem q2, q3⟩

/-- A connected net with two or more pieces has a piece whose removal leaves it connected. -/
theorem exists_end {M : Net nd} (h : M.Conn M.X) (hne : M.X.Nonempty) :
    ∃ K ∈ M.X, M.Conn (M.X.erase K) := by
  obtain ⟨x, hx⟩ := hne
  by_cases h1 : M.X = {x}
  · refine ⟨x, hx, ?_⟩
    rw [h1]
    intro Z hZ hne _
    obtain ⟨z, hz⟩ := hne
    simpa using hZ hz
  -- a connected proper part with as many pieces as possible
  have hs : ((M.X.powerset.filter fun Y => M.Conn Y ∧ Y.Nonempty ∧ Y ≠ M.X)).Nonempty := by
    refine ⟨{x}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hx), ?_,
      singleton_nonempty _, fun h2 => h1 h2.symm⟩⟩
    intro Z hZ hne hZx
    rcases Finset.subset_singleton_iff.1 hZ with h2 | h2
    · exact absurd h2 hne.ne_empty
    · exact absurd h2 hZx
  obtain ⟨Y, hY, hmax⟩ := exists_max_image _ Finset.card hs
  rw [mem_filter, mem_powerset] at hY
  obtain ⟨hYX, hYc, hYn, hYne⟩ := hY
  obtain ⟨p, p1, p2, p3⟩ := h Y hYX hYn hYne
  have h2 : insert (nd (M.lk p)) Y = M.X := by
    by_contra h3
    have := hmax (insert (nd (M.lk p)) Y) (mem_filter.2 ⟨mem_powerset.2
      (insert_subset p2 hYX), hYc.union p1, insert_nonempty _ _, h3⟩)
    rw [card_insert_of_notMem p3] at this
    omega
  refine ⟨nd (M.lk p), p2, ?_⟩
  rw [← h2, erase_insert p3]
  exact hYc

/-! ## The condition "no crossing" passes to the smaller nets -/

section Smaller
variable {M} {K : N}

theorem del_lk {p : E} (h1 : nd p ≠ K) (h2 : nd (M.lk p) ≠ K) : (M.del K).lk p = M.lk p := by
  simp [del, h1, h2]

theorem del_lk_ne {p : E} (h : (M.del K).lk p ≠ p) : (M.del K).lk p = M.lk p := by
  by_cases h1 : nd p = K ∨ nd (M.lk p) = K
  · simp [del, h1] at h
  · simp [del, h1]

theorem del_conn {A : Finset N} (h : (M.del K).Conn A) : M.Conn A := by
  intro Z hZ hne hZA
  obtain ⟨p, p1, p2, p3⟩ := h Z hZ hne hZA
  have h1 : (M.del K).lk p ≠ p := fun h2 => p3 (by rw [h2]; exact p1)
  rw [del_lk_ne h1] at p2 p3
  exact ⟨p, p1, p2, p3⟩

theorem conn_del {A : Finset N} (hA : K ∉ A) (h : M.Conn A) : (M.del K).Conn A := by
  intro Z hZ hne hZA
  obtain ⟨p, p1, p2, p3⟩ := h Z hZ hne hZA
  refine ⟨p, p1, ?_⟩
  rw [del_lk (fun h2 => hA (by rw [← h2]; exact hZ p1)) (fun h2 => hA (by rw [← h2]; exact p2))]
  exact ⟨p2, p3⟩

variable {u v : E} (huv : u ≠ v) (hu : (M.del K).lk u = u) (hv : (M.del K).lk v = v)
  (mu : nd u ∈ (M.del K).X) (mv : nd v ∈ (M.del K).X)

/-- `R'`: the piece `K` is taken out, the sides `u, v` which were linked to `K` are linked. -/
theorem noCross_add {tree : N → Prop} {ord : N → List E} (h : M.NoCross tree ord)
    (hord : ∀ K, ∀ p ∈ ord K, nd p = K) (hnod : ∀ K, (ord K).Nodup) (hKX : K ∈ M.X)
    (hlu : nd (M.lk u) = K) (hlv : nd (M.lk v) = K) :
    ((M.del K).add u v huv hu hv mu mv).NoCross tree ord := by
  set R := (M.del K).add u v huv hu hv mu mv with hR
  have uK : nd u ≠ K := (mem_erase.1 mu).1
  have vK : nd v ≠ K := (mem_erase.1 mv).1
  have Ru : R.lk u = v := by simp [hR, add]
  have Rv : R.lk v = u := by simp [hR, add, huv.symm]
  have Ro : ∀ p, p ≠ u → p ≠ v → R.lk p = (M.del K).lk p := by
    intro p h1 h2; simp [hR, add, h1, h2]
  have lu : M.lk u ≠ u := fun h' => uK (by rw [← h']; exact hlu)
  have lv : M.lk v ≠ v := fun h' => vK (by rw [← h']; exact hlv)
  -- a set that is connected in R' is connected in M, perhaps with K
  have key : ∀ A, K ∉ A → R.Conn A → M.Conn A ∨ (nd u ∈ A ∧ nd v ∈ A ∧ M.Conn (insert K A)) := by
    intro A hKA hA
    by_cases hc : nd u ∈ A ∧ nd v ∈ A
    · right
      refine ⟨hc.1, hc.2, ?_⟩
      have h0 : ∀ Z ⊆ A, Z.Nonempty → Z ≠ A →
          (∃ p, nd p ∈ Z ∧ nd (M.lk p) ∈ A ∧ nd (M.lk p) ∉ Z) ∨
            (nd u ∈ Z ∧ nd v ∉ Z) ∨ (nd v ∈ Z ∧ nd u ∉ Z) := by
        intro Z hZ hne hZA
        obtain ⟨p, p1, p2, p3⟩ := hA Z hZ hne hZA
        by_cases h1 : p = u
        · subst h1; rw [Ru] at p3; exact Or.inr (Or.inl ⟨p1, p3⟩)
        by_cases h2 : p = v
        · subst h2; rw [Rv] at p3; exact Or.inr (Or.inr ⟨p1, p3⟩)
        rw [Ro p h1 h2] at p2 p3
        have h3 : (M.del K).lk p ≠ p := fun h2 => p3 (by rw [h2]; exact p1)
        rw [del_lk_ne h3] at p2 p3
        exact Or.inl ⟨p, p1, p2, p3⟩
      intro Z hZ hne hZA
      by_cases hK : K ∈ Z
      · -- K in Z
        by_cases h1 : nd u ∈ Z
        · by_cases h2 : nd v ∈ Z
          · have h3 : Z.erase K ⊆ A := fun x hx =>
              (mem_insert.1 (hZ (mem_erase.1 hx).2)).resolve_left (mem_erase.1 hx).1
            have h4 : Z.erase K ≠ A := fun h5 => hZA (by rw [← h5, insert_erase hK])
            have e1 : nd u ∈ Z.erase K := mem_erase.2 ⟨uK, h1⟩
            have e2 : nd v ∈ Z.erase K := mem_erase.2 ⟨vK, h2⟩
            rcases h0 _ h3 ⟨_, e1⟩ h4 with ⟨p, p1, p2, p3⟩ | h5 | h5
            · exact ⟨p, (mem_erase.1 p1).2, mem_insert_of_mem p2, fun h6 =>
                p3 (mem_erase.2 ⟨fun h7 => hKA (h7 ▸ p2), h6⟩)⟩
            · exact absurd e2 h5.2
            · exact absurd e1 h5.2
          · exact ⟨M.lk v, by rw [hlv]; exact hK, by rw [M.inv]; exact mem_insert_of_mem hc.2,
              by rw [M.inv]; exact h2⟩
        · exact ⟨M.lk u, by rw [hlu]; exact hK, by rw [M.inv]; exact mem_insert_of_mem hc.1,
            by rw [M.inv]; exact h1⟩
      · have h3 : Z ⊆ A := fun x hx =>
          (mem_insert.1 (hZ hx)).resolve_left (fun h4 => hK (h4 ▸ hx))
        by_cases h1 : nd u ∈ Z
        · exact ⟨u, h1, by rw [hlu]; exact mem_insert_self _ _, by rw [hlu]; exact hK⟩
        by_cases h2 : nd v ∈ Z
        · exact ⟨v, h2, by rw [hlv]; exact mem_insert_self _ _, by rw [hlv]; exact hK⟩
        have h4 : Z ≠ A := fun h5 => h1 (h5 ▸ hc.1)
        rcases h0 _ h3 hne h4 with ⟨p, p1, p2, p3⟩ | h5 | h5
        · exact ⟨p, p1, mem_insert_of_mem p2, p3⟩
        · exact absurd h5.1 h1
        · exact absurd h5.1 h2
    · left
      intro Z hZ hne hZA
      obtain ⟨p, p1, p2, p3⟩ := hA Z hZ hne hZA
      by_cases h1 : p = u
      · subst h1; rw [Ru] at p2; exact absurd ⟨hZ p1, p2⟩ hc
      by_cases h2 : p = v
      · subst h2; rw [Rv] at p2; exact absurd ⟨p2, hZ p1⟩ hc
      rw [Ro p h1 h2] at p2 p3
      have h3 : (M.del K).lk p ≠ p := fun h2 => p3 (by rw [h2]; exact p1)
      rw [del_lk_ne h3] at p2 p3
      exact ⟨p, p1, p2, p3⟩
  -- every pair joined in R' is joined in M by a set which contains K only if the new link is used
  have hKs : M.Conn {K} := by
    intro Z hZ hne hZx
    rcases Finset.subset_singleton_iff.1 hZ with h2 | h2
    · exact absurd h2 hne.ne_empty
    · exact absurd h2 hZx
  have key2 : ∀ (A : Finset N) (a b : E) (K2 : N), K2 ∉ A → K2 ≠ K → K ∉ A → nd a = K2 →
      nd b = K2 → a ≠ b → R.Conn A → R.Joined A a b →
      ∃ A', M.Conn A' ∧ M.Joined A' a b ∧ K2 ∉ A' ∧
        (A' ⊆ A ∨ (A' ⊆ insert K A ∧ (nd u ∈ A ∨ nd u = K2) ∧ (nd v ∈ A ∨ nd v = K2) ∧
          (nd u ∈ A ∨ nd v ∈ A ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)))) := by
    intro A a b K2 hK2 hK2K hKA ha hb hab hA hj
    by_cases hx : (a = u ∨ a = v) ∨ (b = u ∨ b = v)
    · -- one of the two sides is an end of the new link
      by_cases hboth : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · refine ⟨{K}, hKs, Or.inr ?_, by simpa using hK2K, Or.inr ⟨by simp, ?_, ?_, Or.inr (Or.inr hboth)⟩⟩
        · rcases hboth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hlu, hlv, lu, lv]
        · rcases hboth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb]
        · rcases hboth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb]
      · -- then the link leads into A
        have hj' : R.lk a ≠ a ∧ R.lk b ≠ b ∧ nd (R.lk a) ∈ A ∧ nd (R.lk b) ∈ A := by
          rcases hj with hj | hj
          · exfalso
            rcases hx with (rfl | rfl) | (rfl | rfl)
            · rw [Ru] at hj; exact hboth (Or.inl ⟨rfl, hj.symm⟩)
            · rw [Rv] at hj; exact hboth (Or.inr ⟨rfl, hj.symm⟩)
            · have : a = v := by rw [← R.inv a, hj, Ru]
              exact hboth (Or.inr ⟨this, rfl⟩)
            · have : a = u := by rw [← R.inv a, hj, Rv]
              exact hboth (Or.inl ⟨this, rfl⟩)
          · exact hj
        obtain ⟨j1, j2, j3, j4⟩ := hj'
        -- the set A is connected in M, since not both u and v lie in it
        have huvA : (nd u ∈ A ∧ nd v = K2) ∨ (nd v ∈ A ∧ nd u = K2) := by
          rcases hx with (rfl | rfl) | (rfl | rfl)
          · rw [Ru] at j3; exact Or.inr ⟨j3, ha⟩
          · rw [Rv] at j3; exact Or.inl ⟨j3, ha⟩
          · rw [Ru] at j4; exact Or.inr ⟨j4, hb⟩
          · rw [Rv] at j4; exact Or.inl ⟨j4, hb⟩
        have hAM : M.Conn A := by
          rcases key A hKA hA with h1 | ⟨h1, h2, _⟩
          · exact h1
          · rcases huvA with ⟨_, h3⟩ | ⟨_, h3⟩
            · exact absurd (h3 ▸ h2) hK2
            · exact absurd (h3 ▸ h1) hK2
        have hAK : M.Conn (insert K A) := by
          rcases huvA with ⟨h3, _⟩ | ⟨h3, _⟩
          · have := hAM.union h3; rwa [hlu] at this
          · have := hAM.union h3; rwa [hlv] at this
        have side : ∀ x, nd x = K2 → R.lk x ≠ x → nd (R.lk x) ∈ A →
            M.lk x ≠ x ∧ nd (M.lk x) ∈ insert K A := by
          intro x hx1 hx2 hx3
          by_cases h1 : x = u
          · subst h1; exact ⟨lu, by rw [hlu]; exact mem_insert_self _ _⟩
          by_cases h2 : x = v
          · subst h2; exact ⟨lv, by rw [hlv]; exact mem_insert_self _ _⟩
          rw [Ro x h1 h2] at hx2 hx3
          have h3 := del_lk_ne hx2
          rw [h3] at hx2 hx3
          exact ⟨hx2, mem_insert_of_mem hx3⟩
        refine ⟨insert K A, hAK, Or.inr ⟨(side a ha j1 j3).1, (side b hb j2 j4).1,
          (side a ha j1 j3).2, (side b hb j2 j4).2⟩, ?_, Or.inr ⟨subset_rfl, ?_⟩⟩
        · rw [mem_insert, not_or]; exact ⟨hK2K, hK2⟩
        · rcases huvA with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact ⟨Or.inl h3, Or.inr h4, Or.inl h3⟩
          · exact ⟨Or.inr h4, Or.inl h3, Or.inr (Or.inl h3)⟩
    · push Not at hx
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hx
      have ea := Ro a a1 a2
      have eb := Ro b b1 b2
      have hj' : ∀ A', A ⊆ A' → M.Joined A' a b := by
        intro A' hAA
        rcases hj with hj | ⟨j1, j2, j3, j4⟩
        · rw [ea] at hj
          left
          rw [← del_lk_ne (K := K) (p := a) (by rw [hj]; exact hab.symm)]; exact hj
        · rw [ea] at j1 j3; rw [eb] at j2 j4
          have e1 := del_lk_ne j1
          have e2 := del_lk_ne j2
          rw [e1] at j1 j3; rw [e2] at j2 j4
          exact Or.inr ⟨j1, j2, hAA j3, hAA j4⟩
      rcases key A hKA hA with h1 | ⟨h1, h2, h3⟩
      · exact ⟨A, h1, hj' A subset_rfl, hK2, Or.inl subset_rfl⟩
      · refine ⟨insert K A, h3, hj' _ (subset_insert _ _), ?_,
          Or.inr ⟨subset_rfl, Or.inl h1, Or.inl h2, Or.inl h1⟩⟩
        rw [mem_insert, not_or]; exact ⟨hK2K, hK2⟩
  intro K2 hT a c b d hs A hAX B hBX hAB hA hB cA cB jA jB
  have hmem : ∀ x ∈ [a, c, b, d], nd x = K2 := fun x hx => hord K2 x (hs.subset hx)
  have hnd : [a, c, b, d].Nodup := hs.nodup (hnod K2)
  have na : nd a = K2 := hmem a (by simp)
  have nb : nd b = K2 := hmem b (by simp)
  have nc : nd c = K2 := hmem c (by simp)
  have nd' : nd d = K2 := hmem d (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd
  have hRX : R.X = M.X.erase K := rfl
  have KA : K ∉ A := fun h' => (mem_erase.1 (hRX ▸ hAX h')).1 rfl
  have KB : K ∉ B := fun h' => (mem_erase.1 (hRX ▸ hBX h')).1 rfl
  have hK2K : K2 ≠ K := by
    rintro rfl
    have hRa : R.lk a = a := by
      rw [Ro a (fun h' => uK (h' ▸ na)) (fun h' => vK (h' ▸ na))]
      simp [del, na]
    rcases jA with h' | h'
    · exact n2 (by rw [← hRa, h'])
    · exact h'.1 hRa
  obtain ⟨A', a1, a2, a3, a4⟩ := key2 A a b K2 hA hK2K KA na nb n2 cA jA
  obtain ⟨B', b1, b2, b3, b4⟩ := key2 B c d K2 hB hK2K KB nc nd' n5 cB jB
  have AX : A ⊆ M.X := fun x hx => (mem_erase.1 (hRX ▸ hAX hx)).2
  have BX : B ⊆ M.X := fun x hx => (mem_erase.1 (hRX ▸ hBX hx)).2
  have hdis := Finset.disjoint_left.1 hAB
  have hd : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x x1 x2
    rcases a4 with a4 | ⟨a4, a5, a6, a7⟩ <;> rcases b4 with b4 | ⟨b4, b5, b6, b7⟩
    · exact hdis (a4 x1) (b4 x2)
    · rcases mem_insert.1 (b4 x2) with h' | h'
      · exact KA (h' ▸ a4 x1)
      · exact hdis (a4 x1) h'
    · rcases mem_insert.1 (a4 x1) with h' | h'
      · exact KB (h' ▸ b4 x2)
      · exact hdis h' (b4 x2)
    · rcases a7 with h' | h' | h'
      · rcases b5 with h'' | h''
        · exact hdis h' h''
        · exact hA (h'' ▸ h')
      · rcases b6 with h'' | h''
        · exact hdis h' h''
        · exact hA (h'' ▸ h')
      · rcases b7 with h'' | h'' | h''
        · rcases a5 with h3 | h3
          · exact hdis h3 h''
          · exact hB (h3 ▸ h'')
        · rcases a6 with h3 | h3
          · exact hdis h3 h''
          · exact hB (h3 ▸ h'')
        · rcases h' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases h'' with ⟨e3, e4⟩ | ⟨e3, e4⟩
          · exact n1 (e1.trans e3.symm)
          · exact n3 (e1.trans e4.symm)
          · exact n3 (e1.trans e4.symm)
          · exact n1 (e1.trans e3.symm)
  refine h K2 hT a c b d hs A' ?_ B' ?_ hd a3 b3 a1 b1 a2 b2
  · rcases a4 with a4 | ⟨a4, _⟩
    · exact a4.trans AX
    · exact a4.trans (insert_subset hKX AX)
  · rcases b4 with b4 | ⟨b4, _⟩
    · exact b4.trans BX
    · exact b4.trans (insert_subset hKX BX)

theorem noCross_del {tree : N → Prop} {ord : N → List E} (h : M.NoCross tree ord)
    (hord : ∀ K, ∀ p ∈ ord K, nd p = K) (hnod : ∀ K, (ord K).Nodup) :
    (M.del K).NoCross tree ord := by
  intro K2 hT a c b d hs A hAX B hBX hAB hA hB cA cB jA jB
  have hX : ∀ C : Finset N, C ⊆ (M.del K).X → C ⊆ M.X := fun C hC x hx => (mem_erase.1 (hC hx)).2
  have hnd : [a, c, b, d].Nodup := hs.nodup (hnod K2)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  have hJ : ∀ (C : Finset N) (x y : E), x ≠ y → (M.del K).Joined C x y → M.Joined C x y := by
    intro C x y hxy hj
    rcases hj with hj | ⟨j1, j2, j3, j4⟩
    · left; rw [← del_lk_ne (K := K) (p := x) (by rw [hj]; exact hxy.symm)]; exact hj
    · have e1 := del_lk_ne j1
      have e2 := del_lk_ne j2
      rw [e1] at j1 j3
      rw [e2] at j2 j4
      exact Or.inr ⟨j1, j2, j3, j4⟩
  exact h K2 hT a c b d hs A (hX A hAX) B (hX B hBX) hAB hA hB (del_conn cA) (del_conn cB)
    (hJ A a b hnd.1.2.1 jA) (hJ B c d hnd.2.1.2 jB)

end Smaller

end Net
end RightAngle
