module

public import RightAngle.Net

/-! # The induction of section 4

`Paint` says what the pieces can do: `P K c g` = the piece `K` has a colouring with `c` breaks and
the signed pairs `g` at its sides. If every piece can be coloured with breaks + bad blocks at most
`h K` (Propositions 7 and 8), every connected net without crossing has a painting of cost at most
`h` (`Paint.main`). -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
variable {N E : Type*} [Fintype N] [Fintype E]

structure Paint (nd : E → N) where
  P : N → ℕ → (E → SP) → Prop
  loc : ∀ K c g g', P K c g → (∀ p, nd p = K → g' p = g p) → P K c g'
  fl : ∀ K c g b, P K c g → P K c fun p => flip b (g p)
  ro : ∀ K c g, P K c g → P K c fun p => rot (g p)
  ne : ∀ K c g, P K c g → ∀ p, nd p = K → (g p).1 ≠ 0
  h : N → ℤ
  /-- the exits -/
  ex : Finset E
  tree : N → Prop
  ord : N → List E
  hord : ∀ K, ∀ p ∈ ord K, nd p = K
  hnod : ∀ K, (ord K).Nodup

/-- the exits of `K` in the block `b` -/
def blockOf {β : Type*} (nd : E → N) (ex : Finset E) (K : N) (blk : E → β) (b : β) : Finset E :=
  ex.filter fun p => nd p = K ∧ blk p = b

/-- the number of bad blocks of `K` -/
def bad {β : Type*} (nd : E → N) (ex : Finset E) (g : E → SP) (K : N) (blk : E → β) : ℕ :=
  (((ex.filter fun p => nd p = K).image blk).filter
    fun b => ¬ GoodS g (blockOf nd ex K blk b)).card

namespace Net
variable {nd : E → N} (M : Net nd)

theorem sum_split (K : N) (F : E → ℤ) :
    ∑ p, (if M.lk p = p then 0 else F p) =
      ∑ p, (if (M.del K).lk p = p then 0 else F p) +
      ∑ p ∈ univ.filter (fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K), F p +
      ∑ p ∈ univ.filter (fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K), (F p + F (M.lk p)) := by
  have h1 : ∑ p ∈ univ.filter (fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K), F (M.lk p) =
      ∑ p ∈ univ.filter (fun p => M.lk p ≠ p ∧ nd p ≠ K ∧ nd (M.lk p) = K), F p := by
    refine Finset.sum_nbij' M.lk M.lk ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rw [M.inv]; exact ⟨fun h => hp.1 h.symm, hp.2.2, hp.2.1⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      rw [M.inv]; exact ⟨fun h => hp.1 h.symm, hp.2.2, hp.2.1⟩
    · intro p _; exact M.inv p
    · intro p _; exact M.inv p
    · intro p _; rfl
  rw [Finset.sum_add_distrib, h1, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h2 : M.lk p = p
  · have : (M.del K).lk p = p := by simp [del, h2]
    simp [h2, this]
  · by_cases h3 : nd p = K <;> by_cases h4 : nd (M.lk p) = K <;> simp [del, h2, h3, h4]

theorem card_Lk : (M.Lk.card : ℤ) = ∑ p, (if M.lk p = p then 0 else 1) := by
  unfold Lk
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp_all

theorem cost_act (c : N → ℕ) (y : E → SP) (i : Fin 3) (b : Col) :
    M.cost c (fun p => flip b (rots i (y p))) = M.cost c y := by
  unfold cost tm
  simp only [ip_flip, ip_rots]

section Add
variable {M} {u v : E} (huv : u ≠ v) (hu : M.lk u = u) (hv : M.lk v = v) (mu : nd u ∈ M.X)
  (mv : nd v ∈ M.X)

theorem add_sum (F : E → E → ℤ) :
    ∑ p, (if (M.add u v huv hu hv mu mv).lk p = p then 0 else F p ((M.add u v huv hu hv mu mv).lk p)) =
      ∑ p, (if M.lk p = p then 0 else F p (M.lk p)) + (F u v + F v u) := by
  have h1 : F u v + F v u = ∑ p, ((if p = u then F u v else 0) + (if p = v then F v u else 0)) := by
    rw [Finset.sum_add_distrib]; simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h2 : p = u
  · subst h2; simp [add, hu, huv, huv.symm]
  · by_cases h3 : p = v
    · subst h3; simp [add, hv, h2, Ne.symm h2]
    · simp [add, h2, h3]

theorem add_cost (c : N → ℕ) (y : E → SP) : (M.add u v huv hu hv mu mv).cost c y =
    M.cost c y + 2 * (1 + ip (y u) (y v)) := by
  unfold cost tm
  have h1 := add_sum huv hu hv mu mv (fun p q => 1 + ip (y p) (y q))
  rw [h1, ip_comm (y v) (y u)]
  have : (M.add u v huv hu hv mu mv).X = M.X := rfl
  rw [this]; ring

theorem add_bound (h : N → ℤ) : (M.add u v huv hu hv mu mv).bound h = M.bound h + 2 := by
  unfold bound
  rw [card_Lk, card_Lk]
  have h1 := add_sum huv hu hv mu mv (fun _ _ => 1)
  rw [h1]
  have : (M.add u v huv hu hv mu mv).X = M.X := rfl
  rw [this]; ring

end Add
/-! ## One piece is put back -/

section Glue
variable (K : N) (T KK : Finset E)
  (hT : T = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K)
  (hKK : KK = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K)
include hT hKK

/-- the cost of a painting, split at the piece `K` -/
theorem glue_cost (hKX : K ∈ M.X) (cK : ℕ) (gK : E → SP) (c : N → ℕ) (y : E → SP) :
    M.cost (fun K' => if K' = K then cK else c K') (fun p => if nd p = K then gK p else y p) =
      (M.del K).cost c y + 2 * (cK : ℤ) + ∑ p ∈ KK, (1 + ip (gK p) (gK (M.lk p))) +
        2 * ∑ p ∈ T, (1 + ip (gK p) (y (M.lk p))) := by
  have mT : ∀ p ∈ T, M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K := fun p hp => by
    rw [hT] at hp; simpa using hp
  have mKK : ∀ p ∈ KK, M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K := fun p hp => by
    rw [hKK] at hp; simpa using hp
  set g : E → SP := fun p => if nd p = K then gK p else y p with hg
  set c' : N → ℕ := fun K' => if K' = K then cK else c K' with hc'
  have e1 : ∑ K' ∈ M.X, (c' K' : ℤ) = cK + ∑ K' ∈ M.X.erase K, (c K' : ℤ) := by
    rw [← Finset.add_sum_erase _ _ hKX]
    congr 1
    · simp [c']
    · refine Finset.sum_congr rfl fun K' hK' => ?_
      simp [c', (mem_erase.1 hK').1]
  have e3 := M.sum_split K (fun p => 1 + ip (g p) (g (M.lk p)))
  rw [← hT, ← hKK] at e3
  have e5 : ∑ p, (if (M.del K).lk p = p then 0 else 1 + ip (g p) (g (M.lk p))) =
      ∑ p, (M.del K).tm y p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold Net.tm
    by_cases h1 : (M.del K).lk p = p
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1, Net.del_lk_ne h1]
      have h2 : ¬ (nd p = K ∨ nd (M.lk p) = K) := fun h2 => h1 (by simp [Net.del, h2])
      push Not at h2
      simp [g, h2.1, h2.2]
  have e6 : ∑ p ∈ KK, (1 + ip (g p) (g (M.lk p))) =
      ∑ p ∈ KK, (1 + ip (gK p) (gK (M.lk p))) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp [g, (mKK p hp).2.1, (mKK p hp).2.2]
  have e7 : ∑ p ∈ T, (1 + ip (g p) (g (M.lk p)) + (1 + ip (g (M.lk p)) (g (M.lk (M.lk p))))) =
      2 * ∑ p ∈ T, (1 + ip (gK p) (y (M.lk p))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [M.inv, ip_comm (g (M.lk p)) (g p)]
    simp only [g, (mT p hp).2.1, (mT p hp).2.2, ite_true, ite_false]
    ring
  have f1 : M.cost c' g = 2 * ∑ K' ∈ M.X, (c' K' : ℤ) +
    ∑ p, (if M.lk p = p then 0 else 1 + ip (g p) (g (M.lk p))) := rfl
  have f2 : (M.del K).cost c y = 2 * ∑ K' ∈ M.X.erase K, (c K' : ℤ) +
    ∑ p, (M.del K).tm y p := rfl
  rw [f1, f2, e1, e3, e5, e6, e7]
  ring

/-- the bound, split at the piece `K` -/
theorem glue_bound (hKX : K ∈ M.X) (h : N → ℤ) :
    M.bound h = (M.del K).bound h + 2 * h K + KK.card + 2 * T.card - 2 := by
  have e2 : ∑ K' ∈ M.X, h K' = h K + ∑ K' ∈ M.X.erase K, h K' :=
    (Finset.add_sum_erase _ _ hKX).symm
  have e4 := M.sum_split K (fun _ => 1)
  rw [← M.card_Lk, ← (M.del K).card_Lk, ← hT, ← hKK] at e4
  have e8 : ∑ p ∈ KK, (1 : ℤ) = KK.card := by simp
  have e9 : ∑ p ∈ T, ((1 : ℤ) + 1) = 2 * T.card := by simp [mul_comm]
  have e10 : (M.X.card : ℤ) = (M.X.erase K).card + 1 := by
    have := card_erase_add_one hKX; omega
  have f3 : (M.del K).bound h = 2 * ∑ K' ∈ M.X.erase K, h K' + (M.del K).Lk.card -
    2 * (M.X.erase K).card + 2 := rfl
  unfold Net.bound at f3 ⊢
  rw [e2, e4, e8, e9, e10, f3]
  ring

end Glue

/-! ## The smaller nets -/

section Next
variable {M} {K : N} {p q : E}

/-- `R'`: the piece `K` is taken out, the sides linked to `p` and `q` are linked to each other. -/
def sew (M : Net nd) (K : N) (p q : E) (hp : M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K)
    (hq : M.lk q ≠ q ∧ nd q = K ∧ nd (M.lk q) ≠ K) (hpq : p ≠ q) : Net nd :=
  (M.del K).add (M.lk p) (M.lk q) (fun h => hpq (by rw [← M.inv p, h, M.inv]))
    (by simp [Net.del, M.inv, hp.2.1]) (by simp [Net.del, M.inv, hq.2.1])
    (mem_erase.2 ⟨hp.2.2, M.mem' hp.1⟩) (mem_erase.2 ⟨hq.2.2, M.mem' hq.1⟩)

variable (hp : M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K)
  (hq : M.lk q ≠ q ∧ nd q = K ∧ nd (M.lk q) ≠ K) (hpq : p ≠ q)

theorem sew_lk (r : E) : (M.sew K p q hp hq hpq).lk r =
    if r = M.lk p then M.lk q else if r = M.lk q then M.lk p else (M.del K).lk r := rfl

theorem sew_cost (c : N → ℕ) (y : E → SP) : (M.sew K p q hp hq hpq).cost c y =
    (M.del K).cost c y + 2 * (1 + ip (y (M.lk p)) (y (M.lk q))) := add_cost _ _ _ _ _ c y

theorem sew_bound (h : N → ℤ) : (M.sew K p q hp hq hpq).bound h = (M.del K).bound h + 2 :=
  add_bound _ _ _ _ _ h

theorem del_ex {ex : Finset E} (hex : ∀ p, M.lk p ≠ p → p ∈ ex) :
    ∀ p, (M.del K).lk p ≠ p → p ∈ ex := fun p hp => by
  have := Net.del_lk_ne hp
  exact hex p (by rw [← this]; exact hp)

theorem sew_conn (hcR : M.Conn (M.X.erase K)) :
    (M.sew K p q hp hq hpq).Conn (M.sew K p q hp hq hpq).X := by
  have hdc : (M.del K).Conn (M.del K).X := Net.conn_del (notMem_erase _ _) hcR
  have hu : (M.del K).lk (M.lk p) = M.lk p := by simp [Net.del, M.inv, hp.2.1]
  have hv : (M.del K).lk (M.lk q) = M.lk q := by simp [Net.del, M.inv, hq.2.1]
  intro Z hZ hne hZX
  obtain ⟨r, r1, r2, r3⟩ := hdc Z hZ hne hZX
  have h3 : (M.del K).lk r ≠ r := fun h' => r3 (by rw [h']; exact r1)
  refine ⟨r, r1, ?_⟩
  have h4 : r ≠ M.lk p := fun h' => h3 (by rw [h', hu])
  have h5 : r ≠ M.lk q := fun h' => h3 (by rw [h', hv])
  rw [sew_lk, ite_eq_right h4, ite_eq_right h5]; exact ⟨r2, r3⟩

theorem sew_ex {ex : Finset E} (hex : ∀ p, M.lk p ≠ p → p ∈ ex) :
    ∀ r, (M.sew K p q hp hq hpq).lk r ≠ r → r ∈ ex := by
  intro r hr'
  by_cases h4 : r = M.lk p
  · rw [h4]; exact hex _ (M.lk_ne hp.1)
  by_cases h5 : r = M.lk q
  · rw [h5]; exact hex _ (M.lk_ne hq.1)
  rw [sew_lk, ite_eq_right h4, ite_eq_right h5] at hr'
  exact del_ex hex r hr'

theorem sew_noCross {tree : N → Prop} {ord : N → List E} (h : M.NoCross tree ord)
    (hord : ∀ K, ∀ p ∈ ord K, nd p = K) (hnod : ∀ K, (ord K).Nodup) (hKX : K ∈ M.X) :
    (M.sew K p q hp hq hpq).NoCross tree ord :=
  Net.noCross_add _ _ _ _ _ h hord hnod hKX (by rw [M.inv]; exact hp.2.1)
    (by rw [M.inv]; exact hq.2.1)

end Next
end Net

namespace Paint
variable {nd : E → N} (D : Paint nd)

theorem act {K : N} {c : ℕ} {y : E → SP} (h : D.P K c y) (i : Fin 3) (b : Col) :
    D.P K c fun p => flip b (rots i (y p)) := by
  refine D.fl K c (fun p => rots i (y p)) b ?_
  unfold rots
  split_ifs
  · exact h
  · exact D.ro _ _ _ h
  · exact D.ro _ _ _ (D.ro _ _ _ h)

/-- The hypothesis on one piece: Propositions 7 and 8. -/
def Prop78 : Prop := ∀ (K : N) (blk : E → Finset E),
  (D.tree K → ∀ a c b d, [a, c, b, d].Sublist (D.ord K) → blk a = blk b → blk c = blk d →
    blk a = blk c) →
  ∃ c g, D.P K c g ∧ (c : ℤ) + bad nd D.ex g K blk ≤ D.h K

section Cases
variable {M : Net nd} {K : N} (h : N → ℤ) {T : Finset E}
  (hT : T = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K)

include hT in
/-- nothing but `K` is there -/
theorem part_empty (h0 : M.X.erase K = ∅) (c : N → ℕ) (y : E → SP) :
    T = ∅ ∧ (M.del K).cost c y = 0 ∧ (M.del K).bound h = 2 := by
  have hdX : (M.del K).X = M.X.erase K := rfl
  have h1 : ∀ p, (M.del K).lk p = p := by
    intro p
    by_contra h2
    have := (M.del K).mem p h2
    rw [hdX, h0] at this
    exact notMem_empty _ this
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [hT] at hp
    have h2 := (mem_filter.1 hp).2
    have h3 : nd (M.lk p) ∈ M.X.erase K := mem_erase.2 ⟨h2.2.2, M.mem' h2.1⟩
    rw [h0] at h3
    exact notMem_empty _ h3
  · unfold Net.cost Net.tm; simp [h1, hdX, h0]
  · unfold Net.bound Net.Lk; simp [h1, hdX, h0]

include hT in
/-- something else is there: `K` is linked to it -/
theorem part_nonempty (hKX : K ∈ M.X) (hc : M.Conn M.X) (h0 : (M.X.erase K).Nonempty) :
    T.Nonempty := by
  obtain ⟨p, p1, p2, p3⟩ := hc {K} (singleton_subset_iff.2 hKX) (singleton_nonempty _) (by
    rintro h1
    rw [← h1] at h0
    simp at h0)
  rw [mem_singleton] at p1 p3
  refine ⟨p, ?_⟩
  rw [hT]
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h1 => p3 (by rw [h1]; exact p1), p1, p3⟩

/-- Case (alpha): some axis occurs an odd number of times at the links to the rest. -/
theorem part_alpha {g y : E → SP} {c : N → ℕ} (hgT : ∀ p ∈ T, (g p).1 ≠ 0)
    (hyT : ∀ p ∈ T, (y (M.lk p)).1 ≠ 0) (ha : ∃ a, Odd (T.filter fun p => (g p).1 = a).card)
    (h2 : (M.del K).cost c y ≤ (M.del K).bound h) :
    ∃ i b, (M.del K).cost c (fun p => flip b (rots i (y p))) +
      2 * ∑ p ∈ T, ip (g p) (flip b (rots i (y (M.lk p)))) ≤ (M.del K).bound h - 2 := by
  obtain ⟨i, b, h3⟩ := alpha T g (fun p => y (M.lk p)) hgT hyT ha
  refine ⟨i, b, ?_⟩
  rw [Net.cost_act]
  omega

/-- Case (beta): the sides `p, q` have opposite pairs of an axis that no other link to the rest has. -/
theorem part_beta {g y : E → SP} {c : N → ℕ} (hgT : ∀ p ∈ T, (g p).1 ≠ 0)
    (hyT : ∀ p ∈ T, (y (M.lk p)).1 ≠ 0) {p q : E} (hp : p ∈ T) (hq : q ∈ T)
    (hp' : M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K)
    (hq' : M.lk q ≠ q ∧ nd q = K ∧ nd (M.lk q) ≠ K)
    (hpq : p ≠ q) (hneg : g q = neg (g p)) (hr : ∀ r ∈ T, (g r).1 = (g p).1 → r = p ∨ r = q)
    (h2 : (M.sew K p q hp' hq' hpq).cost c y ≤ (M.sew K p q hp' hq' hpq).bound h) :
    ∃ i b, (M.del K).cost c (fun p => flip b (rots i (y p))) +
      2 * ∑ p ∈ T, ip (g p) (flip b (rots i (y (M.lk p)))) ≤ (M.del K).bound h - 2 := by
  rw [Net.sew_cost, Net.sew_bound] at h2
  obtain ⟨i, b, h3⟩ := beta T g (fun p => y (M.lk p)) hgT hyT hp hq hpq hneg hr
  refine ⟨i, b, ?_⟩
  rw [Net.cost_act]
  omega

/-- Case 3: the block of the links to the rest is bad. -/
theorem part_bad (g : E → SP) {y : E → SP} {c : N → ℕ} (hyT : ∀ p ∈ T, (y (M.lk p)).1 ≠ 0)
    (h2 : (M.del K).cost c y ≤ (M.del K).bound h) :
    ∃ b, (M.del K).cost c (fun p => flip b (rots 0 (y p))) +
      2 * ∑ p ∈ T, ip (g p) (flip b (rots 0 (y (M.lk p)))) ≤ (M.del K).bound h := by
  obtain ⟨b, h3⟩ := (exists_flip T g (fun p => y (M.lk p)) hyT).1
  refine ⟨b, ?_⟩
  rw [Net.cost_act]
  have h4 : ∀ x, rots 0 x = x := fun x => rfl
  simp only [h4]
  omega

end Cases

/-- Lemma 4, the part: `R` with its links to `K`; `T` = the sides of `K` linked to `R`. -/
theorem part (M : Net nd) (K : N) (hKX : K ∈ M.X) (hc : M.Conn M.X) (hcR : M.Conn (M.X.erase K))
    (hex : ∀ p, M.lk p ≠ p → p ∈ D.ex) (hn : M.NoCross D.tree D.ord) (g : E → SP)
    (hg : ∀ p, nd p = K → (g p).1 ≠ 0)
    (ih : ∀ R : Net nd, R.X = M.X.erase K → R.X.Nonempty → R.Conn R.X →
      (∀ p, R.lk p ≠ p → p ∈ D.ex) → R.NoCross D.tree D.ord →
        ∃ (c : N → ℕ) (y : E → SP), (∀ K ∈ R.X, D.P K (c K) y) ∧ R.cost c y ≤ R.bound D.h)
    (T : Finset E) (hT : T = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K) :
    ∃ (c : N → ℕ) (y : E → SP), (∀ K' ∈ M.X.erase K, D.P K' (c K') y) ∧
      (M.del K).cost c y + 2 * ∑ p ∈ T, ip (g p) (y (M.lk p)) ≤
        (M.del K).bound D.h - (if T.Nonempty ∧ ¬ GoodS g T then 0 else 2) := by
  have mT : ∀ p ∈ T, M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K := fun p hp => by
    rw [hT] at hp; simpa using hp
  have hdX : (M.del K).X = M.X.erase K := rfl
  have hdc : (M.del K).Conn (M.del K).X := Net.conn_del (notMem_erase _ _) hcR
  have hdex : ∀ p, (M.del K).lk p ≠ p → p ∈ D.ex := Net.del_ex hex
  have hdn := Net.noCross_del (K := K) hn D.hord D.hnod
  rcases (M.X.erase K).eq_empty_or_nonempty with h0 | h0
  · -- nothing else is there
    obtain ⟨hT0, h2, h3⟩ := part_empty D.h hT h0 (fun _ => 0) (fun _ => (0 : SP))
    refine ⟨fun _ => 0, fun _ => 0, fun K' hK' => absurd (h0 ▸ hK') (notMem_empty _), ?_⟩
    rw [h2, h3, hT0]
    simp
  have hTn : T.Nonempty := part_nonempty hT hKX hc h0
  have hgT : ∀ p ∈ T, (g p).1 ≠ 0 := fun p hp => hg p (mT p hp).2.1
  -- the pairs at the other ends
  have hyT : ∀ (c : N → ℕ) (y : E → SP), (∀ K' ∈ M.X.erase K, D.P K' (c K') y) →
      ∀ p ∈ T, (y (M.lk p)).1 ≠ 0 := fun c y hy p hp =>
    D.ne _ _ _ (hy (nd (M.lk p)) (mem_erase.2 ⟨(mT p hp).2.2, M.mem' (mT p hp).1⟩)) _ rfl
  by_cases hgood : GoodS g T
  · rw [ite_eq_right (fun h => h.2 hgood)]
    rcases hgood with ha | ⟨p, hp, q, hq, hpq, hneg, hr⟩
    · obtain ⟨c, y, h1, h2⟩ := ih (M.del K) hdX h0 hdc hdex hdn
      obtain ⟨i, b, h3⟩ := part_alpha D.h hgT (hyT c y h1) ha h2
      exact ⟨c, fun p => flip b (rots i (y p)), fun K' hK' => D.act (h1 K' hK') i b, h3⟩
    · -- R' : the sides linked to p and q are linked to each other
      obtain ⟨c, y, h1, h2⟩ := ih (M.sew K p q (mT p hp) (mT q hq) hpq) hdX h0
        (Net.sew_conn _ _ _ hcR) (Net.sew_ex _ _ _ hex) (Net.sew_noCross _ _ _ hn D.hord D.hnod hKX)
      obtain ⟨i, b, h3⟩ := part_beta D.h hgT (hyT c y h1) hp hq (mT p hp) (mT q hq) hpq hneg hr h2
      exact ⟨c, fun p => flip b (rots i (y p)), fun K' hK' => D.act (h1 K' hK') i b, h3⟩
  · rw [ite_eq_left ⟨hTn, hgood⟩]
    obtain ⟨c, y, h1, h2⟩ := ih (M.del K) hdX h0 hdc hdex hdn
    obtain ⟨b, h3⟩ := part_bad D.h g (hyT c y h1) h2
    refine ⟨c, fun p => flip b (rots 0 (y p)), fun K' hK' => D.act (h1 K' hK') 0 b, ?_⟩
    rw [sub_zero]
    exact h3

/-- the blocks of `K`: a link from `K` to `K` gives the block of its two ends; all links to the
rest form one block (its name is the empty set); a side without link is a block of its own -/
def blk (M : Net nd) (K : N) (p : E) : Finset E :=
  if M.lk p = p then {p} else if nd (M.lk p) = K then {p, M.lk p} else ∅

theorem blk_eq {M : Net nd} {K : N} {a b : E} (hab : a ≠ b) (h : blk M K a = blk M K b) :
    M.lk a = b ∨ ((M.lk a ≠ a ∧ nd (M.lk a) ≠ K) ∧ (M.lk b ≠ b ∧ nd (M.lk b) ≠ K)) := by
  unfold blk at h
  by_cases a1 : M.lk a = a
  · rw [ite_eq_left a1] at h
    split_ifs at h with b1 b2
    · exact absurd (singleton_injective h) hab
    · have : M.lk b ∈ ({a} : Finset E) := by rw [h]; simp
      have h' : b ∈ ({a} : Finset E) := by rw [h]; simp
      exact absurd (mem_singleton.1 h').symm hab
    · exact absurd h (singleton_nonempty _).ne_empty
  · rw [ite_eq_right a1] at h
    by_cases a2 : nd (M.lk a) = K
    · rw [ite_eq_left a2] at h
      split_ifs at h with b1 b2
      · have h' : a ∈ ({b} : Finset E) := by rw [← h]; simp
        exact absurd (mem_singleton.1 h') hab
      · have h' : b ∈ ({a, M.lk a} : Finset E) := by rw [h]; simp
        simp only [mem_insert, mem_singleton] at h'
        exact Or.inl (h'.resolve_left hab.symm).symm
      · exact absurd h (insert_nonempty _ _).ne_empty
    · rw [ite_eq_right a2] at h
      split_ifs at h with b1 b2
      · exact absurd h.symm (singleton_nonempty _).ne_empty
      · exact absurd h.symm (insert_nonempty _ _).ne_empty
      · exact Or.inr ⟨⟨a1, a2⟩, b1, b2⟩

/-- The blocks of a tree `K` do not cross, if the rest is connected without `K`. -/
theorem noCross_blk {M : Net nd} {K : N} (hcR : M.Conn (M.X.erase K))
    (hnc : M.NoCross D.tree D.ord) (hT : D.tree K) : ∀ a c b d, [a, c, b, d].Sublist (D.ord K) →
      blk M K a = blk M K b → blk M K c = blk M K d → blk M K a = blk M K c := by
  intro a c b d hs h1 h2
  have hnd : [a, c, b, d].Nodup := hs.nodup (D.hnod K)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  have hE : M.Conn ∅ := by
    intro Z hZ hne _
    exact absurd (subset_empty.1 hZ) hne.ne_empty
  have hR : ∀ p, M.lk p ≠ p → nd (M.lk p) ≠ K → nd (M.lk p) ∈ M.X.erase K := fun p h1 h2 =>
    mem_erase.2 ⟨h2, M.mem' h1⟩
  rcases blk_eq hnd.1.2.1 h1 with h3 | ⟨h3, h4⟩ <;> rcases blk_eq hnd.2.1.2 h2 with h5 | ⟨h5, h6⟩
  · exact (hnc K hT a c b d hs ∅ (empty_subset _) ∅ (empty_subset _) (disjoint_empty_left _)
      (notMem_empty _) (notMem_empty _) hE hE (Or.inl h3) (Or.inl h5)).elim
  · exact (hnc K hT a c b d hs ∅ (empty_subset _) _ (erase_subset _ _) (disjoint_empty_left _)
      (notMem_empty _) (notMem_erase _ _) hE hcR (Or.inl h3)
      (Or.inr ⟨h5.1, h6.1, hR _ h5.1 h5.2, hR _ h6.1 h6.2⟩)).elim
  · exact (hnc K hT a c b d hs _ (erase_subset _ _) ∅ (empty_subset _) (disjoint_empty_right _)
      (notMem_erase _ _) (notMem_empty _) hcR hE
      (Or.inr ⟨h3.1, h4.1, hR _ h3.1 h3.2, hR _ h4.1 h4.2⟩) (Or.inl h5)).elim
  · unfold blk
    rw [ite_eq_right h3.1, ite_eq_right h3.2, ite_eq_right h5.1, ite_eq_right h5.2]

/-- the block of a link from `K` to `K` consists of its two ends -/
theorem blockOf_pair {M : Net nd} {K : N} {ex : Finset E} (hex : ∀ p, M.lk p ≠ p → p ∈ ex) {p : E}
    (hp1 : M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K) :
    blockOf nd ex K (blk M K) (blk M K p) = {p, M.lk p} := by
  have hblk : blk M K p = {p, M.lk p} := by
    unfold blk; rw [ite_eq_right hp1.1, ite_eq_left hp1.2.2]
  ext q
  simp only [blockOf, mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, h4, h5⟩
    by_cases hqp : q = p
    · exact Or.inl hqp
    · rcases blk_eq (Ne.symm hqp) h5.symm with h6 | h6
      · exact Or.inr h6.symm
      · exact absurd hp1.2.2 h6.1.2
  · rintro (rfl | rfl)
    · exact ⟨hex _ hp1.1, hp1.2.1, rfl⟩
    · refine ⟨hex _ (M.lk_ne hp1.1), hp1.2.2, ?_⟩
      rw [hblk]
      unfold blk
      rw [ite_eq_right (M.lk_ne hp1.1), M.inv, ite_eq_left hp1.2.1, Finset.pair_comm]

theorem blk_empty {M : Net nd} {K : N} (q : E) :
    blk M K q = ∅ ↔ M.lk q ≠ q ∧ nd (M.lk q) ≠ K := by
  unfold blk
  split_ifs with e1 e2
  · simp [e1]
  · simp [e2]
  · simp [e1, e2]

/-- the block `∅` consists of the links to the rest -/
theorem blockOf_rest {M : Net nd} {K : N} {ex : Finset E} (hex : ∀ p, M.lk p ≠ p → p ∈ ex) :
    blockOf nd ex K (blk M K) ∅ = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K := by
  ext q
  simp only [blockOf, mem_filter, mem_univ, true_and, blk_empty]
  exact ⟨fun ⟨_, e2, e3⟩ => ⟨e3.1, e2, e3.2⟩, fun ⟨e1, e2, e3⟩ => ⟨hex q e1, e2, e1, e3⟩⟩

/-- two sides with the same pair are not a good block -/
theorem not_goodS_pair {g : E → SP} {p q : E} (hpq : p ≠ q) (heq : g p = g q) :
    ¬ GoodS g {p, q} := by
  rintro (⟨a, ha⟩ | ⟨r, hr, s, hs, _, hneg, _⟩)
  · by_cases h4 : (g p).1 = a
    · rw [Finset.filter_true_of_mem (by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact h4
        · rw [← heq]; exact h4), card_pair hpq] at ha
      exact absurd ha (by decide)
    · rw [Finset.filter_false_of_mem (by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact h4
        · rw [← heq]; exact h4)] at ha
      simp at ha
  · have h5 : ∀ x : SP, x ≠ neg x := by decide +kernel
    have h6 : g s = g r := by
      simp only [mem_insert, mem_singleton] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · rfl
      · exact heq.symm
      · exact heq
      · rfl
    rw [h6] at hneg
    exact h5 _ hneg

/-- The links from `K` to `K` cost at most as much as the bad blocks pay. -/
theorem bad_le {M : Net nd} {K : N} {ex : Finset E} (hex : ∀ p, M.lk p ≠ p → p ∈ ex) (gK : E → SP)
    {T KK : Finset E} (hT : T = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K)
    (hKK : KK = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K) :
    ∑ p ∈ KK, ip (gK p) (gK (M.lk p)) + (if T.Nonempty ∧ ¬ GoodS gK T then 2 else 0) ≤
      2 * (bad nd ex gK K (blk M K) : ℤ) := by
  have mT : ∀ p ∈ T, M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K := fun p hp => by
    rw [hT] at hp; simpa using hp
  have mKK : ∀ p ∈ KK, M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K := fun p hp => by
    rw [hKK] at hp; simpa using hp
  set Bs := ((ex.filter fun p => nd p = K).image (blk M K)).filter
    (fun b => ¬ GoodS gK (blockOf nd ex K (blk M K) b)) with hBs
  have h1 : ∑ p ∈ KK, ip (gK p) (gK (M.lk p)) ≤
      ((KK.filter fun p => ip (gK p) (gK (M.lk p)) = 1).card : ℤ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h2
    · rw [h2]
    · have := ip_le (gK p) (gK (M.lk p)); omega
  have h2 : (KK.filter fun p => ip (gK p) (gK (M.lk p)) = 1).card ≤
      2 * ((KK.filter fun p => ip (gK p) (gK (M.lk p)) = 1).image (blk M K)).card := by
    refine Finset.card_le_mul_card_image _ _ fun b hb => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    have hp1 := mKK p (mem_filter.1 hp).1
    refine (card_le_card (t := {p, M.lk p}) fun q hq => ?_).trans (card_le_two)
    rw [mem_filter] at hq
    have hq1 := mKK q (mem_filter.1 hq.1).1
    by_cases hqp : q = p
    · rw [hqp]; simp
    · rcases blk_eq (Ne.symm hqp) hq.2.symm with h3 | h3
      · rw [h3]; simp
      · exact absurd hp1.2.2 h3.1.2
  have h3 : (KK.filter fun p => ip (gK p) (gK (M.lk p)) = 1).image (blk M K) ⊆ Bs.erase ∅ := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hb
    rw [mem_filter] at hp
    obtain ⟨hp, hp2⟩ := hp
    have hp1 := mKK p hp
    refine mem_erase.2 ⟨fun h => ((blk_empty p).1 h).2 hp1.2.2, mem_filter.2
      ⟨mem_image_of_mem _ (mem_filter.2 ⟨hex _ hp1.1, hp1.2.1⟩), ?_⟩⟩
    rw [blockOf_pair hex hp1]
    exact not_goodS_pair hp1.1.symm (ip_eq_one _ _ hp2)
  have h4 := card_le_card h3
  have h5 : (if T.Nonempty ∧ ¬ GoodS gK T then 2 else 0 : ℤ) + 2 * ((Bs.erase ∅).card : ℤ) ≤
      2 * (Bs.card : ℤ) := by
    split_ifs with h6
    · have h7 : (∅ : Finset E) ∈ Bs := by
        obtain ⟨⟨p, hp⟩, h8⟩ := h6
        have hp1 := mT p hp
        refine mem_filter.2 ⟨mem_image.2 ⟨p, mem_filter.2 ⟨hex p hp1.1, hp1.2.1⟩,
          (blk_empty p).2 ⟨hp1.1, hp1.2.2⟩⟩, ?_⟩
        rw [blockOf_rest hex, ← hT]; exact h8
      have := card_erase_add_one h7
      omega
    · have := card_le_card (erase_subset (∅ : Finset E) Bs)
      omega
  have h6 : (bad nd ex gK K (blk M K) : ℤ) = Bs.card := by
    rw [hBs]; unfold bad; congr!
  rw [h6]
  omega

/-- **The step up**: a painting `gK` of `K` and one `y` of the rest give a painting of the net. -/
theorem glue {M : Net nd} {K : N} (hKX : K ∈ M.X) {T KK : Finset E}
    (hT : T = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K)
    (hKK : KK = univ.filter fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K)
    {cK : ℕ} {gK : E → SP} {c : N → ℕ} {y : E → SP}
    (h : 2 * (cK : ℤ) + ∑ p ∈ KK, ip (gK p) (gK (M.lk p)) +
      ((M.del K).cost c y + 2 * ∑ p ∈ T, ip (gK p) (y (M.lk p))) ≤
        (M.del K).bound D.h + 2 * D.h K - 2) :
    M.cost (fun K' => if K' = K then cK else c K') (fun p => if nd p = K then gK p else y p) ≤
      M.bound D.h := by
  rw [M.glue_cost K T KK hT hKK hKX, M.glue_bound K T KK hT hKK hKX, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- **Section 4**: the induction. -/
theorem main (h78 : D.Prop78) : ∀ (n : ℕ) (M : Net nd), M.X.card = n → M.X.Nonempty →
    M.Conn M.X → (∀ p, M.lk p ≠ p → p ∈ D.ex) → M.NoCross D.tree D.ord →
      ∃ (c : N → ℕ) (g : E → SP), (∀ K ∈ M.X, D.P K (c K) g) ∧ M.cost c g ≤ M.bound D.h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hn hne hc hex hnc
  obtain ⟨K, hKX, hcR⟩ := Net.exists_end hc hne
  -- the blocks of K do not cross
  obtain ⟨cK, gK, hP, hbad⟩ := h78 K (blk M K) (D.noCross_blk hcR hnc)
  set T := univ.filter (fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) ≠ K) with hT
  set KK := univ.filter (fun p => M.lk p ≠ p ∧ nd p = K ∧ nd (M.lk p) = K) with hKK
  obtain ⟨c, y, hy, hcost⟩ := D.part M K hKX hc hcR hex hnc gK (D.ne _ _ _ hP)
    (fun R hR hRne hRc hRex hRn => ih R.X.card (by
      rw [← hn, hR]; exact card_lt_card (erase_ssubset hKX)) R rfl hRne hRc hRex hRn) T hT
  -- the bad blocks of K
  have hb := bad_le hex gK hT hKK
  -- put together
  refine ⟨fun K' => if K' = K then cK else c K', fun p => if nd p = K then gK p else y p, ?_, ?_⟩
  · intro K' hK'
    by_cases h1 : K' = K
    · subst h1
      simp only [ite_true]
      exact D.loc _ _ _ _ hP fun p hp => by simp [hp]
    · simp only [h1, ite_false]
      exact D.loc _ _ _ _ (hy K' (mem_erase.2 ⟨h1, hK'⟩)) fun p hp => by simp [hp, h1]
  · refine D.glue hKX hT hKK ?_
    split_ifs at hcost hb <;> omega

end Paint
end RightAngle
