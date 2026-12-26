module

public import RightAngle.RingPaint

/-! # Proposition R for a ring region: at most one break, no bad block

`shut j w χ m u`: the painting from the corners `w` and the axes `χ`, closed at `a j`, with the arm shifted by
`m` and the pair `u` at the fourth side. `close_loop`, `close_level`, `close_common`: in each of the three
cases, for all corners `w` that fit the axes, some `m` and `u` give a painting as wanted (`Fit`). -/

@[expose] public section

namespace RightAngle

theorem om_add : ∀ x y c : Col, om (x + y) c = om x c + om y c := by decide +kernel
theorem om_ext : ∀ x y : Col, (∀ c, om x c = 0 ↔ om y c = 0) → x = y := by decide +kernel
theorem third : ∀ a a' b : Col, a ≠ 0 → a' ≠ 0 → b ≠ 0 → a ≠ a' → a' ≠ b → b ≠ a → b = a + a' := by
  decide +kernel
theorem op_even {Q : Type*} (s : Sd Q) : (op s).Even ↔ s.Even := by
  have : ∀ i : Fin 4, (i + 2 = 0 ∨ i + 2 = 2) ↔ (i = 0 ∨ i = 2) := by decide
  exact this s.2

end RightAngle

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
open Body (Trk)
variable {Q : Type*} [Fintype Q]

theorem spS_op {w χ : Sd Q → Col} {s : Sd Q} (h0 : χ s ≠ 0) (h0' : χ s.nx ≠ 0)
    (h2 : χ s.nx ≠ χ s) (h1 : χ (op s) = χ s) (h3 : w (op s) = w s + χ s + χ s.nx) :
    QuadComplex.spS (f0 w χ) (op s) = neg (QuadComplex.spS (f0 w χ) s) := by
  have key := sp_op (w s) (χ s) (χ s.nx) h0 h0' h2
  unfold QuadComplex.spS f0
  simp only [h1, h3, op_even, key]
  split_ifs <;> rfl

theorem spS_lk {w χ : Sd Q → Col} {s t : Sd Q} (hp : s.Even ↔ ¬ t.Even) (h1 : χ t = χ s) {d : Col}
    (h3 : w t = w s + χ s + d) (hd : d = 0 ∨ d = χ s) :
    QuadComplex.spS (f0 w χ) t = neg (QuadComplex.spS (f0 w χ) s) := by
  have key := sp_lk (w s) (χ s) d hd
  unfold QuadComplex.spS f0
  simp only [h1, h3, key]
  by_cases h : s.Even
  · rw [ite_eq_left h, ite_eq_right (hp.1 h)]
  · have h' : t.Even := by by_contra h'; exact h (hp.2 h')
    rw [ite_eq_right h, ite_eq_left h', neg_neg']

theorem spS_lk' {w χ : Sd Q → Col} {s t : Sd Q} (hp : s.Even ↔ ¬ t.Even) (h1 : χ t = χ s) {d : Col}
    (h3 : w t = w s + χ s + d) (h0 : χ s ≠ 0)
    (h : QuadComplex.spS (f0 w χ) t = neg (QuadComplex.spS (f0 w χ) s)) : d = 0 ∨ d = χ s := by
  refine sp_lk' (w s) (χ s) d h0 ?_
  unfold QuadComplex.spS f0 at h
  simp only [h1, h3] at h
  by_cases h' : s.Even
  · rw [ite_eq_left h', ite_eq_right (hp.1 h')] at h
    have := congrArg neg h
    rwa [neg_neg', neg_neg'] at this
  · have h'' : t.Even := by by_contra h''; exact h' (hp.2 h'')
    rwa [ite_eq_right h', ite_eq_left h'', neg_neg'] at h

namespace Ring
variable {β : Type*} {R : Ring Q} {blk : Sd Q → β} {S : QuadComplex Q} {K : Finset Q}

theorem L_ne {i : Fin 3} {s : Sd Q} (h : (R.L i).lk s ≠ s) :
    (R.L i).lk s = R.B.lk s ∧ s ≠ R.a i ∧ s ≠ R.B.lk (R.a i) := by
  rw [L_lk] at h ⊢
  by_cases h1 : s = R.a i ∨ s = R.B.lk (R.a i)
  · rw [ite_eq_left h1] at h; exact absurd rfl h
  · rw [ite_eq_right h1]; push Not at h1; exact ⟨rfl, h1⟩

theorem L_of {i : Fin 3} {s : Sd Q} (h1 : s ≠ R.a i) (h2 : s ≠ R.B.lk (R.a i)) :
    (R.L i).lk s = R.B.lk s := by
  rw [L_lk, ite_eq_right (by tauto)]

/-- From a painting with the right pairs at the exits to good blocks. -/
theorem fin (H : Rep S K R) {i : Fin 3} {A : Trk Q → Trk Q → Prop} {φ : Trk Q → Col}
    (h : (R.D blk i).GoodOn A (R.kd blk i) ((R.L i).tks R.all) φ) {χ w : Sd Q → Col}
    (hφ : ∀ s, χ s = φ ((R.L i).tr s)) (h0 : ∀ s, s.1 ∈ K → χ s ≠ 0)
    (h2 : ∀ s, s.1 ∈ K → χ s.nx ≠ χ s) (hop : ∀ s, s.1 ∈ K → w (op s) = w s + χ s + χ s.nx)
    (hlk : ∀ s, (R.L i).lk s ≠ s → ∃ d, (d = 0 ∨ d = χ s) ∧ w (R.B.lk s) = w s + χ s + d)
    {f : Sd Q → Col × Col}
    (hf : ∀ e ∈ R.ex, QuadComplex.spS f e = QuadComplex.spS (f0 w χ) e) {b : β}
    (hb : ∃ e ∈ R.ex, blk e = b) :
    GoodS (QuadComplex.spS f) (R.ex.filter fun e => blk e = b) := by
  refine good_all h ?_ ?_ hb
  · intro e he
    rw [hf e he, QuadComplex.spS_axis, ← hφ]
    have : ∀ x y : Col, x + (x + y) = y := by decide
    exact this _ _
  · intro p hp q hq hne htr
    rw [hf p hp, hf q hq]
    have hl : ∀ e ∈ R.ex, (R.L i).lk e = e := fun e he => by
      rw [L_lk]; split_ifs
      · rfl
      · exact (R.hex e he).1
    have hK : ∀ s ∈ (R.L i).tk p, s.1 ∈ K := fun s hs =>
      H.bk ▸ (Body.sat_tk (B := R.L i) (s := p) (R.hex p hp).2 s hs).1
    refine ends_neg (B := R.L i) ?_ ?_ (Body.tr_eq.1 htr.symm) hne (hl p hp) (hl q hq)
    · intro s hs
      have h3 := hK s hs
      exact spS_op (h0 s h3) (h0 s.nx h3) (h2 s h3) (by rw [hφ, hφ, Body.tr_op]) (hop s h3)
    · intro s _ hs'
      obtain ⟨h4, h5, h6⟩ := L_ne hs'
      obtain ⟨d, h7, h8⟩ := hlk s hs'
      have h9 : χ (R.B.lk s) = χ s := by rw [hφ, hφ, ← h4, Body.tr_lk]
      rw [h4]
      exact spS_lk (H.par s (by rw [← h4]; exact hs')) h9 h8 h7

/-- a painting of the region with at most one break and no bad block -/
def Fit (S : QuadComplex Q) (K : Finset Q) (R : Ring Q) (blk : Sd Q → β) (f : Sd Q → Col × Col) : Prop :=
  S.Paints K f ∧ QuadComplex.brk K f ≤ 1 ∧ ∀ b, (∃ e ∈ R.ex, blk e = b) →
    GoodS (QuadComplex.spS f) (R.ex.filter fun e => blk e = b)

/-- the goal -/
def Goal (S : QuadComplex Q) (K : Finset Q) (R : Ring Q) (blk : Sd Q → β) : Prop :=
  ∃ f, S.Paints K f ∧ QuadComplex.brk K f ≤ 1 ∧ ∀ b, (∃ e ∈ R.ex, blk e = b) →
    GoodS (QuadComplex.spS f) (R.ex.filter fun e => blk e = b)

variable (R) in
/-- the painting from the corners `w` and the axes `χ`, closed at `a j`: the arm is shifted by `m`, the fourth
side of the quad gets the pair `u` -/
def shut (j : Fin 3) (w χ : Sd Q → Col) (m : Col) (u : Col × Col) : Sd Q → Col × Col :=
  shutF R.B (fun s => w s + if s ∈ R.arm j then m else 0) χ (R.a j) u

theorem shut_zero (j : Fin 3) (w χ : Sd Q → Col) (u : Col × Col) :
    R.shut j w χ 0 u = shutF R.B w χ (R.a j) u := by
  unfold shut
  congr 1
  funext s
  rw [ite_self, add_zero]

/-- The axes agree on both sides of every link; the shift at `a j` is 0 or the axis of `a j`. -/
theorem caseInv (H : Rep S K R) {i : Fin 3} (j : Fin 3) {A : Trk Q → Trk Q → Prop}
    {φ : Trk Q → Col} (h : (R.D blk i).GoodOn A (R.kd blk i) ((R.L i).tks R.all) φ)
    {χ w : Sd Q → Col} (hφ : ∀ s, χ s = φ ((R.L i).tr s)) (h0 : ∀ s, s.1 ∈ K → χ s ≠ 0)
    (h2 : ∀ s, s.1 ∈ K → χ s.nx ≠ χ s) (h3 : ∀ s, χ (R.B.lk s) = χ s)
    (w1 : ∀ s, s.1 ∈ K → w s.nx = w s + χ s)
    (w2 : ∀ s, (R.L j).lk s ≠ s → w ((R.L j).lk s) = w s + χ s) {d : Col}
    (hd : w (R.B.lk (R.a j)) = w (R.a j) + χ (R.a j) + d) (hd' : d = 0 ∨ d = χ (R.a j)) :
    ∃ u, R.Fit S K blk (R.shut j w χ 0 u) := by
  have h1 : ∀ s, χ (op s) = χ s := fun s => by rw [hφ, hφ, Body.tr_op]
  have aK : (R.a j).1 ∈ K := H.bk ▸ a_K j
  have hop : ∀ s, s.1 ∈ K → w (op s) = w s + χ s + χ s.nx := fun s hs => by
    rw [← nx_nx, w1 s.nx hs, w1 s hs]
  have h4 : ∀ s, R.B.lk s ≠ s → s ≠ R.a j → s ≠ R.B.lk (R.a j) →
      χ (R.B.lk s) = χ s ∧ w (R.B.lk s) = w s + χ s := by
    intro s e1 e2 e3
    have e4 := L_of e2 e3
    refine ⟨h3 s, ?_⟩
    have := w2 s (by rw [e4]; exact e1)
    rwa [e4] at this
  obtain ⟨u1, u2, hu, hx, hb⟩ := close0 (w (R.a j)) (χ (R.a j)) (χ (R.a j).nx) d (h0 _ aK)
    (h0 (R.a j).nx aK) (h2 _ aK) hd'
  obtain ⟨f1, f2, f3⟩ := painter H j h0 (fun s _ => h1 s) h2 (fun s hs _ => w1 s hs) h4
    (A := (w (R.a j) + χ (R.a j) + d + χ (R.a j), w (R.a j) + χ (R.a j) + d))
    (B := (w (R.a j) + χ (R.a j), w (R.a j) + χ (R.a j) + χ (R.a j).nx))
    (C := (w (R.a j) + χ (R.a j) + χ (R.a j).nx, w (R.a j) + χ (R.a j) + χ (R.a j).nx + χ (R.a j)))
    (by rw [hd, h3]) (by unfold f0; rw [w1 _ aK]) (by unfold f0; rw [hop _ aK, h1]) hu hx hb
  refine ⟨(u1, u2), ?_⟩
  rw [shut_zero]
  refine ⟨f1, f2, fun b hb => fin H h hφ h0 h2 hop ?_ f3 hb⟩
  intro s hs
  obtain ⟨e1, _, _⟩ := L_ne hs
  rw [e1] at hs
  by_cases e2 : s = R.a j
  · subst e2; exact ⟨d, hd', hd⟩
  · by_cases e3 : s = R.B.lk (R.a j)
    · refine ⟨d, by rw [e3, h3]; exact hd', ?_⟩
      rw [e3, R.B.inv, h3, hd]
      have : ∀ x y z : Col, x = x + y + z + y + z := by decide +kernel
      exact this _ _ _
    · exact ⟨0, Or.inl rfl, by rw [(h4 s hs e2 e3).2, add_zero]⟩

/-- the axes of a good colouring -/
theorem axes (H : Rep S K R) {i : Fin 3} {A : Trk Q → Trk Q → Prop} {φ : Trk Q → Col}
    (hA : ∀ t u, (R.L i).Adj t u → A t u)
    (h : (R.D blk i).GoodOn A (R.kd blk i) ((R.L i).tks R.all) φ) :
    (∀ s : Sd Q, s.1 ∈ K → φ ((R.L i).tr s) ≠ 0) ∧
      ∀ s : Sd Q, s.1 ∈ K → φ ((R.L i).tr s.nx) ≠ φ ((R.L i).tr s) := by
  have hall : ∀ s : Sd Q, s.1 ∈ K → (R.L i).tr s ∈ (R.L i).tks R.all := fun s hs =>
    mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, H.bk ▸ hs⟩)
  exact ⟨fun s hs => h.ne0 _ (hall s hs), fun s hs => (h.prop _ (hall s hs) _ (hall s.nx hs)
    (hA _ _ ⟨s, H.bk ▸ hs, rfl, rfl⟩)).symm⟩

/-- **The two cuts have the same shift**, one half. -/
theorem shift_le (H : Rep S K R) {i j : Fin 3} {χ wi wj : Sd Q → Col}
    (h3 : ∀ s, χ (R.B.lk s) = χ s) (hij : R.a i ≠ R.a j) (hij' : R.a i ≠ R.B.lk (R.a j))
    (i1 : ∀ s, s.1 ∈ K → wi s.nx = wi s + χ s) (j1 : ∀ s, s.1 ∈ K → wj s.nx = wj s + χ s)
    (i2 : ∀ s, (R.L i).lk s ≠ s → wi ((R.L i).lk s) = wi s + χ s)
    (j2 : ∀ s, (R.L j).lk s ≠ s → wj ((R.L j).lk s) = wj s + χ s) {di dj : Col}
    (hi : wi (R.B.lk (R.a i)) = wi (R.a i) + χ (R.a i) + di)
    (hj : wj (R.B.lk (R.a j)) = wj (R.a j) + χ (R.a j) + dj) (c : Col) (hc : om dj c = 0) :
    om di c = 0 := by
  have c1 : ∀ x y z : Col, (x + z) + (y + z) = x + y := by decide +kernel
  have c2 : ∀ x y z d : Col, (x + z) + (y + z + d) = x + y + d := by decide +kernel
  have c3 : ∀ x y z d : Col, (x + z + d) + (y + z) = x + y + d := by decide +kernel
  let E : Sd Q → ZMod 2 := fun s => om (wi s + wj s) c
  have Enx : ∀ s, s.1 ∈ K → E s.nx = E s := fun s hs => by
    show om (wi s.nx + wj s.nx) c = _
    rw [i1 s hs, j1 s hs, c1]
  have Equad : ∀ s t : Sd Q, s.1 ∈ K → t.1 = s.1 → E t = E s := by
    intro s t hs ht
    rcases same_dir ht with (rfl | rfl) | (rfl | rfl)
    · rfl
    · rw [← nx_nx, Enx s.nx hs, Enx s hs]
    · exact Enx s hs
    · rw [← nx_nx, Enx s.nx.nx hs, Enx s.nx hs, Enx s hs]
  -- links other than the one at `a i`
  have Elk : ∀ s, R.B.lk s ≠ s → s ≠ R.a i → s ≠ R.B.lk (R.a i) → E (R.B.lk s) = E s := by
    intro s hs h4 h5
    have e1 := L_of h4 h5
    have e2 := i2 s (by rw [e1]; exact hs)
    rw [e1] at e2
    show om (wi (R.B.lk s) + wj (R.B.lk s)) c = om (wi s + wj s) c
    by_cases h6 : s = R.a j
    · rw [e2, h6, hj, c2, om_add, hc, add_zero]
    · by_cases h7 : s = R.B.lk (R.a j)
      · have e3 : wj (R.B.lk s) = wj s + χ s + dj := by
          rw [h7, R.B.inv, h3, hj]
          have : ∀ x y z : Col, x = x + y + z + y + z := by decide +kernel
          exact this _ _ _
        rw [e2, e3, c2, om_add, hc, add_zero]
      · have e4 := L_of h6 h7
        have e5 := j2 s (by rw [e4]; exact hs)
        rw [e4] at e5
        rw [e2, e5, c1]
  by_contra hne
  have aK : (R.a i).1 ∈ K := H.bk ▸ a_K i
  have lK : (R.B.lk (R.a i)).1 ∈ K := by rw [← H.bk]; exact R.B.lk_K (a_K i)
  have e0 : E (R.B.lk (R.a i)) = E (R.a i) + om di c := by
    show om (wi (R.B.lk (R.a i)) + wj (R.B.lk (R.a i))) c = om (wi (R.a i) + wj (R.a i)) c + _
    have e4 := L_of hij hij'
    have e5 := j2 (R.a i) (by rw [e4]; exact R.la i)
    rw [e4] at e5
    rw [hi, e5, c3, om_add]
  let Z : Finset Q := K.filter fun q => E (q, 0) = E (R.a i)
  have mZ : ∀ s : Sd Q, s.1 ∈ Z ↔ s.1 ∈ K ∧ E s = E (R.a i) := by
    intro s
    rw [mem_filter]
    refine and_congr_right fun hs => ?_
    rw [Equad s (s.1, 0) hs rfl]
  obtain ⟨p, h4, h5, h6⟩ := H.conn i Z (filter_subset _ _) ⟨_, (mZ (R.a i)).2 ⟨aK, rfl⟩⟩ (by
    intro h
    have h1 := ((mZ _).1 (h ▸ lK)).2
    rw [e0] at h1
    exact hne (by simpa using h1))
  have h7 : (R.L i).lk p ≠ p := fun h7 => h6 (h7.symm ▸ h4)
  obtain ⟨e1, e2, e3⟩ := L_ne h7
  rw [e1] at h5 h6 h7
  exact h6 ((mZ _).2 ⟨h5, (Elk p h7 e2 e3).trans ((mZ p).1 h4).2⟩)

/-- the shift at the cut -/
theorem exists_shift (x y : Col) : ∃ d, x = y + d :=
  ⟨x + y, by have : ∀ x y : Col, x = y + (x + y) := by decide +kernel
             exact this _ _⟩

/-- The axes are the same on both sides of all links if `c1` and `c2` have the same axis. -/
theorem inv_lk {i : Fin 3} {φ : Trk Q → Col} (h : φ (R.c1 i) = φ (R.c2 i)) (s : Sd Q) :
    φ ((R.L i).tr (R.B.lk s)) = φ ((R.L i).tr s) := by
  by_cases h1 : s = R.a i
  · subst h1; exact h.symm
  · by_cases h2 : s = R.B.lk (R.a i)
    · subst h2; rw [R.B.inv]; exact h
    · rw [← L_of h1 h2, Body.tr_lk]

/-- the same for the links of another level -/
theorem inv_L {i : Fin 3} {φ : Trk Q → Col} (h : φ (R.c1 i) = φ (R.c2 i)) (j : Fin 3) (s : Sd Q) :
    φ ((R.L i).tr ((R.L j).lk s)) = φ ((R.L i).tr s) := by
  rw [L_lk]; split_ifs
  · rfl
  · exact inv_lk h s

/-- **Case 1**: the ring track comes back to itself at level `i`. -/
theorem close_loop (H : Rep S K R) {i : Fin 3} (hi : R.c1 i = R.c2 i) {φ : Trk Q → Col}
    (h : (R.D blk i).GoodOn (R.L i).Adj (R.kd blk i) ((R.L i).tks R.all) φ) {w : Sd Q → Col}
    (w1 : ∀ s, s.1 ∈ K → w s.nx = w s + φ ((R.L i).tr s))
    (w2 : ∀ s, (R.L i).lk s ≠ s → w ((R.L i).lk s) = w s + φ ((R.L i).tr s)) :
    ∃ m u, R.Fit S K blk (R.shut i w (fun s => φ ((R.L i).tr s)) m u) := by
  obtain ⟨h0, h2⟩ := axes H (fun _ _ h => h) h
  have h3 := inv_lk (R := R) (i := i) (φ := φ) (by rw [hi])
  obtain ⟨d, hd⟩ := exists_shift (w (R.B.lk (R.a i))) (w (R.a i) + φ ((R.L i).tr (R.a i)))
  have aK : (R.a i).1 ∈ K := H.bk ▸ a_K i
  refine ⟨0, caseInv H i h (fun _ => rfl) h0 h2 h3 w1 w2 hd ?_⟩
  refine spS_lk' (w := w) (χ := fun s => φ ((R.L i).tr s)) (H.par _ (R.la i)) (h3 _) hd (h0 _ aK) ?_
  have hmem : R.B.lk (R.a i) ∈ (R.L i).tk (R.a i) := Body.tr_eq.1 hi.symm
  have hK : ∀ s ∈ (R.L i).tk (R.a i), s.1 ∈ K := fun s hs =>
    H.bk ▸ (Body.sat_tk (B := R.L i) (s := R.a i) (a_K i) s hs).1
  refine ends_neg (B := R.L i) ?_ ?_ hmem (R.la i).symm ?_ ?_
  · intro s hs
    have h5 := hK s hs
    refine spS_op (h0 s h5) (h0 s.nx h5) (h2 s h5) (by simp only [Body.tr_op]) ?_
    rw [← nx_nx, w1 s.nx h5, w1 s h5]
  · intro s _ hs'
    obtain ⟨h4, h5, h6⟩ := L_ne hs'
    have h7 := w2 s hs'
    rw [h4] at h7 ⊢
    rw [h4] at hs'
    exact spS_lk (H.par s hs') (h3 s) (d := 0) (by rw [add_zero]; exact h7) (Or.inl rfl)
  · rw [L_lk, ite_eq_left (Or.inl rfl)]
  · rw [L_lk, ite_eq_left (Or.inr rfl)]

/-- **Case 2**: a good colouring at level `i` with the two further edges, so there are three different axes at
the quad of `a i`. -/
theorem close_level (H : Rep S K R) {i : Fin 3} {φ : Trk Q → Col}
    (h : (R.D blk i).GoodOn (R.AdjP i) (R.kd blk i) ((R.L i).tks R.all) φ) {w : Sd Q → Col}
    (w1 : ∀ s, s.1 ∈ K → w s.nx = w s + φ ((R.L i).tr s))
    (w2 : ∀ s, (R.L i).lk s ≠ s → w ((R.L i).lk s) = w s + φ ((R.L i).tr s)) :
    ∃ m u, R.Fit S K blk (R.shut i w (fun s => φ ((R.L i).tr s)) m u) := by
  obtain ⟨h0, h2⟩ := axes H (fun _ _ h => Or.inl h) h
  have aK : (R.a i).1 ∈ K := H.bk ▸ a_K i
  have lK : (R.B.lk (R.a i)).1 ∈ K := by rw [← H.bk]; exact R.B.lk_K (a_K i)
  have hall : ∀ s : Sd Q, s.1 ∈ K → (R.L i).tr s ∈ (R.L i).tks R.all := fun s hs =>
    mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, H.bk ▸ hs⟩)
  let χ : Sd Q → Col := fun s => φ ((R.L i).tr s)
  have n1 : χ (R.a i) ≠ χ (R.B.lk (R.a i)) :=
    h.prop _ (hall _ aK) _ (hall _ lK) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have n2 : χ (R.B.lk (R.a i)) ≠ χ (R.a i).nx :=
    h.prop _ (hall _ lK) _ (hall (R.a i).nx aK) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have n3 : χ (R.a i).nx ≠ χ (R.a i) := h2 _ aK
  have h1 : ∀ s, χ (op s) = χ s := fun s => by simp only [χ, Body.tr_op]
  have hthird : χ (R.a i).nx = χ (R.a i) + χ (R.B.lk (R.a i)) := 
    third _ _ _ (h0 _ aK) (h0 _ lK) (h0 (R.a i).nx aK) n1 n2 n3
  have w1 : ∀ s, s.1 ∈ K → w s.nx = w s + χ s := w1
  have w2 : ∀ s, (R.L i).lk s ≠ s → w ((R.L i).lk s) = w s + χ s := w2
  have wop : ∀ s, s.1 ∈ K → w (op s) = w s + χ s + χ s.nx := fun s hs => by
    rw [← nx_nx, w1 s.nx hs, w1 s hs]
  obtain ⟨m, u1, u2, hu, hx, hb⟩ := close1 (w (op (R.a i))) (w (R.B.lk (R.a i))) (χ (R.a i))
    (χ (R.B.lk (R.a i))) (h0 _ aK) (h0 _ lK) n1
  let v : Sd Q → Col := fun s => if s ∈ R.arm i then m else 0
  have v1 : ∀ s, s ∈ R.arm i → v s = m := fun s hs => ite_eq_left hs
  have v0 : ∀ s, s ∉ R.arm i → v s = 0 := fun s hs => ite_eq_right hs
  have vop : ∀ s, v (op s) = v s := fun s => by
    by_cases hs : s ∈ R.arm i
    · rw [v1 s hs, v1 _ ((R.armS i).op_iff.2 hs)]
    · rw [v0 s hs, v0 _ fun h => hs ((R.armS i).op_iff.1 h)]
  have vlk : ∀ s, v (R.B.lk s) = v s := fun s => by
    by_cases hs : s ∈ R.arm i
    · rw [v1 s hs, v1 _ ((R.armS i).lk_iff.2 hs)]
    · rw [v0 s hs, v0 _ fun h => hs ((R.armS i).lk_iff.1 h)]
  have vnx : ∀ s, s.1 ≠ (R.a i).1 → v s.nx = v s := fun s hq => by
    by_cases hs : s ∈ R.arm i
    · have : s.nx ∈ R.arm i := by by_contra h; exact hq (R.armQ i s hs h)
      rw [v1 s hs, v1 _ this]
    · have : s.nx ∉ R.arm i := by
        intro h
        refine hq (R.armQ i s.nx h ?_)
        rw [nx_nx]; exact fun h => hs ((R.armS i).op_iff.1 h)
      rw [v0 s hs, v0 _ this]
  have ac : ∀ x y z : Col, x + y + z = x + z + y := by decide +kernel
  have ac4 : ∀ x y z t : Col, x + y + z + t = x + t + y + z := by decide +kernel
  have wn : w (R.a i).nx = w (op (R.a i)) + χ (R.a i).nx := by
    rw [wop _ aK, w1 _ aK]
    have : ∀ x y : Col, x = x + y + y := by decide
    exact this _ _
  obtain ⟨f1, f2, f3⟩ := painter H i (χ := χ) (w := fun s => w s + v s) h0 (fun s _ => h1 s) h2
    (fun s hs hq => by
      show w s.nx + v s.nx = w s + v s + χ s
      rw [vnx s hq, w1 s hs]; exact ac _ _ _)
    (fun s hs hs1 hs2 => by
      have e4 := L_of hs1 hs2
      have e5 := w2 s (by rw [e4]; exact hs)
      have e6 : χ (R.B.lk s) = χ s := by
        show φ _ = φ _
        rw [← e4, Body.tr_lk]
      rw [e4] at e5
      refine ⟨e6, ?_⟩
      show w (R.B.lk s) + v (R.B.lk s) = w s + v s + χ s
      rw [vlk, e5]; exact ac _ _ _)
    (A := (w (R.B.lk (R.a i)) + χ (R.B.lk (R.a i)), w (R.B.lk (R.a i))))
    (B := (w (op (R.a i)) + (χ (R.a i) + χ (R.B.lk (R.a i))) + m, w (op (R.a i)) + m))
    (C := (w (op (R.a i)), w (op (R.a i)) + χ (R.a i)))
    (by rw [v0 _ (lka_arm i i), add_zero])
    (by
      unfold f0
      simp only []
      rw [v1 _ (R.armn i), wn, hthird]
      have : ∀ x y z : Col, x + z = x + y + z + y := by decide +kernel
      rw [← this])
    (by
      unfold f0
      simp only []
      rw [vop, v0 _ (R.arma i i), add_zero, h1]) hu hx hb
  refine ⟨m, (u1, u2), f1, f2, fun b hb => fin H h (fun _ => rfl) h0 h2 ?_ ?_ f3 hb⟩
  · intro s hs
    show w (op s) + v (op s) = w s + v s + χ s + χ s.nx
    rw [vop, wop s hs]
    exact ac4 _ _ _ _
  · intro s hs
    obtain ⟨e4, _, _⟩ := L_ne hs
    refine ⟨0, Or.inl rfl, ?_⟩
    have e5 := w2 s hs
    rw [e4] at e5
    show w (R.B.lk s) + v (R.B.lk s) = w s + v s + χ s + 0
    rw [vlk, e5, add_zero]; exact ac _ _ _

/-- **Case 3**: a good colouring at level 0 in which the three ring tracks have the three axes. -/
theorem close_common (H : Rep S K R) {Φ : Trk Q → Col}
    (h : (R.D blk 0).GoodOn (R.L 0).Adj (R.kd blk 0) ((R.L 0).tks R.all) Φ) (e2 : Φ (R.c2 0) = dd 0)
    (e1 : ∀ i, Φ ((R.L 0).tr (R.a i)) = dd i) {w : Fin 3 → Sd Q → Col}
    (w1 : ∀ j s, s.1 ∈ K → w j s.nx = w j s + Φ ((R.L 0).tr s))
    (w2 : ∀ j s, (R.L j).lk s ≠ s → w j ((R.L j).lk s) = w j s + Φ ((R.L 0).tr s)) :
    ∃ j m u, R.Fit S K blk (R.shut j (w j) (fun s => Φ ((R.L 0).tr s)) m u) := by
  obtain ⟨h0, h2⟩ := axes H (fun _ _ h => h) h
  have h12 : Φ (R.c1 0) = Φ (R.c2 0) := (e1 0).trans e2.symm
  have h3 := inv_lk (R := R) (i := 0) (φ := Φ) h12
  obtain ⟨d, hd⟩ := exists_shift (w 0 (R.B.lk (R.a 0))) (w 0 (R.a 0) + Φ ((R.L 0).tr (R.a 0)))
  by_cases hd0 : d = 0
  · exact ⟨0, 0, caseInv H 0 h (fun _ => rfl) h0 h2 h3 (w1 0) (w2 0) hd (Or.inl hd0)⟩
  obtain ⟨j, hj⟩ : ∃ j, d = dd j := by
    have : ∀ d : Col, d ≠ 0 → ∃ j, d = dd j := by decide +kernel
    exact this d hd0
  by_cases hj0 : j = 0
  · subst hj0
    exact ⟨0, 0, caseInv H 0 h (fun _ => rfl) h0 h2 h3 (w1 0) (w2 0) hd (Or.inr (hj.trans (e1 0).symm))⟩
  obtain ⟨d', hd'⟩ := exists_shift (w j (R.B.lk (R.a j))) (w j (R.a j) + Φ ((R.L 0).tr (R.a j)))
  have dinj : dd j ≠ dd 0 := by
    have : ∀ j : Fin 3, j ≠ 0 → dd j ≠ dd 0 := by decide
    exact this j hj0
  have m1 : R.a 0 ≠ R.a j := fun h => dinj (by rw [← e1 0, ← e1 j, h])
  have m2 : R.a 0 ≠ R.B.lk (R.a j) := fun h => dinj (by rw [← e1 0, ← e1 j, h, h3])
  have m3 : R.a j ≠ R.B.lk (R.a 0) := fun h => dinj (by rw [← e1 0, ← e1 j, h, h3])
  have hdd : d' = d := by
    refine om_ext _ _ fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · exact shift_le H (χ := fun s => Φ ((R.L 0).tr s)) h3 m1 m2 (w1 0) (w1 j) (w2 0) (w2 j) hd hd' c hc
    · exact shift_le H (χ := fun s => Φ ((R.L 0).tr s)) h3 m1.symm m3 (w1 j) (w1 0) (w2 j) (w2 0) hd' hd c hc
  exact ⟨j, 0, caseInv H j h (fun _ => rfl) h0 h2 h3 (w1 j) (w2 j) hd'
    (Or.inr (hdd.trans (hj.trans (e1 j).symm)))⟩

/-- **Proposition R** for a ring region. -/
theorem goal (H : Rep S K R) : R.Goal S K blk := by
  -- corners from axes, at any cut
  have getw : ∀ (i j : Fin 3) (φ : Trk Q → Col),
      (∀ s, φ ((R.L i).tr ((R.L j).lk s)) = φ ((R.L i).tr s)) →
      ∃ w : Sd Q → Col, (∀ s, s.1 ∈ K → w s.nx = w s + φ ((R.L i).tr s)) ∧
        ∀ s, (R.L j).lk s ≠ s → w ((R.L j).lk s) = w s + φ ((R.L i).tr s) := by
    intro i j φ h
    obtain ⟨w, w1, w2⟩ := pot (B := R.L j) (R.tree j) (fun s => φ ((R.L i).tr s))
      (fun s _ => by rw [Body.tr_op]) h
    exact ⟨w, fun s hs => w1 s (H.bk.symm ▸ hs), w2⟩
  by_cases hl : ∀ i, R.c1 i ≠ R.c2 i
  swap
  · push Not at hl
    obtain ⟨i, hi⟩ := hl
    obtain ⟨φ, h⟩ := plain (R := R) (blk := blk) i
    obtain ⟨w, w1, w2⟩ := getw i i φ fun s => by rw [Body.tr_lk]
    obtain ⟨m, u, hf⟩ := close_loop H hi h w1 w2
    exact ⟨_, hf⟩
  rcases mixed (R := R) (blk := blk) hl with ⟨i, φ, h⟩ | ⟨Φ, h, e2, e1⟩
  · obtain ⟨w, w1, w2⟩ := getw i i φ fun s => by rw [Body.tr_lk]
    obtain ⟨m, u, hf⟩ := close_level H h w1 w2
    exact ⟨_, hf⟩
  · choose w w1 w2 using fun j => getw 0 j Φ (inv_L ((e1 0).trans e2.symm) j)
    obtain ⟨j, m, u, hf⟩ := close_common H h e2 e1 w1 w2
    exact ⟨_, hf⟩

end Ring
end RightAngle
