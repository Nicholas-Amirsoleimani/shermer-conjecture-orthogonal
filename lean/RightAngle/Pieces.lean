module

public import RightAngle.Plane
public import RightAngle.Net

/-! # The net of a complex; blocks do not cross

The pieces are the regions and the single straight quads (`region q = {q}` for a straight `q`).
`lk` are the links at which one of the two quads is straight. `Look K s A`: looking out of the side
`s` one sees the tree `A` with the quads `K`. `noCross`: in the plane the net has no crossing at
the pieces which are trees. -/

@[expose] public section

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RightAngle
namespace QuadComplex
variable {Q : Type*} [Fintype Q] (S : QuadComplex Q)

/-- the other side of a soft link (`s` itself if there is none) -/
def lk (s : Sd Q) : Sd Q :=
  match S.glue s with
  | some t => if S.Straight s.1 ∨ S.Straight t.1 then t else s
  | none => s

variable {S}

theorem lk_none {s : Sd Q} (h : S.glue s = none) : S.lk s = s := by simp [lk, h]
theorem lk_soft {s t : Sd Q} (h : S.glue s = some t) (h' : S.Straight s.1 ∨ S.Straight t.1) :
    S.lk s = t := by simp [lk, h, h']
theorem lk_hard {s t : Sd Q} (h : S.glue s = some t) (h' : ¬ (S.Straight s.1 ∨ S.Straight t.1)) :
    S.lk s = s := by simp only [lk, h, h', ite_false]
theorem lk_ne {s : Sd Q} (h : S.lk s ≠ s) :
    S.glue s = some (S.lk s) ∧ (S.Straight s.1 ∨ S.Straight (S.lk s).1) := by
  rcases h1 : S.glue s with _ | t
  · exact absurd (lk_none h1) h
  · by_cases h2 : S.Straight s.1 ∨ S.Straight t.1
    · rw [lk_soft h1 h2]; exact ⟨rfl, h2⟩
    · exact absurd (lk_hard h1 h2) h

theorem lk_lk (s : Sd Q) : S.lk (S.lk s) = s := by
  by_cases h : S.lk s = s
  · rw [h, h]
  · obtain ⟨h1, h2⟩ := lk_ne h
    exact lk_soft (S.symm _ _ h1) h2.symm

theorem Adj.symm {q q' : Q} (h : S.Adj q q') : S.Adj q' q := by
  obtain ⟨s, t, h1, h2, h3⟩ := h
  exact ⟨t, s, S.symm _ _ h1, h3, h2⟩

theorem RegAdj.symm {q q' : Q} (h : S.RegAdj q q') : S.RegAdj q' q :=
  ⟨Adj.symm h.1, h.2.2, h.2.1⟩

theorem mem_region {q q' : Q} : q' ∈ S.region q ↔ Relation.ReflTransGen S.RegAdj q q' := by
  simp [region]

theorem region_self (q : Q) : q ∈ S.region q := mem_region.2 .refl

theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ x y, r x y → r y x) {x y : α}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact .head (hr _ _ h2) ih

theorem region_symm {q q' : Q} (h : q' ∈ S.region q) : q ∈ S.region q' :=
  mem_region.2 (rtg_symm (fun _ _ h => RegAdj.symm h) (mem_region.1 h))

theorem region_eq {q q' : Q} (h : q' ∈ S.region q) : S.region q' = S.region q := by
  ext x
  constructor
  · exact fun h' => mem_region.2 ((mem_region.1 h).trans (mem_region.1 h'))
  · exact fun h' => mem_region.2 ((mem_region.1 (region_symm h)).trans (mem_region.1 h'))

theorem region_straight {q : Q} (h : S.Straight q) : S.region q = {q} := by
  ext x
  rw [mem_region, mem_singleton]
  constructor
  · intro h'
    rcases Relation.ReflTransGen.cases_head h' with h1 | ⟨y, h1, _⟩
    · exact h1.symm
    · exact absurd h h1.2.1
  · rintro rfl; exact .refl

/-- A hard link stays in the region. -/
theorem region_hard {s t : Sd Q} (h : S.glue s = some t) (h' : S.lk s = s) :
    S.region t.1 = S.region s.1 := by
  have h1 : ¬ (S.Straight s.1 ∨ S.Straight t.1) := by
    intro h2
    rw [lk_soft h h2] at h'
    exact S.glue_ne h h'.symm
  push Not at h1
  exact region_eq (mem_region.2 (.single ⟨⟨s, t, h, rfl, rfl⟩, h1⟩))

variable (S)

/-- the piece of a side -/
def nd (s : Sd Q) : Finset Q := S.region s.1

/-- **The net of a complex.** -/
def net : Net S.nd where
  X := univ.image S.region
  lk := S.lk
  inv := lk_lk
  mem p _ := mem_image_of_mem _ (mem_univ _)

variable {S}

theorem net_conn (hc : S.Connected) : S.net.Conn S.net.X := by
  intro Z hZ hne hZX
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK⟩ := hne
  obtain ⟨q, _, rfl⟩ := mem_image.1 (hZ hK)
  apply hZX
  refine subset_antisymm hZ fun K' hK' => ?_
  obtain ⟨q', _, rfl⟩ := mem_image.1 hK'
  clear hK'
  have h := hc.2 q q'
  induction h with
  | refl => exact hK
  | @tail y z _ hyz ih =>
    have hy := ih (mem_univ _)
    obtain ⟨s, t, h1, rfl, rfl⟩ := hyz
    by_cases h2 : S.lk s = s
    · rw [region_hard h1 h2]; exact hy
    · have h3 := (lk_ne h2).1
      rw [h1] at h3
      have h4 := hcon s hy (mem_image_of_mem _ (mem_univ _))
      have h5 : S.net.lk s = t := (Option.some.inj h3).symm
      rw [h5] at h4
      exact h4

/-- a step inside the pieces `A` -/
def Within (S : QuadComplex Q) (A : Finset (Finset Q)) (x y : Q) : Prop :=
  S.Adj x y ∧ S.region x ∈ A ∧ S.region y ∈ A

theorem net_path {A : Finset (Finset Q)} (hA : S.net.Conn A) {x y : Q} (hx : S.region x ∈ A)
    (hy : S.region y ∈ A) : Relation.ReflTransGen (S.Within A) x y := by
  have hreg : ∀ {z w : Q}, S.region z ∈ A → w ∈ S.region z →
      Relation.ReflTransGen (S.Within A) z w := by
    intro z w hz hw
    have h := mem_region.1 hw
    clear hw
    induction h with
    | refl => exact .refl
    | @tail u v hu huv ih =>
      have e1 : S.region u = S.region z := region_eq (mem_region.2 hu)
      have e2 : S.region v = S.region z := region_eq (mem_region.2 (hu.tail huv))
      exact ih.tail ⟨huv.1, by rw [e1]; exact hz, by rw [e2]; exact hz⟩
  let Z := A.filter fun K => ∀ w ∈ K, Relation.ReflTransGen (S.Within A) x w
  have hZ : Z = A := by
    by_contra hne
    obtain ⟨p, p1, p2, p3⟩ := hA Z (filter_subset _ _) ⟨_, mem_filter.2 ⟨hx, fun w hw =>
      hreg hx hw⟩⟩ hne
    obtain ⟨p4, p5⟩ := mem_filter.1 p1
    apply p3
    refine mem_filter.2 ⟨p2, fun w hw => ?_⟩
    have h1 := p5 p.1 (region_self _)
    by_cases h2 : S.lk p = p
    · have h3 : S.net.lk p = p := h2
      rw [h3] at p3
      exact absurd p1 p3
    · refine (h1.tail ⟨⟨p, S.lk p, (lk_ne h2).1, rfl, rfl⟩, p4, p2⟩).trans (hreg p2 hw)
  have h1 : S.region y ∈ Z := by rw [hZ]; exact hy
  exact (mem_filter.1 h1).2 y (region_self _)

/-! ## What is seen from a side -/

variable (S)

/-- Looking out of the side `s` one sees the tree `A` with the quads `K`. -/
inductive Look : Finset Q → Sd Q → Side (Sd Q) → Prop
  | wall (s : Sd Q) : S.glue s = none → Look ∅ s .closed
  | exit (s : Sd Q) : S.lk s ≠ s → Look ∅ s (.exit s)
  | quad (s t : Sd Q) {K1 K2 K3 : Finset Q} {A1 A2 A3 : Side (Sd Q)} :
      S.glue s = some t → S.lk s = s → Look K1 t.nx A1 → Look K2 t.nx.nx A2 →
      Look K3 t.nx.nx.nx A3 → t.1 ∉ K1 → t.1 ∉ K2 → t.1 ∉ K3 → Disjoint K1 K2 →
      Disjoint K1 K3 → Disjoint K2 K3 → s.1 ∉ insert t.1 (K1 ∪ (K2 ∪ K3)) →
      Look (insert t.1 (K1 ∪ (K2 ∪ K3))) s (.quad A1 A2 A3)

/-- The tree `T` shows the piece `K`: seen from the side 0 of a quad `q0` of `K`. -/
def Shows (K : Finset Q) (T : QuadTree (Sd Q)) : Prop :=
  ∃ (q0 : Q) (K0 K1 K2 K3 : Finset Q) (A0 A1 A2 A3 : Side (Sd Q)),
    S.Look K0 (q0, 0) A0 ∧ S.Look K1 (q0, 1) A1 ∧ S.Look K2 (q0, 2) A2 ∧ S.Look K3 (q0, 3) A3 ∧
    q0 ∉ K0 ∧ q0 ∉ K1 ∧ q0 ∉ K2 ∧ q0 ∉ K3 ∧ Disjoint K1 K2 ∧ Disjoint K1 K3 ∧ Disjoint K2 K3 ∧
    Disjoint K0 K1 ∧ Disjoint K0 K2 ∧ Disjoint K0 K3 ∧
    K = insert q0 (K0 ∪ (K1 ∪ (K2 ∪ K3))) ∧ T = ⟨.quad A1 A2 A3, A0⟩

variable {S}

theorem Look.exit_mem {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    ∀ e ∈ A.exits, S.lk e ≠ e ∧ ((e = s ∧ K = ∅) ∨ e.1 ∈ K) := by
  induction h with
  | wall s h => intro e he; simp [Side.exits] at he
  | exit s h =>
    intro e he
    simp only [Side.exits, List.mem_singleton] at he
    subst he; exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
  | quad s t _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro e he
    simp only [Side.exits, List.mem_append] at he
    simp only [mem_insert, mem_union]
    rcases he with he | he | he
    · obtain ⟨h1, h2 | h2⟩ := ih1 e he
      · exact ⟨h1, Or.inr (Or.inl (by rw [h2.1]; rfl))⟩
      · exact ⟨h1, Or.inr (Or.inr (Or.inl h2))⟩
    · obtain ⟨h1, h2 | h2⟩ := ih2 e he
      · exact ⟨h1, Or.inr (Or.inl (by rw [h2.1]; rfl))⟩
      · exact ⟨h1, Or.inr (Or.inr (Or.inr (Or.inl h2)))⟩
    · obtain ⟨h1, h2 | h2⟩ := ih3 e he
      · exact ⟨h1, Or.inr (Or.inl (by rw [h2.1]; rfl))⟩
      · exact ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr h2)))⟩

theorem fin4 : ∀ i j : Fin 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by decide

theorem side_cases (t e : Sd Q) (h : e.1 = t.1) :
    e = t ∨ e = t.nx ∨ e = t.nx.nx ∨ e = t.nx.nx.nx := by
  obtain ⟨q, i⟩ := t
  obtain ⟨q', j⟩ := e
  simp only at h; subst h
  simp only [Sd.nx, Prod.mk.injEq, true_and]
  exact fin4 i j

/-- All exits are seen. -/
theorem Look.mem_exits {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    ∀ e : Sd Q, S.lk e ≠ e → e = s ∨ e.1 ∈ K → e ∈ A.exits := by
  induction h with
  | wall s h =>
    rintro e he (rfl | h')
    · exact absurd (lk_none h) he
    · exact absurd h' (notMem_empty _)
  | exit s h =>
    rintro e he (rfl | h')
    · simp [Side.exits]
    · exact absurd h' (notMem_empty _)
  | quad s t h1 h2 _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    intro e he h'
    simp only [Side.exits, List.mem_append]
    have ht : S.lk t = t := by
      by_contra h3
      have h4 := (lk_ne h3).1
      rw [S.symm _ _ h1] at h4
      have h5 := lk_lk (S := S) t
      rw [← Option.some.inj h4, h2] at h5
      exact S.glue_ne h1 h5
    rcases h' with rfl | h'
    · exact absurd h2 he
    · simp only [mem_insert, mem_union] at h'
      rcases h' with h' | h' | h' | h'
      · rcases side_cases t e h' with rfl | rfl | rfl | rfl
        · exact absurd ht he
        · exact Or.inl (ih1 _ he (Or.inl rfl))
        · exact Or.inr (Or.inl (ih2 _ he (Or.inl rfl)))
        · exact Or.inr (Or.inr (ih3 _ he (Or.inl rfl)))
      · exact Or.inl (ih1 _ he (Or.inr h'))
      · exact Or.inr (Or.inl (ih2 _ he (Or.inr h')))
      · exact Or.inr (Or.inr (ih3 _ he (Or.inr h')))

theorem fin4_ne : ∀ i : Fin 4, i + 1 ≠ i + 1 + 1 ∧ i + 1 ≠ i + 1 + 1 + 1 ∧ i + 1 + 1 ≠ i + 1 + 1 + 1 := by
  decide

/-- lists of exits seen from different sides of a quad have nothing in common -/
theorem look_disj {q : Q} {K K' : Finset Q} {i j : Fin 4} {A A' : Side (Sd Q)}
    (h : S.Look K (q, i) A) (h' : S.Look K' (q, j) A') (hij : i ≠ j) (hq : q ∉ K) (hq' : q ∉ K')
    (hd : Disjoint K K') : ∀ e ∈ A.exits, ∀ e' ∈ A'.exits, e ≠ e' := by
  rintro e he _ he' rfl
  have h1 := (h.exit_mem e he).2
  have h2 := (h'.exit_mem e he').2
  rcases h1 with ⟨h1, _⟩ | h1 <;> rcases h2 with ⟨h2, _⟩ | h2
  · rw [h1] at h2; exact hij (congrArg Prod.snd h2)
  · rw [h1] at h2; exact hq' h2
  · rw [h2] at h1; exact hq h1
  · exact Finset.disjoint_left.1 hd h1 h2

theorem Look.nodup {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A) :
    A.exits.Nodup := by
  induction h with
  | wall s h => simp [Side.exits]
  | exit s h => simp [Side.exits]
  | quad s t _ _ l1 l2 l3 n1 n2 n3 d1 d2 d3 _ ih1 ih2 ih3 =>
    obtain ⟨q, i⟩ := t
    obtain ⟨e1, e2, e3⟩ := fin4_ne i
    simp only [Side.exits, List.nodup_append, List.mem_append]
    refine ⟨ih1, ⟨ih2, ih3, look_disj l2 l3 e3 n2 n3 d3⟩, ?_⟩
    rintro a ha b (hb | hb)
    · exact look_disj l1 l2 e1 n1 n2 d1 a ha b hb
    · exact look_disj l1 l3 e2 n1 n3 d2 a ha b hb

theorem Shows.nodup {K : Finset Q} {T : QuadTree (Sd Q)} (h : S.Shows K T) : T.exits.Nodup := by
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, l0, l1, l2, l3, n0, n1, n2, n3, d12, d13, d23, d01,
    d02, d03, rfl, rfl⟩ := h
  simp only [QuadTree.exits, Side.exits, List.nodup_append, List.mem_append]
  refine ⟨⟨l1.nodup, ⟨l2.nodup, l3.nodup, look_disj l2 l3 (by decide) n2 n3 d23⟩, ?_⟩, l0.nodup, ?_⟩
  · rintro a ha b (hb | hb)
    · exact look_disj l1 l2 (by decide) n1 n2 d12 a ha b hb
    · exact look_disj l1 l3 (by decide) n1 n3 d13 a ha b hb
  · rintro a (ha | ha | ha) b hb
    · exact look_disj l1 l0 (by decide) n1 n0 d01.symm a ha b hb
    · exact look_disj l2 l0 (by decide) n2 n0 d02.symm a ha b hb
    · exact look_disj l3 l0 (by decide) n3 n0 d03.symm a ha b hb

theorem Shows.mem {K : Finset Q} {T : QuadTree (Sd Q)} (h : S.Shows K T) (e : Sd Q) :
    e ∈ T.exits ↔ S.lk e ≠ e ∧ e.1 ∈ K := by
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, l0, l1, l2, l3, n0, n1, n2, n3, d12, d13, d23, d01,
    d02, d03, rfl, rfl⟩ := h
  simp only [QuadTree.exits, Side.exits, List.mem_append, mem_insert, mem_union]
  constructor
  · rintro ((he | he | he) | he)
    · obtain ⟨h1, ⟨rfl, _⟩ | h2⟩ := l1.exit_mem e he <;> tauto
    · obtain ⟨h1, ⟨rfl, _⟩ | h2⟩ := l2.exit_mem e he <;> tauto
    · obtain ⟨h1, ⟨rfl, _⟩ | h2⟩ := l3.exit_mem e he <;> tauto
    · obtain ⟨h1, ⟨rfl, _⟩ | h2⟩ := l0.exit_mem e he <;> tauto
  · rintro ⟨h1, h2 | h2 | h2 | h2 | h2⟩
    · rcases side_cases (q0, 0) e h2 with h3 | h3 | h3 | h3
      · exact Or.inr (l0.mem_exits e h1 (Or.inl h3))
      · exact Or.inl (Or.inl (l1.mem_exits e h1 (Or.inl h3)))
      · exact Or.inl (Or.inr (Or.inl (l2.mem_exits e h1 (Or.inl h3))))
      · exact Or.inl (Or.inr (Or.inr (l3.mem_exits e h1 (Or.inl h3))))
    · exact Or.inr (l0.mem_exits e h1 (Or.inr h2))
    · exact Or.inl (Or.inl (l1.mem_exits e h1 (Or.inr h2)))
    · exact Or.inl (Or.inr (Or.inl (l2.mem_exits e h1 (Or.inr h2))))
    · exact Or.inl (Or.inr (Or.inr (l3.mem_exits e h1 (Or.inr h2))))

/-! ## The walk round a piece -/

/-- `phi` along a list of exits, starting with the value `x` -/
def Along (f p : Sd Q → F2) (x : F2) (l : List (Sd Q)) : Prop :=
  ∀ l1 e l2, l = l1 ++ e :: l2 → p e = x + (l1.map f).sum

theorem Along.append {f p : Sd Q → F2} {x : F2} {l l' : List (Sd Q)} (h : Along f p x l)
    (h' : Along f p (x + (l.map f).sum) l') : Along f p x (l ++ l') := by
  intro l1 e l2 he
  rcases List.append_eq_append_iff.1 he with ⟨a, rfl, h2⟩ | ⟨a, h1, h2⟩
  · rw [h' a e l2 h2, List.map_append, List.sum_append, add_assoc]
  · rcases a with _ | ⟨y, a⟩
    · simp only [List.append_nil, List.nil_append] at h1 h2
      have := h' [] e l2 h2.symm
      rw [this, h1]; simp
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact h l1 e a h1

theorem Look.along {K : Finset Q} {s : Sd Q} {A : Side (Sd Q)} (h : S.Look K s A)
    {f p : Sd Q → F2} (hp : p ∈ S.Bd) (hf : ∀ s, f s = p s + p s.nx) :
    Along f p (p s) A.exits ∧ p s.nx = p s + (A.exits.map f).sum := by
  have hc : ∀ a b : F2, b = a + (a + b) := by decide
  induction h with
  | wall s h =>
    refine ⟨fun l1 e l2 he => ?_, ?_⟩
    · simp [Side.exits] at he
    · simp [Side.exits, hp.1 s h]
  | exit s h =>
    refine ⟨fun l1 e l2 he => ?_, ?_⟩
    · simp only [Side.exits] at he
      rcases l1 with _ | ⟨y, l1⟩
      · simp only [List.nil_append, List.cons.injEq] at he
        rw [← he.1]; simp
      · simp at he
    · simp only [Side.exits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hf]; exact hc _ _
  | quad s t h1 h2 _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    have e1 : p t.nx = p s := hp.2 s t h1
    have e2 : p s.nx = p t := hp.2 t s (S.symm _ _ h1)
    have e3 : t.nx.nx.nx.nx = t := nx4 t
    rw [e1] at ih1
    rw [ih1.2] at ih2
    rw [ih2.2] at ih3
    rw [e3] at ih3
    refine ⟨ih1.1.append (ih2.1.append ih3.1), ?_⟩
    rw [e2, ih3.2]
    simp only [Side.exits, List.map_append, List.sum_append, add_assoc]

/-- Along the exits of a piece `phi` changes only at the exits with `f = 1`. -/
theorem Shows.along {K : Finset Q} {T : QuadTree (Sd Q)} (h : S.Shows K T)
    {f p : Sd Q → F2} (hp : p ∈ S.Bd) (hf : ∀ s, f s = p s + p s.nx) :
    ∃ x, Along f p x T.exits := by
  obtain ⟨q0, K0, K1, K2, K3, A0, A1, A2, A3, l0, l1, l2, l3, n0, n1, n2, n3, d12, d13, d23, d01,
    d02, d03, rfl, rfl⟩ := h
  have i1 := l1.along hp hf
  have i2 := l2.along hp hf
  have i3 := l3.along hp hf
  have i0 := l0.along hp hf
  have e1 : (Sd.nx (q0, 1) : Sd Q) = (q0, 2) := rfl
  have e2 : (Sd.nx (q0, 2) : Sd Q) = (q0, 3) := rfl
  have e3 : (Sd.nx (q0, 3) : Sd Q) = (q0, 0) := rfl
  rw [e1] at i1
  rw [e2, i1.2] at i2
  rw [e3, i2.2] at i3
  rw [i3.2] at i0
  refine ⟨p (q0, 1), ?_⟩
  have h1 := (i1.1.append (i2.1.append i3.1))
  refine h1.append ?_
  have h2 := i0.1
  simp only [List.map_append, List.sum_append]
  rw [← add_assoc, ← add_assoc]
  exact h2

/-- Four exits `a, c, b, d` in this order, `f = 1` at `a, b` and 0 at the others: `phi` has
different values at `c` and `d`. -/
theorem along_ne {f p : Sd Q → F2} {x : F2} {l : List (Sd Q)} (h : Along f p x l) (hl : l.Nodup)
    {a c b d : Sd Q} (hs : [a, c, b, d].Sublist l) (hb : f b = 1)
    (h0 : ∀ e ∈ l, e ≠ a → e ≠ b → f e = 0) : p c ≠ p d := by
  obtain ⟨r1, r2, rfl, ha, hs⟩ := List.cons_sublist_iff.1 hs
  obtain ⟨r3, r4, rfl, hc, hs⟩ := List.cons_sublist_iff.1 hs
  obtain ⟨r5, r6, rfl, hb', hs⟩ := List.cons_sublist_iff.1 hs
  have hd : d ∈ r6 := by simpa using hs
  obtain ⟨u1, u2, rfl⟩ := List.append_of_mem hc
  obtain ⟨v1, v2, rfl⟩ := List.append_of_mem hb'
  obtain ⟨w1, w2, rfl⟩ := List.append_of_mem hd
  have s0 : ∀ l' : List (Sd Q), (∀ e ∈ l', f e = 0) → (l'.map f).sum = 0 := by
    intro l' h'
    induction l' with
    | nil => rfl
    | cons y l' ih =>
      rw [List.map_cons, List.sum_cons, h' y (by simp), ih fun e he => h' e (by simp [he]), add_zero]
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at hl
  obtain ⟨_, ⟨⟨_, ⟨_, _⟩, _⟩, ⟨⟨_, ⟨hv2, _⟩, hv⟩, ⟨_, _, _⟩, hvw⟩, huv⟩, hau⟩ := hl
  have zu1 : (u1.map f).sum = 0 := s0 _ fun e he => h0 e (by simp [he])
    (fun h' => hau a ha e (Or.inl (Or.inl he)) h'.symm)
    (fun h' => huv e (Or.inl he) b (Or.inl (Or.inr (Or.inl rfl))) h')
  have zu2 : (u2.map f).sum = 0 := s0 _ fun e he => h0 e (by simp [he])
    (fun h' => hau a ha e (Or.inl (Or.inr (Or.inr he))) h'.symm)
    (fun h' => huv e (Or.inr (Or.inr he)) b (Or.inl (Or.inr (Or.inl rfl))) h')
  have zc : f c = 0 := h0 c (by simp)
    (fun h' => hau a ha c (Or.inl (Or.inr (Or.inl rfl))) h'.symm)
    (fun h' => huv c (Or.inr (Or.inl rfl)) b (Or.inl (Or.inr (Or.inl rfl))) h')
  have zv1 : (v1.map f).sum = 0 := s0 _ fun e he => h0 e (by simp [he])
    (fun h' => hau a ha e (Or.inr (Or.inl (Or.inl he))) h'.symm)
    (fun h' => hv e he b (Or.inl rfl) h')
  have zv2 : (v2.map f).sum = 0 := s0 _ fun e he => h0 e (by simp [he])
    (fun h' => hau a ha e (Or.inr (Or.inl (Or.inr (Or.inr he)))) h'.symm)
    (fun h' => hv2 (h' ▸ he))
  have zw : (w1.map f).sum = 0 := s0 _ fun e he => h0 e (by simp [he])
    (fun h' => hau a ha e (Or.inr (Or.inr (Or.inl he))) h'.symm)
    (fun h' => hvw b (Or.inr (Or.inl rfl)) e (Or.inl he) h'.symm)
  have e1 := h (r1 ++ u1) c (u2 ++ ((v1 ++ b :: v2) ++ (w1 ++ d :: w2))) (by simp)
  have e2 := h (r1 ++ ((u1 ++ c :: u2) ++ ((v1 ++ b :: v2) ++ w1))) d w2 (by simp)
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, zu1, zu2, zc, zv1,
    zv2, zw, hb, zero_add, add_zero] at e1 e2
  rw [e1, e2]
  have : ∀ y z : F2, y + z ≠ y + (z + 1) := by decide
  exact this _ _

theorem reg_path {x y : Q} (h : y ∈ S.region x) :
    Relation.ReflTransGen (fun u v => S.RegAdj u v ∧ S.region u = S.region x) x y := by
  replace h := mem_region.1 h
  induction h with
  | refl => exact .refl
  | tail h1 h2 ih => exact ih.tail ⟨h2, region_eq (mem_region.2 h1)⟩

theorem const_within {p : Sd Q → F2} (hp : p ∈ S.Bd) {B : Finset (Finset Q)}
    (h1 : ∀ s : Sd Q, S.region s.1 ∈ B → p s.nx = p s) {x y : Q}
    (h : Relation.ReflTransGen (S.Within B) x y) (hx : S.region x ∈ B) :
    ∀ i j, p (y, i) = p (x, j) := by
  have h2 : ∀ (x : Q), S.region x ∈ B → ∀ i, p (x, i) = p (x, 0) := by
    intro x hx
    have e0 : p (x, 1) = p (x, 0) := h1 (x, 0) hx
    have e1 : p (x, 2) = p (x, 1) := h1 (x, 1) hx
    have e2 : p (x, 3) = p (x, 2) := h1 (x, 2) hx
    intro i
    fin_cases i
    · rfl
    · exact e0
    · exact e1.trans e0
    · exact e2.trans (e1.trans e0)
  induction h with
  | refl => intro i j; rw [h2 x hx, h2 x hx j]
  | @tail y z _ hyz ih =>
    obtain ⟨⟨s, t, h3, h4, h5⟩, h6, h7⟩ := hyz
    intro i j
    have h8 := hp.2 s t h3
    rw [h1 t (by rw [h5]; exact h7)] at h8
    have h9 : p (z, i) = p t := by
      rw [h2 z h7, ← h5]; exact (h2 t.1 (by rw [h5]; exact h7) t.2).symm
    have h10 : p s = p (x, j) := by
      have := ih s.2 j
      rw [← h4] at this; exact this
    rw [h9, h8, h10]

/-- **In the plane the net has no crossing.** `T K` is any tree that shows the piece `K`. -/
theorem noCross (hc : S.Connected) (hp : S.Planar) (tree : Finset Q → Prop)
    (ord : Finset Q → List (Sd Q))
    (hT : ∀ K, tree K → (∃ q, K = S.region q) ∧ ∃ T, S.Shows K T ∧ ord K = T.exits) :
    S.net.NoCross tree ord := by
  intro K hK a c b d hs A _ B _ hAB hKA hKB cA cB jA jB
  obtain ⟨⟨q, rfl⟩, T, hST, hord⟩ := hT K hK
  rw [hord] at hs
  have hnd := hs.nodup hST.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd
  have me : ∀ e ∈ T.exits, S.lk e ≠ e ∧ S.region e.1 = S.region q := fun e he =>
    ⟨((hST.mem e).1 he).1, region_eq ((hST.mem e).1 he).2⟩
  have ma := me a (hs.subset (by simp))
  have mb := me b (hs.subset (by simp))
  have mc := me c (hs.subset (by simp))
  have md := me d (hs.subset (by simp))
  have hdis := Finset.disjoint_left.1 hAB
  -- a flow inside the piece from `a` to `b`
  obtain ⟨f1, hf1, hs1⟩ := exists_flow (S := S)
    (r := fun u v => S.RegAdj u v ∧ S.region u = S.region a.1) (fun _ _ h => h.1.1)
    (reg_path (by rw [ma.2, ← mb.2]; exact region_self _ : b.1 ∈ S.region a.1))
  have hs1' : ∀ s, S.lk s ≠ s → f1 s = 0 := by
    intro s h1
    by_contra h2
    obtain ⟨t, h3, h4⟩ := hs1 s h2
    have h5 := lk_ne h1
    rw [h3] at h5
    rw [← Option.some.inj h5.1] at h5
    rcases h4 with ⟨h4, _⟩ | ⟨h4, _⟩
    · exact h5.2.elim h4.2.1 h4.2.2
    · exact h5.2.elim h4.2.2 h4.2.1
  have hs1'' : ∀ s, S.region s.1 ≠ S.region q → f1 s = 0 := by
    intro s h1
    by_contra h2
    obtain ⟨t, h3, h4⟩ := hs1 s h2
    rcases h4 with ⟨_, h5⟩ | ⟨h4, h5⟩
    · exact h1 (h5.trans ma.2)
    · exact h1 ((region_eq (mem_region.2 (.single h4))).trans (h5.trans ma.2))
  have neq : ∀ {x y : Sd Q}, S.region x.1 ≠ S.region y.1 → x ≠ y := fun h h' => h (by rw [h'])
  have c4 : ∀ a b : F2, a + b + (a + b) = 0 := by decide
  have c5 : ∀ a b c d : F2, a + b + (c + d) + (a + c) + (b + d) = 0 := by decide
  -- the whole flow
  obtain ⟨f, hf, fb, fe, fB⟩ : ∃ f, S.Flow f 0 ∧ f b = 1 ∧
      (∀ e, S.lk e ≠ e → S.region e.1 = S.region q → e ≠ a → e ≠ b → f e = 0) ∧
      (∀ s, S.region s.1 ∈ B → f s = 0) := by
    have hqB : ∀ s : Sd Q, S.region s.1 ∈ B → S.region s.1 ≠ S.region q := fun s h h' =>
      hKB (h' ▸ h)
    rcases jA with jA | ⟨j1, j2, j3, j4⟩
    · have jA : S.lk a = b := jA
      have h1 := (lk_ne ma.1).1
      rw [jA] at h1
      have h2 := hf1.add (flow_link h1)
      refine ⟨_, ⟨h2.zero, h2.link, fun x => (h2.sum x).trans (c4 _ _)⟩, ?_, ?_, ?_⟩
      · simp [hs1' b mb.1, Ne.symm n2]
      · intro e h3 _ h4 h5
        simp [hs1' e h3, h4, h5]
      · intro s h3
        have h4 := hqB s h3
        have h5 : s ≠ a := neq (by rw [ma.2]; exact h4)
        have h6 : s ≠ b := neq (by rw [mb.2]; exact h4)
        simp [hs1'' s h4, h5, h6]
    · have j3 : S.region (S.lk a).1 ∈ A := j3
      have j4 : S.region (S.lk b).1 ∈ A := j4
      have h1 := (lk_ne ma.1).1
      have h1' := (lk_ne mb.1).1
      obtain ⟨f2, hf2, hs2⟩ := exists_flow (S := S) (r := S.Within A) (fun _ _ h => h.1)
        (net_path cA j3 j4)
      have hs2' : ∀ s, S.region s.1 ∉ A → f2 s = 0 := by
        intro s h2
        by_contra h3
        obtain ⟨t, _, h4 | h4⟩ := hs2 s h3
        · exact h2 h4.2.1
        · exact h2 h4.2.2
      have h2 := ((hf1.add hf2).add (flow_link h1)).add (flow_link h1')
      refine ⟨_, ⟨h2.zero, h2.link, fun x => (h2.sum x).trans (c5 _ _ _ _)⟩, ?_, ?_, ?_⟩
      · have e1 : b ≠ S.lk a := neq (by rw [mb.2]; exact fun h => hKA (h ▸ j3))
        have e2 : b ≠ S.lk b := Ne.symm mb.1
        have e3 : f2 b = 0 := hs2' b (by rw [mb.2]; exact hKA)
        simp [hs1' b mb.1, Ne.symm n2, e1, e2, e3]
      · intro e h3 h3' h4 h5
        have e1 : e ≠ S.lk a := neq (by rw [h3']; exact fun h => hKA (h ▸ j3))
        have e2 : e ≠ S.lk b := neq (by rw [h3']; exact fun h => hKA (h ▸ j4))
        have e3 : f2 e = 0 := hs2' e (by rw [h3']; exact hKA)
        simp [hs1' e h3, h4, h5, e1, e2, e3]
      · intro s h3
        have h4 := hqB s h3
        have h5 : s ≠ a := neq (by rw [ma.2]; exact h4)
        have h6 : s ≠ b := neq (by rw [mb.2]; exact h4)
        have h7 : S.region s.1 ∉ A := fun h => hdis h h3
        have e1 : s ≠ S.lk a := neq (fun h => h7 (h ▸ j3))
        have e2 : s ≠ S.lk b := neq (fun h => h7 (h ▸ j4))
        simp [hs1'' s h4, h5, h6, hs2' s h7, e1, e2]
  obtain ⟨p, hpB, hpf⟩ := potential hc hp hf
  obtain ⟨x, hx⟩ := hST.along hpB hpf
  have h1 := along_ne hx hST.nodup hs fb fun e he h2 h3 => fe e (me e he).1 (me e he).2 h2 h3
  apply h1
  have c2 : ∀ u v : F2, 0 = u + v → v = u := by decide
  rcases jB with jB | ⟨j1, j2, j3, j4⟩
  · have jB : S.lk c = d := jB
    have h2 := (lk_ne mc.1).1
    rw [jB] at h2
    have h3 := hpf d
    rw [fe d md.1 md.2 (Ne.symm n3) (Ne.symm n6)] at h3
    rw [← c2 _ _ h3]; exact (hpB.2 c d h2).symm
  · have j3 : S.region (S.lk c).1 ∈ B := j3
    have j4 : S.region (S.lk d).1 ∈ B := j4
    have h2 := hpB.2 c _ (lk_ne mc.1).1
    have h3 := hpB.2 d _ (lk_ne md.1).1
    rw [← h2, ← h3]
    exact (const_within hpB (fun s hs => c2 _ _ ((fB s hs).symm.trans (hpf s)))
      (net_path cB j3 j4) j3 _ _).symm

end QuadComplex
end RightAngle
