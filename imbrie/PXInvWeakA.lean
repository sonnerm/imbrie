import imbrie.PXWeak

/-! # PX · weak pass invariants, part A: (J0), (J1), (J3) and (J4) for positive atoms, (J7), (J8),
the floor of the new ledger. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace PX

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

namespace WeakA

/-! ### Membership in the selected set -/

theorem mem_selSet_of_mem_sel {X : State L} {i : X.ord.idx} (h : i ∈ Weak.sel P X) :
    i ∈ Weak.selSet P X := by
  unfold Weak.sel at h
  split_ifs at h with hf
  · exact (hf.mem_toFinset).1 h
  · simp at h

theorem selSet_finite {X : State L} (hG : X.GradedFinite) : (Weak.selSet P X).Finite := by
  refine Set.Finite.subset ((Set.finite_Iio (P.b X.k)).biUnion fun p _ => hG p) ?_
  intro i hi
  simp only [Set.mem_iUnion]
  exact ⟨(X.ord.entry i).grade, hi.2, rfl⟩

theorem mem_sel_iff {X : State L} (hG : X.GradedFinite) {i : X.ord.idx} :
    i ∈ Weak.sel P X ↔ i ∈ Weak.selSet P X := by
  unfold Weak.sel
  simp only [selSet_finite P hG, dite_true]
  exact (selSet_finite P hG).mem_toFinset

theorem mem_short_sel {X : State L} {i : X.ord.idx} (h : i ∈ Weak.short P X) : i ∈ Weak.sel P X :=
  (Finset.mem_filter.1 h).1

theorem not_long_of_short {X : State L} {i : X.ord.idx} (h : i ∈ Weak.short P X) :
    ¬ Weak.IsLong P X i :=
  (Finset.mem_filter.1 h).2

theorem acc_short {X : State L} (x : Weak.AccIx P X) : x.1.1 ∈ Weak.short P X := by
  have h := x.2
  unfold Weak.accSet at h
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 h
  obtain ⟨t, _, h⟩ := Finset.mem_image.1 h
  have : x.1.1 = i := by rw [← h]
  rw [this]; exact hi

theorem ival_span {n : ℕ} {B : Finset (Fin n)} (hB : PV.IsIval B) {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≤ y) : y.val + 1 ≤ x.val + B.card := by
  have h : Finset.Icc x y ⊆ B := fun c hc =>
    hB x y c hx hy (Finset.mem_Icc.1 hc).1 (Finset.mem_Icc.1 hc).2
  have := Finset.card_le_card h
  rw [Fin.card_Icc] at this
  omega

theorem ival_union {n : ℕ} {ι : Type*} (K : Finset (Fin n)) (hK : PV.IsIval K) (hKn : K.Nonempty)
    (s : Finset ι) (B : ι → Finset (Fin n)) (m : ℕ) (hm : 1 ≤ m)
    (hB : ∀ j ∈ s, PV.IsIval (B j) ∧ (B j ∩ K).Nonempty ∧ (B j).card ≤ m) :
    PV.IsIval (K ∪ s.biUnion B) ∧ (K ∪ s.biUnion B).card ≤ K.card + 2 * (m - 1) := by
  constructor
  · intro a b c ha hb hac hcb
    by_cases hc : c ∈ K
    · exact Finset.mem_union_left _ hc
    · have hcases : (∀ k ∈ K, c < k) ∨ (∀ k ∈ K, k < c) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨k1, hk1, h1⟩, ⟨k2, hk2, h2⟩⟩ := hcon
        exact hc (hK k1 k2 c hk1 hk2 h1 h2)
      apply Finset.mem_union_right
      rcases hcases with h | h
      · have haK : a ∉ K := fun haK => absurd (h a haK) (not_lt.2 hac)
        rcases Finset.mem_union.1 ha with ha | ha
        · exact absurd ha haK
        obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨y, hy⟩ := (hB j hj).2.1
        rw [Finset.mem_inter] at hy
        exact Finset.mem_biUnion.2 ⟨j, hj, (hB j hj).1 a y c haj hy.1 hac (h y hy.2).le⟩
      · have hbK : b ∉ K := fun hbK => absurd (h b hbK) (not_lt.2 hcb)
        rcases Finset.mem_union.1 hb with hb | hb
        · exact absurd hb hbK
        obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.1 hb
        obtain ⟨y, hy⟩ := (hB j hj).2.1
        rw [Finset.mem_inter] at hy
        exact Finset.mem_biUnion.2 ⟨j, hj, (hB j hj).1 y b c hy.1 hbj (h y hy.2).le hcb⟩
  · set lo := K.min' hKn
    set hi := K.max' hKn
    have hlo : ∀ k ∈ K, lo ≤ k := fun k hk => K.min'_le k hk
    have hhi : ∀ k ∈ K, k ≤ hi := fun k hk => K.le_max' k hk
    have hloK : lo ∈ K := K.min'_mem hKn
    have hhiK : hi ∈ K := K.max'_mem hKn
    have hKc : hi.val + 1 ≤ lo.val + K.card := ival_span hK hloK hhiK (hlo _ hhiK)
    have hsub : (K ∪ s.biUnion B).image Fin.val ⊆ Finset.Icc (lo.val - (m - 1)) (hi.val + (m - 1)) := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_Icc]
      rcases Finset.mem_union.1 hx with hx | hx
      · have h1 : lo.val ≤ x.val := hlo x hx
        have h2 : x.val ≤ hi.val := hhi x hx
        omega
      · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
        obtain ⟨y, hy⟩ := (hB j hj).2.1
        rw [Finset.mem_inter] at hy
        have hcj := (hB j hj).2.2
        have hy1 : lo.val ≤ y.val := hlo y hy.2
        have hy2 : y.val ≤ hi.val := hhi y hy.2
        rcases le_total x y with hxy | hxy
        · have := ival_span (hB j hj).1 hxj hy.1 hxy
          have : x.val ≤ y.val := hxy
          omega
        · have := ival_span (hB j hj).1 hy.1 hxj hxy
          have : y.val ≤ x.val := hxy
          omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at this
    omega

theorem layer_booking {X : State L} (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx}
    (hi : i ∈ Weak.sel P X) {K : Finset (Fin X.part.n)} (hK : X.part.IsBooking K) :
    X.part.IsBooking (Weak.layer X K) ∧
      (Weak.layer X K).card ≤ K.card + 2 * (P.s * (X.ord.entry i).grade - 1) := by
  have hg : 1 ≤ (X.ord.entry i).grade := (hX.j0.ord i).2.1
  have hm : 1 ≤ P.s * (X.ord.entry i).grade := by
    have := hP.three_le_s
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hsel := mem_selSet_of_mem_sel P hi
  have := ival_union K hK.2 hK.1
    (Finset.univ.filter fun j : X.aIdx => (X.atom j).IsPos ∧ ((X.atom j).book ∩ K).Nonempty)
    (fun j => (X.atom j).book) (P.s * (X.ord.entry i).grade) hm (by
      intro j hj
      obtain ⟨⟨p, x, α, I0, hk⟩, hne⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨_, _, hb, _, _⟩ := hX.j2.pos j p x α I0 hk
      refine ⟨hb.2, hne, ?_⟩
      have h1 := hX.j3.pos j p x α I0 hk
      have h2 := hX.j4.pos j p x α I0 hk
      have h3 : p ≤ (X.ord.entry i).grade := (h2.trans_le hsel.1).le
      exact h1.trans (Nat.mul_le_mul_left _ h3))
  refine ⟨⟨?_, this.1⟩, this.2⟩
  obtain ⟨k, hk⟩ := hK.1
  exact ⟨k, Finset.mem_union_left _ hk⟩

/-! ### Hermiticity -/

theorem pinch_herm {A : Op L} (h : star A = A) : star (pinch A) = pinch A := by
  have hd : ∀ s, star (A s s) = A s s := fun s => by
    have := congrFun (congrFun h s) s
    simpa [Matrix.star_apply] using this
  unfold pinch
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  exact hd s

theorem comm_herm {A Y : Op L} (hA : star A = -A) (hY : star Y = Y) : star (comm A Y) = comm A Y := by
  unfold comm
  rw [star_sub, star_mul, star_mul, hA, hY]
  noncomm_ring

theorem nest_herm (P : Params) {X : State L} {m : ℕ} {F₀ : Op L} (hF : star F₀ = F₀)
    (w : Fin m → Weak.AccIx P X) : star (Weak.nest P X F₀ w) = Weak.nest P X F₀ w := by
  unfold Weak.nest
  generalize List.ofFn w = l
  induction l generalizing F₀ with
  | nil => exact hF
  | cons t l ih =>
    exact ih (comm_herm (Weak.Ahat_skew P X t.1.1 t.1.2) hF)

theorem D_herm {X : State L} (h : ∀ j, star (X.atom j).op = (X.atom j).op) : star X.D = X.D := by
  unfold State.D
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => h j

theorem Aghat_skew {X : State L} (i : X.ord.idx) : star (Weak.Aghat P X i) = - Weak.Aghat P X i :=
  sum_skew _ _ fun t _ => Weak.Ahat_skew P X i t

theorem R_herm {X : State L} (hX0 : J0 ω o X) (i : X.ord.idx) : star (Weak.R P X i) = Weak.R P X i := by
  have hi : star (X.ord.entry i).op = (X.ord.entry i).op := (hX0.ord i).1
  unfold Weak.R
  split_ifs with h
  · exact hi
  · have hD := D_herm (fun j => hX0.atom_herm j)
    have hgd := pinch_herm hi
    unfold Weak.goff Weak.gd
    rw [star_add, star_sub, hi, hgd, comm_herm (Aghat_skew P i) hD]

theorem sOp_herm {X : State L} (hX0 : J0 ω o X) (s : Weak.Seed P X) :
    star (Weak.sOp P X s) = Weak.sOp P X s := by
  have hi : star (X.ord.entry s.1.1).op = (X.ord.entry s.1.1).op := (hX0.ord s.1.1).1
  unfold Weak.sOp
  split
  · exact hi
  · exact pinch_herm hi
  · unfold Weak.goff Weak.gd
    rw [star_sub, hi, pinch_herm hi]
  · exact R_herm P ω o hX0 _
  · exact hi

theorem wOp_herm {X : State L} (hX0 : J0 ω o X) (w : Weak.Word P X) :
    star (Weak.wOp P X w) = Weak.wOp P X w := by
  unfold Weak.wOp
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, nest_herm P (sOp_herm P ω o hX0 _)]

/-! ### Positivity -/

theorem atom_weight_pos {X : State L} (hX0 : J0 ω o X) (j : X.aIdx) : 0 < (X.atom j).weight := by
  unfold Atom.weight
  split
  · next p x α I0 h => exact (hX0.pos j p x α I0 h).2
  · exact one_pos

theorem Rweight_pos {X : State L} (hP : P.Valid) (hX0 : J0 ω o X) (i : X.ord.idx) :
    0 < Weak.Rweight P X i := by
  have hw := (hX0.ord i).2.2
  have hC := hP.Cres
  unfold Weak.Rweight
  split_ifs with h
  · exact hw
  · positivity

theorem tWeight_pos {X : State L} (hP : P.Valid) (hX0 : J0 ω o X) (i : X.ord.idx)
    (t : ShellIx X.aIdx) : 0 < Weak.tWeight P X i t := by
  have hw := (hX0.ord i).2.2
  have hK := hP.Ksh
  have hδ := hP.δaux_pos
  unfold Weak.tWeight
  have : 0 < (t.conns.map fun j => (X.atom j).weight).prod := by
    apply List.prod_pos
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    exact atom_weight_pos ω o hX0 j
  positivity

theorem wWeight_pos {X : State L} (hP : P.Valid) (hX0 : J0 ω o X) (w : Weak.Word P X) :
    0 < Weak.wWeight P X w := by
  have hs : 0 < Weak.sWeight P X w.2.1.1 := by
    have hw := (hX0.ord w.2.1.1.1.1).2.2
    unfold Weak.sWeight
    split
    · exact mul_pos two_pos hw
    · exact Rweight_pos P ω o hP hX0 _
    · exact hw
  unfold Weak.wWeight
  have : 0 < ∏ i, Weak.tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2 :=
    Finset.prod_pos fun i _ => tWeight_pos P ω o hP hX0 _ _
  positivity

end WeakA

section T1W
variable {X : State L} (hP : P.Valid) (hω : AJGood.UnitBox ω) (hX : WellFormed P ω o X)
  (hG : X.GradedFinite) (hQ : X.NoPending)
include hP hω hX hG hQ

theorem weak_j1 : J1 (Weak.out P X).st := ⟨hX.j1.gate, hX.j1.single⟩

theorem weak_j3pos : ∀ j p x α I0, ((Weak.out P X).st.atom j).kind = .pos p x α I0 →
    ((Weak.out P X).st.atom j).book.card ≤ P.s * p := by
  intro j p x α I0 h
  rcases j with j | ⟨i, hi⟩
  · exact hX.j3.pos j p x α I0 h
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
    cases h
    exact hX.j3.ord i

theorem weak_j4pos : ∀ j p x α I0, ((Weak.out P X).st.atom j).kind = .pos p x α I0 → p < P.b X.k := by
  intro j p x α I0 h
  rcases j with j | ⟨i, hi⟩
  · have := hX.j4.pos j p x α I0 h
    have h2 := hP.a_mono (Nat.lt_succ_self X.k)
    exact this.trans h2
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
    cases h
    exact (WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hi)).2

theorem weak_j7 : J7 P (Weak.out P X).st := by
  intro j p x α I0 h
  rcases j with j | ⟨i, hi⟩
  · exact hX.j7 j p x α I0 h
  · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
    cases h
    have := WeakA.not_long_of_short P hi
    unfold Weak.IsLong Weak.IsLongPhys at this
    exact not_lt.1 fun h => this (Or.inl h)

theorem weak_j8 : J8 P (Weak.out P X).st := by
  constructor
  · intro j K ρ h
    rcases j with j | ⟨i, hi⟩
    · exact hX.j8.table j K ρ h
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
      cases h
  · intro c
    have hb := hX.j8.budget c
    change ∑ j ∈ Finset.univ.filter (fun j : X.aIdx ⊕ {i // i ∈ Weak.short P X} =>
      ((Weak.out P X).st.atom j).IsTable ∧ ((Weak.out P X).st.atom j).book = {c}),
      ((Weak.out P X).st.atom j).raw ≤ _
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have h2 : ∑ j : {i // i ∈ Weak.short P X}, (if ((Weak.out P X).st.atom (Sum.inr j)).IsTable ∧
        ((Weak.out P X).st.atom (Sum.inr j)).book = {c} then
        ((Weak.out P X).st.atom (Sum.inr j)).raw else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hn : ¬ (((Weak.out P X).st.atom (Sum.inr j)).IsTable ∧
          ((Weak.out P X).st.atom (Sum.inr j)).book = {c}) := by
        rintro ⟨⟨K, ρ, h⟩, _⟩
        change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at h
        cases h
      simp only [hn, ite_false]
    rw [h2, add_zero]
    rw [← Finset.sum_filter] at *
    exact hb

theorem weak_j4ord : ∀ i, P.b X.k ≤ ((Weak.out P X).st.ord.entry i).grade := by
  have hfl : ∀ i : X.ord.idx, i ∉ Weak.sel P X → P.b X.k ≤ (X.ord.entry i).grade := by
    intro i hi
    rw [WeakA.mem_sel_iff P hG] at hi
    have h1 := hX.j4.ord i
    unfold Weak.selSet at hi
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hi
    exact hi h1
  have hsel : ∀ i : X.ord.idx, i ∈ Weak.sel P X → P.a X.k ≤ (X.ord.entry i).grade := fun i hi =>
    (WeakA.mem_selSet_of_mem_sel P hi).1
  intro i
  rcases i with ⟨i, hi⟩ | ⟨m, ⟨⟨s, f⟩, hm, hret⟩⟩
  · exact hfl i hi
  · change P.b X.k ≤ (X.ord.entry s.1.1).grade + ∑ i, Weak.tGrade P X (f i).1.1 (f i).1.2
    by_cases hs : s.1.1 ∈ Weak.sel P X
    · have h1 := hsel _ hs
      have h2 : Weak.tGrade P X (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 ≤
          ∑ i, Weak.tGrade P X (f i).1.1 (f i).1.2 :=
        Finset.single_le_sum (f := fun i => Weak.tGrade P X (f i).1.1 (f i).1.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have h3 : P.ashell X.k ≤ Weak.tGrade P X (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 :=
        (Weak.ashell_le_reset' P X hP (hsel _ (WeakA.mem_short_sel P (WeakA.acc_short P _)))).trans
          (Weak.reset_le_tGrade P X _ _)
      have h4 := hP.a_step X.k
      unfold Params.b
      omega
    · have := hfl _ hs
      omega

theorem weak_j0 : J0 ω o (Weak.out P X).st := by
  have hX0 := hX.j0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨i, hi⟩ | w
    · exact hX0.ord i
    · refine ⟨WeakA.wOp_herm P ω o hX0 w, ?_, WeakA.wWeight_pos P ω o hP hX0 w⟩
      change 1 ≤ (X.ord.entry w.2.1.1.1.1).grade + ∑ i, Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2
      have := (hX0.ord w.2.1.1.1.1).2.1
      omega
  · intro q
    rcases q with q | ⟨i, hi⟩
    · exact ((show IsEmpty X.pend.idx from hQ).false q).elim
    · refine ⟨WeakA.R_herm P ω o hX0 i, (hX0.ord i).2.1, WeakA.Rweight_pos P ω o hP hX0 i, ?_⟩
      change (X.ord.entry i).book ⊆ Weak.base X i
      unfold Weak.base Weak.layer
      exact (Finset.subset_union_left).trans Finset.subset_union_left
  · intro j
    rcases j with j | ⟨i, hi⟩
    · exact hX0.atom_herm j
    · exact WeakA.pinch_herm (hX0.ord i).1
  · intro j src h
    rcases j with j | ⟨i, hi⟩
    · exact hX0.bare j src h
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at h
      cases h
  · intro j p x α I0 h
    rcases j with j | ⟨i, hi⟩
    · exact hX0.pos j p x α I0 h
    · change AtomKind.pos _ _ _ _ = AtomKind.pos p x α I0 at h
      cases h
      exact ⟨(hX0.ord i).2.1, (hX0.ord i).2.2⟩

end T1W

end PX
