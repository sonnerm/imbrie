import imbrie.FirstLieField
import imbrie.ext.bounded_mbl.CubicLieTail

/-! # The quadratic term and higher-order tail of the first bulk Lie bank -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale Interaction
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FirstField

variable {L : ℕ}

private def centeredBracket {κ : Type} [Fintype κ] (A : Interaction L (Fin L))
    (V : Interaction L κ) (center : κ → Fin L) (a : ∀ i, A.region i = ball i 1)
    (v : ∀ j, V.region j = {center j}) (c : ℝ) : Interaction L (Fin L) where
  region i := ball i 1
  term i := ∑ j, (scaled c (A.bracket V)).term (i,j)
  supported i k outside P := by
    apply Commute.sum_right
    intro j _
    by_cases away : Disjoint (A.region i) (V.region j)
    · have comm := (commute_supported_disjoint (A.supported i) (V.supported j) away).eq
      simp [scaled,bracket,comm]
    · obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp away
      have sub : V.region j ⊆ A.region i := by
        rw [v] at hz' ⊢
        exact Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp hz' ▸ hz)
      have whole : (scaled c (A.bracket V)).region (i,j) ⊆ ball i 1 := by
        change A.region i ∪ V.region j ⊆ ball i 1
        exact (Finset.union_subset le_rfl sub).trans (a i ▸ Finset.Subset.rfl)
      exact ((scaled c (A.bracket V)).supported (i,j)).mono whole k outside P

private theorem centeredBracket_total {κ : Type} [Fintype κ] (A : Interaction L (Fin L))
    (V : Interaction L κ) (center : κ → Fin L) (a : ∀ i, A.region i = ball i 1)
    (v : ∀ j, V.region j = {center j}) (c : ℝ) :
    (centeredBracket A V center a v c).total = (scaled c (A.bracket V)).total := by
  simp only [Interaction.total,centeredBracket,Fintype.sum_prod_type]

/-- The first commutator, grouped by the center of the generator. Each
nonzero incoming singleton lies in its assigned radius-one ball. -/
def quadraticBank (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) : Interaction L (Fin L) :=
  let A := generator (L:=L) γ ε o ω
  let V := passedFlips γ ε o ω L
  let K := SweptPulledLie.kept (bareFlips γ ω o L) V
  let Q := centeredBracket A V id (fun _ => rfl) (fun _ => rfl) (elimCoeff 1)
  let B := centeredBracket A K (Sum.elim id id) (fun _ => rfl)
    (fun j => by cases j <;> rfl) (transportCoeff 1)
  { region := fun i => ball i 1
    term := fun i => Q.term i+B.term i
    supported := fun i j hj M => (Q.supported i j hj M).add_right (B.supported i j hj M) }

theorem quadraticBank_card (γ ε : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    ((quadraticBank γ ε o ω L).region i).card ≤ 3 := MFI.card_ball_le i 1

theorem quadraticBank_intervals (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (quadraticBank γ ε o ω L).Intervals :=
  Interaction.intervals_of_balls id (fun _ => 1) (fun _ => rfl)

theorem quadraticBank_total (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    let A := generator (L:=L) γ ε o ω
    let V := passedFlips γ ε o ω L
    let K := SweptPulledLie.kept (bareFlips γ ω o L) V
    (quadraticBank γ ε o ω L).total =
      (scaled (elimCoeff 1) (A.bracket V)).total + (scaled (transportCoeff 1) (A.bracket K)).total := by
  intro A V K
  change (∑ i, ((centeredBracket A V _ _ _ _).term i+
    (centeredBracket A K _ _ _ _).term i)) = _
  rw [Finset.sum_add_distrib]
  exact congrArg₂ (·+·) (centeredBracket_total ..) (centeredBracket_total ..)

/-- The geometric Lie bank with both commutator orders zero and one removed. -/
def higherBank (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :=
  let A := generator (L:=L) γ ε o ω
  let V := passedFlips γ ε o ω L
  let K := SweptPulledLie.kept (bareFlips γ ω o L) V
  (lieTail A V (fromTwo elimCoeff)).append (lieTail A K (fromTwo transportCoeff))

theorem lieTail_empty {ι κ : Type} [Fintype ι] [Fintype κ] (A : Interaction L ι)
    (V : Interaction L κ) (c : ℕ → ℝ) (nonempty : ∀ j, (V.region j).Nonempty) :
    (lieTail A V c).term ∅ = 0 := by
  have hn (n : ℕ) : ∀ j, ((nested A V n).region j).Nonempty := by
    induction n with
    | zero => exact nonempty
    | succ n ih => exact fun j => (ih j.2).mono Finset.subset_union_right
  change (∑' n, (scaled (c n) (nested A V n)).piece ∅) = 0
  have zero (n : ℕ) : (scaled (c n) (nested A V n)).piece ∅ = 0 := by
    unfold Interaction.piece
    apply Finset.sum_eq_zero
    intro j _
    have ne : (scaled (c n) (nested A V n)).region j ≠ ∅ := (hn n j).ne_empty
    simp [ne]
  simp [zero]

theorem total_norm_of_site_bound {κ : Type} [Fintype κ] (A : Interaction L κ) {ν b : ℝ}
    (hν : 0 ≤ ν) (bd : A.Bounded ν b) (empty : ∀ j, A.region j = ∅ → A.term j = 0) :
    ‖A.total‖ ≤ (L:ℝ)*b := by
  have touched (j : κ) : (if Disjoint (Finset.univ : Region L) (A.region j)
      then 0 else A.weight 0 j) = ‖A.term j‖ := by
    by_cases hs : A.region j = ∅
    · simp [hs,empty j hs]
    · have nd : ¬Disjoint (Finset.univ : Region L) (A.region j) := by
        obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        exact Finset.not_disjoint_iff.mpr ⟨i,Finset.mem_univ _,hi⟩
      simp [nd,Interaction.weight]
  unfold Interaction.total
  refine (norm_sum_le ..).trans ?_
  simpa only [touched,Finset.card_univ,Fintype.card_fin] using
    Interaction.touch_sum (bd.weaken hν) (Finset.univ : Region L)

private theorem tail_price (t : ℝ) (ht : 1000 ≤ t) :
    let μ := t/20
    let ν := t/40
    let a := 3*Real.exp (3*μ)*(Real.exp (-t)/Real.exp (-t/20))
    let b := Real.exp μ*Real.exp (-t)
    let q := 4*Real.exp 1*a/(μ-ν)
    q < 1 ∧ 3*b*q^2/(1-q) ≤ Real.exp (-(12*t/5)) := by
  intro μ ν a b q
  have ae : a = 3*Real.exp (-4*t/5) := by
    dsimp only [a,μ]
    rw [← Real.exp_sub,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have be : b = Real.exp (-19*t/20) := by
    dsimp only [b,μ]
    rw [← Real.exp_add]
    congr 1
    ring
  have qn : 0 ≤ q := by dsimp only [q,a,μ,ν]; positivity [show 0 < t/20-t/40 by linarith]
  have qb : q ≤ 36*Real.exp (-4*t/5) := by
    dsimp only [q]
    rw [ae]
    apply (div_le_iff₀ (by dsimp only [μ,ν]; linarith : 0 < μ-ν)).mpr
    calc
      _ ≤ 36*Real.exp (-4*t/5) := by
        nlinarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos (-4*t/5)).le]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by dsimp only [μ,ν]; linarith)
  have e36 : 36 ≤ Real.exp (t/20) := by linarith [Real.add_one_le_exp (t/20)]
  have qexp : q ≤ Real.exp (-3*t/4) := by
    refine qb.trans ((mul_le_mul_of_nonneg_right e36 (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have half : q ≤ 1/2 := by
    refine qexp.trans ?_
    rw [show -3*t/4 = -(3*t/4) by ring,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (3*t/4)])
  have fee : 6 ≤ Real.exp (t/20) := by linarith
  refine ⟨by linarith,?_⟩
  calc
    _ ≤ 6*b*q^2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1-q)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2*(1-q) by linarith)
        (show 0 ≤ 3*b*q^2 by dsimp only [b]; positivity)]
    _ ≤ 6*b*(Real.exp (-3*t/4))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ qn qexp 2) (by dsimp only [b]; positivity)
    _ = 6*Real.exp (-49*t/20) := by
      rw [be,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right fee (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

/-- Before singleton repairs, the exact correction is the radius-one
quadratic bank plus a weighted tail of order at least two in the generator. -/
theorem lie_quadratic_split (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) :
    let ε := Real.exp (-t/20)
    let Q := quadraticBank γ ε o ω L
    let H := higherBank γ ε o ω L
    (lie γ ε o ω L).total = Q.total+H.total ∧
      H.Intervals ∧ H.Bounded (t/40) (Real.exp (-(12*t/5))) ∧
      ‖H.total‖ ≤ (L:ℝ)*Real.exp (-(12*t/5)) := by
  intro ε Q H
  let A := generator (L:=L) γ ε o ω
  let R := bareFlips γ ω o L
  let V := passedFlips γ ε o ω L
  let K := SweptPulledLie.kept R V
  let μ := t/20
  let ν := t/40
  let a := 3*Real.exp (3*μ)*(Real.exp (-t)/ε)
  let b := Real.exp μ*Real.exp (-t)
  let q := 4*Real.exp 1*a/(μ-ν)
  have hν : 0 ≤ ν := by dsimp only [ν]; linarith
  have hμ : ν < μ := by dsimp only [ν,μ]; linarith
  have hA : A.Bounded μ a := by
    simpa only [size] using generator_bound (L:=L) γ ε μ o ω (Real.exp_pos _)
      (hν.trans hμ.le) amp
  have hR : R.Bounded μ b := by simpa only [size] using bareFlips_bound γ μ ω o L amp
  have hV : V.Bounded μ b := bounded_select _ hR
  have hK : K.Bounded μ (b+b) := by
    apply bounded_append hR
    intro i
    simpa [scaled,Interaction.weight] using hV i
  have ai : A.Intervals := intervals_of_balls id (fun _ => 1) (fun _ => rfl)
  have ri : R.Intervals := bareFlips_intervals γ ω o L
  have vi : V.Intervals := intervals_select ri _
  have ki : K.Intervals := intervals_append ri (intervals_scaled vi _)
  have vn (j : Fin L) : (V.region j).Nonempty := ⟨j,Finset.mem_singleton_self j⟩
  have kn (j : Fin L ⊕ Fin L) : (K.region j).Nonempty := by
    cases j with
    | inl i => exact ⟨i,Finset.mem_singleton_self i⟩
    | inr i => exact vn i
  have price : q < 1 ∧ 3*b*q^2/(1-q) ≤ Real.exp (-(12*t/5)) := tail_price t ht
  have ha : 0 ≤ a := by dsimp only [a,ε]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have cert {κ : Type} [Fintype κ] (W : Interaction L κ) (c : ℕ → ℝ) (c0 : c 0 = 0)
      (co : ∀ n, 0 ≤ c n ∧ c n ≤ (n.factorial:ℝ)⁻¹) {B : ℝ} (hB : 0 ≤ B)
      (wn : ∀ j, (W.region j).Nonempty) (wi : W.Intervals) (wb : W.Bounded μ B) :
      (lieTail A W c).total = (scaled (c 1) (A.bracket W)).total+(lieTail A W (fromTwo c)).total ∧
      (lieTail A W (fromTwo c)).Intervals ∧ (lieTail A W (fromTwo c)).Bounded ν (B*q^2/(1-q)) := by
    have all := lieTail_cert A W c c0 co wn ai wi hν hμ ha hB hA wb price.1
    have tail := lieTail_cert_two A W (fromTwo c) (by simp [fromTwo]) (by simp [fromTwo])
      (fromTwo_bounds co) wn ai wi hν hμ ha hB hA wb price.1
    exact ⟨lieTail_total_split c0 all.2.2.1 tail.2.2.1,tail.1,tail.2.1⟩
  have vcert := cert V elimCoeff (by norm_num [elimCoeff]) elimCoeff_bounds hb vn vi hV
  have kcert := cert K transportCoeff (by simp [transportCoeff]) transportCoeff_bounds
    (add_nonneg hb hb) kn ki hK
  have bound : H.Bounded ν (Real.exp (-(12*t/5))) := by
    intro i
    have combined := (bounded_append vcert.2.2 kcert.2.2) i
    exact combined.trans ((show b*q^2/(1-q)+(b+b)*q^2/(1-q) = 3*b*q^2/(1-q) by ring).le.trans price.2)
  refine ⟨?_,intervals_append vcert.2.1 kcert.2.1,bound,?_⟩
  · change ((lieTail A V elimCoeff).append (lieTail A K transportCoeff)).total = Q.total+H.total
    change _ = Q.total+((lieTail A V (fromTwo elimCoeff)).append
      (lieTail A K (fromTwo transportCoeff))).total
    rw [Interaction.append_total,Interaction.append_total,vcert.1,kcert.1]
    rw [show Q.total = _ from quadraticBank_total γ ε o ω L]
    abel
  · apply total_norm_of_site_bound H hν bound
    intro j empty
    cases j with
    | inl S =>
      change S = ∅ at empty
      subst S
      exact lieTail_empty A V _ vn
    | inr S =>
      change S = ∅ at empty
      subst S
      exact lieTail_empty A K _ kn

/-- The actual first physical bulk rotation, with its radius-one quadratic
bank displayed explicitly and the rest bounded in operator norm. -/
theorem bulk_quadratic_form (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) :
    let ε := Real.exp (-t/20)
    let A := (generator (L := L) γ ε o ω).total
    let Q := quadraticBank γ ε o ω L
    let H := higherBank γ ε o ω L
    NormedSpace.exp A * boxHam γ ω o L * NormedSpace.exp (-A) =
      bareDiagonal ω o L + (∑ i ∈ (regularSites L o ε ω)ᶜ, flipTerm γ ω o i) +
        Q.total + H.total ∧ ‖H.total‖ ≤ (L:ℝ)*Real.exp (-(12*t/5)) := by
  intro ε A Q H
  obtain ⟨split,_,_,bound⟩ := lie_quadratic_split γ t ht size o L ω amp
  refine ⟨?_,bound⟩
  rw [bulk_form γ t ht size o L ω amp,split]
  abel

private theorem lieTail_term_eq_fromTwo {κ : Type} [Fintype κ] (A : Interaction L (Fin L))
    (V : Interaction L κ) (center : κ → Fin L) (a : ∀ i, A.region i = ball i 1)
    (v : ∀ j, V.region j = {center j}) (c : ℕ → ℝ) (c0 : c 0 = 0)
    (S : Region L) (large : 4 ≤ S.card) :
    (lieTail A V c).term S = (lieTail A V (fromTwo c)).term S := by
  have bracket_zero : (A.bracket V).piece S = 0 := by
    unfold Interaction.piece
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with exact_region
    · by_contra nz
      have hit : ¬Disjoint (A.region j.1) (V.region j.2) := by
        intro away
        have comm := (commute_supported_disjoint (A.supported j.1) (V.supported j.2) away).eq
        exact nz (by simp [bracket,comm])
      obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hit
      have sub : V.region j.2 ⊆ A.region j.1 := by
        rw [v] at hz' ⊢
        exact Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp hz' ▸ hz)
      have range : (A.bracket V).region j = ball j.1 1 := by
        change A.region j.1 ∪ V.region j.2 = _
        rw [Finset.union_eq_left.mpr sub,a]
      rw [← exact_region,range] at large
      exact (Nat.not_succ_le_self 3) (large.trans (MFI.card_ball_le j.1 1))
    · rfl
  apply tsum_congr
  rintro (_ | _ | n)
  · simp [c0,fromTwo,piece_scaled]
  · change (scaled (c 1) (A.bracket V)).piece S = (scaled 0 (A.bracket V)).piece S
    rw [piece_scaled,piece_scaled,bracket_zero,smul_zero,smul_zero]
  · simp [fromTwo]

/-- The native support-indexed bank of the actual first correction agrees
with its higher-order tail on every support of four or more sites. -/
theorem lie_long_four_eq (γ ε : ℝ) (o : ℤ) (ω : Disorder) (L : ℕ) :
    (lie γ ε o ω L).long 4 = (higherBank γ ε o ω L).long 4 := by
  have ext {X Y : Interaction L (Region L ⊕ Region L)} (hr : X.region=Y.region)
      (ht : X.term=Y.term) : X=Y := by cases X; cases Y; congr
  refine ext ?_ ?_
  · rfl
  funext j
  let A := generator (L:=L) γ ε o ω
  let V := passedFlips γ ε o ω L
  let K := SweptPulledLie.kept (bareFlips γ ω o L) V
  cases j with
  | inl S =>
    change (if 4 ≤ S.card then (lieTail A V elimCoeff).term S else 0) =
      (if 4 ≤ S.card then (lieTail A V (fromTwo elimCoeff)).term S else 0)
    split_ifs with large
    · exact lieTail_term_eq_fromTwo A V id (fun _ => rfl) (fun _ => rfl)
        elimCoeff (by norm_num [elimCoeff]) S large
    · rfl
  | inr S =>
    change (if 4 ≤ S.card then (lieTail A K transportCoeff).term S else 0) =
      (if 4 ≤ S.card then (lieTail A K (fromTwo transportCoeff)).term S else 0)
    split_ifs with large
    · exact lieTail_term_eq_fromTwo A K (Sum.elim id id) (fun _ => rfl)
        (fun j => by cases j <;> rfl) transportCoeff (by simp [transportCoeff]) S large
    · rfl

theorem lie_long_four_bound (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) :
    ((lie γ (Real.exp (-t/20)) o ω L).long 4).Bounded (t/40) (Real.exp (-(12*t/5))) := by
  rw [lie_long_four_eq]
  exact bounded_select _ (lie_quadratic_split γ t ht size o L ω amp).2.2.1

private theorem centeredBracket_herm {κ : Type} [Fintype κ] (A : Interaction L (Fin L))
    (V : Interaction L κ) (center : κ → Fin L) (a : ∀ i, A.region i = ball i 1)
    (v : ∀ j, V.region j = {center j}) (c : ℝ) (i : Fin L)
    (skew : star (A.term i) = -A.term i) (herm : ∀ j, (V.term j).IsHermitian) :
    ((centeredBracket A V center a v c).term i).IsHermitian := by
  change star (∑ j, (c:ℂ) • (A.term i*V.term j - V.term j*A.term i)) = _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : star (V.term j) = V.term j := (herm j).eq
  simp [star_smul,star_sub,star_mul,skew,hj,scaled,bracket,smul_sub]
  abel

theorem quadraticBank_hermitian (γ ε : ℝ) (o : ℤ) (ω : Disorder) (i : Fin L) :
    ((quadraticBank γ ε o ω L).term i).IsHermitian := by
  let A := generator (L:=L) γ ε o ω
  let R := bareFlips γ ω o L
  let V := passedFlips γ ε o ω L
  let K := SweptPulledLie.kept R V
  have sk : star (A.term i) = -A.term i := by
    by_cases hi : i ∈ regularSites L o ε ω
    · simpa only [A,generator,hi,ite_true] using
        swGenerator_skew (bareEnergy ω o) (flipTerm_isHermitian γ ω o i)
    · simp [A,generator,hi]
  have vh (j : Fin L) : (V.term j).IsHermitian := by
    change (if j ∈ regularSites L o ε ω then flipTerm γ ω o j else 0).IsHermitian
    split_ifs
    · exact flipTerm_isHermitian γ ω o j
    · exact Matrix.isHermitian_zero
  have kh (j : Fin L ⊕ Fin L) : (K.term j).IsHermitian := by
    cases j with
    | inl j => exact flipTerm_isHermitian γ ω o j
    | inr j => exact isHermitian_real_smul (-1) (vh j)
  exact (centeredBracket_herm A V id (fun _ => rfl) (fun _ => rfl) _ i sk vh).add
    (centeredBracket_herm A K (Sum.elim id id) (fun _ => rfl)
      (fun j => by cases j <;> rfl) _ i sk kh)

private theorem centeredBracket_norm {κ : Type} [Fintype κ] (A : Interaction L (Fin L))
    (V : Interaction L κ) (center : κ → Fin L) (a : ∀ i, A.region i = ball i 1)
    (v : ∀ j, V.region j = {center j}) (c : ℝ) (i : Fin L) {b : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (bound : V.Bounded 0 b) :
    ‖(centeredBracket A V center a v c).term i‖ ≤ 6*c*‖A.term i‖*b := by
  let D := scaled c (A.bracket V)
  let weight := 2*c*‖A.term i‖
  have price (j : κ) : ‖D.term (i,j)‖ ≤ weight *
      (if Disjoint (ball i 1) (V.region j) then 0 else V.weight 0 j) := by
    by_cases away : Disjoint (ball i 1) (V.region j)
    · have comm := (commute_supported_disjoint (A.supported i) (V.supported j)
        (by simpa only [a] using away)).eq
      simp [D,scaled,bracket,comm,away]
    · simp only [D,scaled,bracket,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hc,away,ite_false,Interaction.weight,zero_mul,Real.exp_zero,one_mul,weight]
      have commutator := (norm_sub_le (A.term i*V.term j) (V.term j*A.term i)).trans
        (add_le_add (norm_mul_le ..) (norm_mul_le ..))
      exact (mul_le_mul_of_nonneg_left commutator hc).trans_eq (by ring)
  have card : ((ball i 1).card:ℝ) ≤ 3 := by exact_mod_cast MFI.card_ball_le i 1
  have touch := (Interaction.touch_sum bound (ball i 1)).trans (mul_le_mul_of_nonneg_right card hb)
  calc
    _ ≤ ∑ j, ‖D.term (i,j)‖ := norm_sum_le ..
    _ ≤ ∑ j, weight*(if Disjoint (ball i 1) (V.region j) then 0 else V.weight 0 j) :=
      Finset.sum_le_sum fun j _ => price j
    _ ≤ weight*(3*b) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left touch (by dsimp only [weight]; positivity)
    _ = _ := by dsimp only [weight]; ring

/-- The physical quadratic source has one inverse first gap and two
transverse amplitudes. This estimate uses no operator norm of the full box. -/
theorem quadraticBank_term_norm (γ ε : ℝ) (hε : 0 < ε) (o : ℤ) (ω : Disorder)
    (amp : ∀ j, |transverse ω j| ≤ 1) (i : Fin L) :
    ‖(quadraticBank γ ε o ω L).term i‖ ≤ 15*(|γ|/ε)*|γ| := by
  let A := generator (L:=L) γ ε o ω
  let R := bareFlips γ ω o L
  let V := passedFlips γ ε o ω L
  let K := SweptPulledLie.kept R V
  have rb : R.Bounded 0 |γ| := by simpa using bareFlips_bound γ 0 ω o L amp
  have vb : V.Bounded 0 |γ| := bounded_select _ rb
  have kb : K.Bounded 0 (|γ|+|γ|) := by
    apply bounded_append rb
    intro j
    simpa [scaled,Interaction.weight] using vb j
  have ga : ‖A.term i‖ ≤ |γ|/ε := by
    by_cases hi : i ∈ regularSites L o ε ω
    · have ok : ¬SiteResonant ε ω (o+(i.val:ℤ)) := (Finset.mem_filter.mp hi).2
      have cert := FirstRotation.spin_generator (bareEnergy ω o) (γ*transverse ω (o+(i.val:ℤ))) i
        (div_nonneg (abs_nonneg γ) hε.le) (pass_of_not_siteResonant γ hε ok (amp _))
      simpa only [A,generator,hi,ite_true,flipTerm] using cert.2.1
    · simpa only [A,generator,hi,ite_false,norm_zero] using div_nonneg (abs_nonneg γ) hε.le
  let Q := centeredBracket A V id (fun _ => rfl) (fun _ => rfl) (elimCoeff 1)
  let B := centeredBracket A K (Sum.elim id id) (fun _ => rfl)
    (fun j => by cases j <;> rfl) (transportCoeff 1)
  have q := centeredBracket_norm A V id (fun _ => rfl) (fun _ => rfl) _ i
    (elimCoeff_bounds 1).1 (abs_nonneg _) vb
  have k := centeredBracket_norm A K (Sum.elim id id) (fun _ => rfl)
    (fun j => by cases j <;> rfl) _ i (transportCoeff_bounds 1).1 (add_nonneg (abs_nonneg _) (abs_nonneg _)) kb
  change ‖Q.term i+B.term i‖ ≤ _
  refine (norm_add_le ..).trans ((add_le_add q k).trans ?_)
  norm_num [elimCoeff,transportCoeff]
  nlinarith only [mul_le_mul_of_nonneg_right ga (abs_nonneg γ)]

theorem quadraticBank_term_bound (γ t : ℝ) (size : |γ| = Real.exp (-t))
    (o : ℤ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1) (i : Fin L) :
    ‖(quadraticBank γ (Real.exp (-t/20)) o ω L).term i‖ ≤ 15*Real.exp (-(39*t/20)) := by
  refine (quadraticBank_term_norm γ _ (Real.exp_pos _) o ω amp i).trans_eq ?_
  rw [size,mul_assoc,← Real.exp_sub,← Real.exp_add]
  congr 2
  ring

theorem quadraticBank_bounded (γ t : ℝ) (size : |γ| = Real.exp (-t))
    (o : ℤ) (L : ℕ) (ω : Disorder) (amp : ∀ j, |transverse ω j| ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (quadraticBank γ (Real.exp (-t/20)) o ω L).Bounded μ
      (45*Real.exp (3*μ)*Real.exp (-(39*t/20))) := by
  have bound := FirstRotation.centered_bound (quadraticBank γ (Real.exp (-t/20)) o ω L) 1
    (fun _ => rfl) hμ (by positivity : 0 ≤ 15*Real.exp (-(39*t/20)))
    (quadraticBank_term_bound γ t size o ω amp)
  intro j
  exact (bound j).trans_eq (by norm_num; ring)

private theorem centeredBracket_difference {κ : Type} [Fintype κ]
    (A B : Interaction L (Fin L)) (V : Interaction L κ) (center : κ → Fin L)
    (a : ∀ i, A.region i = ball i 1) (b : ∀ i, B.region i = ball i 1)
    (v : ∀ j, V.region j = {center j}) (c : ℝ) (i : Fin L) :
    (centeredBracket A V center a v c).term i - (centeredBracket B V center b v c).term i =
      (centeredBracket (difference A B (funext fun j => (a j).trans (b j).symm))
        V center a v c).term i := by
  simp only [centeredBracket, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [scaled, bracket, difference, sub_mul, mul_sub, smul_sub]
  abel

/-- The actual centered quadratic bank inherits the single-center secant of
the first generator, since both transverse banks are fixed on clear endpoints. -/
theorem quadraticBank_term_secant (γ ε : ℝ) (o : ℤ) (ω : Disorder) (i j : Fin L) (x y : ℝ)
    (he : 0 < ε) (amp : ∀ z, |transverse ω z| ≤ 1)
    (hx : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) x) (o+(i.val:ℤ)))
    (hy : ¬SiteResonant ε (vary ω (o+(i.val:ℤ)) y) (o+(i.val:ℤ))) :
    let X := vary ω (o+(i.val:ℤ)) x
    let Y := vary ω (o+(i.val:ℤ)) y
    let A := quadraticBank γ ε o X L
    let B := quadraticBank γ ε o Y L
    (j ≠ i → A.term j = B.term j) ∧
      ‖A.term j - B.term j‖ ≤ (30*|γ|^2/ε^2)*|x-y| := by
  intro X Y Q Q'
  let A := generator (L := L) γ ε o X
  let B := generator (L := L) γ ε o Y
  let E := difference A B rfl
  let R := bareFlips γ X o L
  let V := passedFlips γ ε o X L
  let K := SweptPulledLie.kept R V
  let C := centeredBracket E V id (fun _ => rfl) (fun _ => rfl) (elimCoeff 1)
  let D := centeredBracket E K (Sum.elim id id) (fun _ => rfl)
    (fun z => by cases z <;> rfl) (transportCoeff 1)
  have unchanged : passedFlips γ ε o Y L = V := (accepted_eq γ ε o ω i x y hx hy).symm
  have eq : Q.term j - Q'.term j = C.term j + D.term j := by
    have yterm : Q'.term j =
        (centeredBracket B V id (fun _ => rfl) (fun _ => rfl) (elimCoeff 1)).term j +
          (centeredBracket B K (Sum.elim id id) (fun _ => rfl)
            (fun z => by cases z <;> rfl) (transportCoeff 1)).term j := by
      dsimp only [Q', quadraticBank, centeredBracket]
      rw [unchanged]
      rfl
    rw [yterm]
    change ((centeredBracket A V id (fun _ => rfl) (fun _ => rfl) (elimCoeff 1)).term j +
      (centeredBracket A K (Sum.elim id id) (fun _ => rfl)
        (fun z => by cases z <;> rfl) (transportCoeff 1)).term j) - _ = _
    rw [add_sub_add_comm]
    exact congrArg₂ (·+·)
      (centeredBracket_difference A B V id (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (elimCoeff 1) j)
      (centeredBracket_difference A B K (Sum.elim id id) (fun _ => rfl) (fun _ => rfl)
        (fun z => by cases z <;> rfl) (transportCoeff 1) j)
  have gen := generator_term_secant γ ε o ω i j x y he (amp _) hx hy
  have rb : R.Bounded 0 |γ| := by simpa using bareFlips_bound γ 0 X o L amp
  have vb : V.Bounded 0 |γ| := bounded_select _ rb
  have kb : K.Bounded 0 (|γ|+|γ|) := by
    apply bounded_append rb
    intro k
    simpa [scaled, Interaction.weight] using vb k
  have c := centeredBracket_norm E V id (fun _ => rfl) (fun _ => rfl) _ j
    (elimCoeff_bounds 1).1 (abs_nonneg _) vb
  have d := centeredBracket_norm E K (Sum.elim id id) (fun _ => rfl)
    (fun z => by cases z <;> rfl) _ j (transportCoeff_bounds 1).1
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) kb
  have cost : ‖Q.term j - Q'.term j‖ ≤ 15 * ‖E.term j‖ * |γ| := by
    rw [eq]
    exact (norm_add_le ..).trans ((add_le_add c d).trans_eq (by norm_num [elimCoeff, transportCoeff]; ring))
  refine ⟨?_, ?_⟩
  · intro ne
    have zero : E.term j = 0 := sub_eq_zero.mpr (gen.1 ne)
    simpa only [zero, norm_zero, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using cost
  · exact cost.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gen.2 (by norm_num))
      (abs_nonneg _)).trans_eq (by ring))

end ImbrieModel.Multiscale.FirstField
