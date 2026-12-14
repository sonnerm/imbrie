import imbrie.ext.bounded_mbl.RangeSplit
import imbrie.ext.bounded_mbl.InteractionSeries
import imbrie.ext.bounded_mbl.ConjugationWindow

/-! # An exact nonresonant step with a weighted output interaction -/

open MBL Matrix NormedSpace MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι κ χ : Type u} [Fintype ι] [Fintype κ] [Fintype χ]

/-- Each term is a diagonal matrix with real entries in the working basis. -/
def RealDiagonal (D : Interaction L κ) := ∀ x, D.term x = diagonal (fun s => (((D.term x) s s).re : ℂ))

theorem RealDiagonal.total_eq {D : Interaction L κ} (diag : D.RealDiagonal) :
    D.total = diagonal (fun s => (D.energy s : ℂ)) := by
  ext s t
  simp only [total,Matrix.sum_apply,energy,Complex.ofReal_sum]
  by_cases eq : s=t
  · subst t
    rw [Matrix.diagonal_apply_eq]
    apply Finset.sum_congr rfl
    intro x _
    exact (congrArg (fun K : Op L => K s s) (diag x)).trans (Matrix.diagonal_apply_eq ..)
  · rw [Matrix.diagonal_apply_ne _ eq]
    apply Finset.sum_eq_zero
    intro x _
    exact (congrArg (fun K : Op L => K s t) (diag x)).trans (Matrix.diagonal_apply_ne _ eq)

omit [Fintype κ] in
theorem RealDiagonal.select {D : Interaction L κ} (diag : D.RealDiagonal)
    (p : κ → Prop) [DecidablePred p] : (D.select p).RealDiagonal := by
  intro x
  by_cases on : p x
  · simpa only [Interaction.select,on,ite_true] using diag x
  · simp [Interaction.select,on]

omit [Fintype κ] in
theorem intervals_select {D : Interaction L κ} (ints : D.Intervals)
    (p : κ → Prop) [DecidablePred p] : (D.select p).Intervals := by
  intro x nz
  by_cases on : p x
  · exact ints x (by simpa [select,on] using nz)
  · exact False.elim (nz (by simp [select,on]))

omit [Fintype ι] in
theorem intervals_of_balls {V : Interaction L ι} (center : ι → Fin L) (r : ι → ℕ)
    (core : ∀ x, V.region x=ball (center x) (r x)) : V.Intervals := by
  intro x _ j hj k hk z hz
  obtain ⟨le,lt⟩ := Finset.mem_Icc.mp hz
  change j.val ≤ z.val at le
  change z.val ≤ k.val at lt
  simp [core,ball] at hj hk ⊢
  omega

omit [Fintype κ] in
theorem intervals_scaled {V : Interaction L κ} (ints : V.Intervals) (z : ℝ) :
    (scaled z V).Intervals := by
  intro x nz
  exact ints x (fun eq => nz (by simp [scaled,eq]))

theorem resum_intervals {t : ℕ → Type u} [∀ n,Fintype (t n)] (P : (n : ℕ) → Interaction L (t n))
    (ints : ∀ n, (P n).Intervals) (R : Interaction L (Finset (Fin L)))
    (reg : ∀ S, R.region S=S) (eq : ∀ S,R.term S=∑' n,piece (P n) S) : R.Intervals := by
  intro S nz
  rw [reg]
  by_contra fail
  apply nz
  rw [eq]
  have zero (n : ℕ) : piece (P n) S = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hx
    · by_contra hn
      exact fail (hx ▸ ints n x hn)
    · rfl
  simp [zero]

/-- For any family of passing cores, a single unitary conjugates the interacting
matrix into its diagonal background plus a new finite interval interaction.
The spectator error is a commutator with the long diagonal alone. -/
theorem nonresonant_step_of_short_gap_with_amplitude (D : Interaction L κ) (V : Interaction L ι) (diag : D.RealDiagonal)
    (ints : D.Intervals) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x=ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian) (off : ∀ x, (V.term x).diag=0)
    {σ μ ν b t h : ℝ} (hν : 0 ≤ ν) (hμ : ν < μ) (hσ : μ < σ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hh : 0 < h) (longD : (D.long d).Bounded σ t) (hV : V.Bounded σ b)
    (gap : ∀ x, V.term x ≠ 0 → ∀ s t : Config L, s ≠ t →
      (∀ j ∉ V.region x, s j=t j) →
      h ≤ |(D.short d).energy s-(D.short d).energy t|) :
    let a := ((2/h)*Real.exp (σ*(2*d)))*((2*d+1 : ℕ)*b)
    let c := 4*a*t/(σ-μ)
    let q := 4*Real.exp 1*a/(μ-ν)
    q < 1 → ∃ (A : Interaction L ι) (U : unitaryGroup (Config L) ℂ)
      (R : Interaction L (Finset (Fin L))), (U : Op L)=exp A.total ∧ star A.total = -A.total ∧
      (∀ x, A.region x=ball (center x) (r x+d)) ∧ (∀ x, ‖A.term x‖ ≤ (2/h)*‖V.term x‖) ∧ A.Bounded σ a ∧
      inEigenbasis U (D.total+V.total) = D.total+R.total ∧
      R.Intervals ∧ R.Bounded ν ((b*q+c)/(1-q)) := by
  let a := ((2/h)*Real.exp (σ*(2*d)))*((2*d+1 : ℕ)*b)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let G := D.short d
  let T := D.long d
  have diagG : G.total = diagonal (fun s => (G.energy s : ℂ)) := (diag.select _).total_eq
  have step (x : ι) : ∃ S : Op L, MFI.SupportedOn (ball (center x) (r x+d)) S ∧
      star S = -S ∧ ‖S‖ ≤ (2/h)*‖V.term x‖ ∧ S*G.total-G.total*S = -V.term x := by
    by_cases zero : V.term x=0
    · exact ⟨0,fun _ _ _ => Commute.zero_right _,by simp,by simp [zero],by simp [zero]⟩
    let F := V.region x
    have inside : F ⊆ ball (center x) (r x+d) := by
      intro j hj; simp [F,core,ball] at hj ⊢; omega
    have flips : FlipsIn F (V.term x) := by
      rintro s t ⟨j,hj,neq⟩
      exact HeavyTail.apply_eq_zero_of_commute_z _ j (V.supported x j hj (pauli 2)).symm s t neq
    have loc : LocalEnergyDifferences G.energy F (ball (center x) (r x+d)) := by
      simpa [G,F,core] using D.short_local ints (center x) (r x) d
    rw [diagG]
    apply local_generator G.energy loc ⟨flips,(V.supported x).mono inside⟩ (herm x) (off x) hh
    intro s t ne agree
    exact gap x zero s t ne agree
  dsimp only
  intro small
  obtain ⟨A,reg,skew,can,amp,bound⟩ := assemble_generators_with_amplitude V center r d core (hν.trans (hμ.le.trans hσ.le)) hb hh hV G.total step
  have haB : A.Bounded σ a := bound
  let E := A.bracket T
  have split := split_total D d
  change D.total=G.total+T.total at split
  have cancel : A.total*D.total-D.total*A.total+V.total=E.total := by
    rw [split,mul_add,add_mul]
    change _ = (A.bracket T).total
    rw [total_bracket]
    rw [show A.total*G.total+A.total*T.total-(G.total*A.total+T.total*A.total)+V.total =
      (A.total*G.total-G.total*A.total)+V.total+(A.total*T.total-T.total*A.total) by abel,can]
    abel
  have eB := bounded_bracket (hν.trans hμ.le) hσ haB longD ha ht
  have vne (x : ι) : (V.region x).Nonempty := ⟨center x,by simp [core,ball]⟩
  have ene (x : ι × κ) : (E.region x).Nonempty :=
    ⟨center x.1,Finset.mem_union_left _ (by simp [reg,ball])⟩
  obtain ⟨R,eq,rB,rreg,terms⟩ := elimination_interaction A V E D.total cancel vne ene hν hμ
    ha hb (by positivity) (haB.weaken hσ.le) (hV.weaken hσ.le) eB small
  have ai := intervals_of_balls center (fun x => r x+d) reg
  have vi := intervals_of_balls center r core
  have ei : E.Intervals := bracket_intervals ai (intervals_select ints _)
  have ri : R.Intervals := by
    apply resum_intervals _ _ R rreg terms
    intro n x
    cases x with
    | inl x => exact intervals_scaled (nested_intervals ai vi n) _ x
    | inr x => exact intervals_scaled (nested_intervals ai ei n) _ x
  let inv := invertibleExpOfMemBall (𝕂 := ℂ) (x := A.total) (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)
  let U : unitaryGroup (Config L) ℂ := ⟨exp A.total,by
    change exp A.total ∈ unitary (Op L)
    rw [Unitary.mem_iff,star_exp,skew]
    exact ⟨inv.invOf_mul_self,inv.mul_invOf_self⟩⟩
  refine ⟨A,U,R,rfl,skew,reg,amp,haB,?_,ri,rB⟩
  change exp A.total*(D.total+V.total)*star (exp A.total) = _
  rwa [star_exp,skew]

theorem nonresonant_step_of_short_gap (D : Interaction L κ) (V : Interaction L ι) (diag : D.RealDiagonal)
    (ints : D.Intervals) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x=ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian) (off : ∀ x, (V.term x).diag=0)
    {σ μ ν b t h : ℝ} (hν : 0 ≤ ν) (hμ : ν < μ) (hσ : μ < σ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hh : 0 < h) (longD : (D.long d).Bounded σ t) (hV : V.Bounded σ b)
    (gap : ∀ x, V.term x ≠ 0 → ∀ s t : Config L, s ≠ t →
      (∀ j ∉ V.region x, s j=t j) →
      h ≤ |(D.short d).energy s-(D.short d).energy t|) :
    let a := ((2/h)*Real.exp (σ*(2*d)))*((2*d+1 : ℕ)*b)
    let c := 4*a*t/(σ-μ)
    let q := 4*Real.exp 1*a/(μ-ν)
    q < 1 → ∃ (A : Interaction L ι) (U : unitaryGroup (Config L) ℂ)
      (R : Interaction L (Finset (Fin L))), (U : Op L)=exp A.total ∧ star A.total = -A.total ∧
      (∀ x, A.region x=ball (center x) (r x+d)) ∧ A.Bounded σ a ∧
      inEigenbasis U (D.total+V.total) = D.total+R.total ∧
      R.Intervals ∧ R.Bounded ν ((b*q+c)/(1-q)) := by
  dsimp only
  intro small
  obtain ⟨A,U,R,unit,skew,reg,_,bound,eq,ri,rB⟩ :=
    nonresonant_step_of_short_gap_with_amplitude D V diag ints center r d core herm off
      hν hμ hσ hb ht hh longD hV gap small
  exact ⟨A,U,R,unit,skew,reg,bound,eq,ri,rB⟩

/-- A stronger weight on the diagonal supplies both the truncated gap and
the weighted norm of the discarded diagonal interaction. -/
theorem nonresonant_step (D : Interaction L κ) (V : Interaction L ι) (diag : D.RealDiagonal)
    (ints : D.Intervals) (center : ι → Fin L) (r : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x=ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian) (off : ∀ x, (V.term x).diag=0)
    {M σ μ ν b B h : ℝ} (hν : 0 ≤ ν) (hμ : ν < μ) (hσ : μ < σ) (hM : σ ≤ M)
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hh : 0 < h) (hD : D.Bounded M B) (hV : V.Bounded σ b)
    (gap : ∀ x, V.term x ≠ 0 → ∀ s t : Config L, s ≠ t →
      (∀ j ∉ V.region x, s j=t j) →
      h+2*((V.region x).card*(Real.exp (-M*d)*B)) ≤ |D.energy s-D.energy t|) :
    let a := ((2/h)*Real.exp (σ*(2*d)))*((2*d+1 : ℕ)*b)
    let c := 4*a*(Real.exp (-(M-σ)*d)*B)/(σ-μ)
    let q := 4*Real.exp 1*a/(μ-ν)
    q < 1 → ∃ (A : Interaction L ι) (U : unitaryGroup (Config L) ℂ)
      (R : Interaction L (Finset (Fin L))), (U : Op L)=exp A.total ∧ star A.total = -A.total ∧
      (∀ x, A.region x=ball (center x) (r x+d)) ∧ A.Bounded σ a ∧
      inEigenbasis U (D.total+V.total) = D.total+R.total ∧
      R.Intervals ∧ R.Bounded ν ((b*q+c)/(1-q)) := by
  apply nonresonant_step_of_short_gap D V diag ints center r d core herm off hν hμ hσ hb
    (by positivity) hh (long_bounded hM hD d) hV
  intro x nz s t ne agree
  have first := gap x nz s t ne agree
  have next := short_gap (hν.trans (hμ.le.trans (hσ.le.trans hM))) hD d agree
  linarith only [first,next]

end BoundedMBL.Interaction
