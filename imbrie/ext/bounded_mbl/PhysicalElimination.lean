import imbrie.ext.bounded_mbl.RetainedInteraction
import imbrie.ext.bounded_mbl.FrameProduct

/-! # A weighted elimination step selected by physical interval tests -/

open MBL Matrix NormedSpace MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Physical comparison intervals may have a different center, radius and
gap threshold for each proposed flip core. -/
def passingCore {ι : Type*} (J Δ : ℝ) (ω : Disorder) (o : ℕ) (center : ι → Fin L)
    (p : ι → ℕ) (g : ι → ℝ) (x : ι) : Prop :=
  BoxSep J Δ ω (o+residualStart (center x) (p x)) (residualLength (center x) (p x)) (g x)

/-- A retained interaction meeting a specified site requires a failure of at
least one of its comparison boxes. The dressed amplitudes may depend
arbitrarily on the entire sample. -/
theorem LLA.law_retained_core {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (o : ℕ)
    (center : ι → Fin L) (r p : ι → ℕ) (g : ι → ℝ) (hg : ∀ x, 0 < g x)
    (V : Disorder → ι → Op L) (i : Fin L) :
    law {ω | ∃ x, i ∈ ball (center x) (r x) ∧ V ω x ≠ 0 ∧ ¬ passingCore J Δ ω o center p g x} ≤
      ∑ x ∈ Finset.univ.filter (fun x => i ∈ ball (center x) (r x)),
        ENNReal.ofReal ((g x)^ν*C^(residualLength (center x) (p x))) := by
  classical
  let I := Finset.univ.filter (fun x => i ∈ ball (center x) (r x))
  let bad (x : ι) := {ω | ¬ passingCore J Δ ω o center p g x}
  refine le_trans (measure_mono (t := ⋃ x ∈ I, bad x) ?_) ?_
  · rintro ω ⟨x,hit,_,fail⟩
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,fail⟩⟩
  · exact (measure_biUnion_finset_le ..).trans (Finset.sum_le_sum fun x _ => lla _ _ _ (hg x))

namespace Interaction

theorem touching_norm {V : Interaction L ι} {σ b : ℝ} (hσ : 0 ≤ σ) (hV : V.Bounded σ b)
    (S : Finset (Fin L)) : (∑ x ∈ Finset.univ.filter (fun x => ¬ Disjoint (V.region x) S), ‖V.term x‖) ≤ S.card*b := by
  rw [Finset.sum_filter]
  simpa only [weight,zero_mul,Real.exp_zero,one_mul,disjoint_comm,ite_not] using touch_sum (hV.weaken hσ) S

/-- In one common physical frame eliminate every core whose physical test
passes. The remaining first-order terms have precisely the failed labels,
and their transport contributes to the weighted remainder. -/
theorem physical_elimination (D : Interaction L κ) (V : Interaction L ι) (diag : D.RealDiagonal)
    (ints : D.Intervals) (center : ι → Fin L) (r p : ι → ℕ) (d : ℕ)
    (core : ∀ x, V.region x=ball (center x) (r x))
    (herm : ∀ x, (V.term x).IsHermitian) (off : ∀ x, (V.term x).diag=0)
    {σ μ ν b t h : ℝ} (hν : 0 ≤ ν) (hμ : ν < μ) (hσ : μ < σ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hh : 0 < h) (longD : (D.long d).Bounded σ t) (hV : V.Bounded σ b)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (U : unitaryGroup (Config L) ℂ)
    (form : inEigenbasis U (boxHam J Δ ω o L) = D.total+V.total)
    (g ε k : ι → ℝ) (hg : ∀ x, 0 < g x) (hε : ∀ x, 0 ≤ ε x)
    (pull : ∀ x X, MFI.SupportedOn (ball (center x) (r x+d)) X → X*X=0 →
      let Y := (Unitary.conjStarAlgAut ℂ (Op L) U).symm X
      let H := boxHam J Δ ω o L
      ∃ Z, MFI.SupportedOn (ball (center x) (p x)) Z ∧
        ‖Z-Y‖ ≤ ε x*‖Y‖ ∧ ‖H*(Z-Y)-(Z-Y)*H‖ ≤ k x*‖Y‖)
    (margin : ∀ x, passingCore J Δ ω o center p g x → V.term x ≠ 0 →
      h+2*((ball (center x) (r x+d)).card*(b+t)) ≤
        (g x*(1-ε x-Real.sqrt (ε x*(2+ε x)))-4*k x)/4) :
    let a := ((2/h)*Real.exp (σ*(2*d)))*((2*d+1 : ℕ)*b)
    let c := 4*a*t/(σ-μ)
    let q := 4*Real.exp 1*a/(μ-ν)
    let K := open Classical in V.select fun x => ¬ passingCore J Δ ω o center p g x
    q < 1 → ∃ (A : Interaction L ι) (S : unitaryGroup (Config L) ℂ)
      (R : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
      (S : Op L)=exp A.total ∧ star A.total = -A.total ∧ A.Intervals ∧ A.Bounded σ a ∧
      inEigenbasis (S*U) (boxHam J Δ ω o L) = D.total+K.total+R.total ∧
      R.Intervals ∧ R.Bounded ν ((2*b*q+c)/(1-q)) := by
  classical
  let pass := passingCore J Δ ω o center p g
  let G := V.select pass
  let K := V.select fun x => ¬ pass x
  let a := ((2/h)*Real.exp (σ*(2*d)))*((2*d+1 : ℕ)*b)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have σ₀ := hν.trans (hμ.le.trans hσ.le)
  let T := V.append (D.long d)
  have form' : inEigenbasis U (boxHam J Δ ω o L) = diagonal (fun s => ((D.short d).energy s : ℂ)) + T.total := by
    rw [form,split_total D d,show T.total=V.total+(D.long d).total from append_total ..,
      ← (show (D.short d).RealDiagonal from diag.select _).total_eq]
    abel
  have Gcore (x : ι) : G.region x=ball (center x) (r x) := core x
  have GH (x : ι) : (G.term x).IsHermitian := by
    by_cases h : pass x <;> simp [G,select,h,herm x]
  have GO (x : ι) : (G.term x).diag=0 := by by_cases h : pass x <;> simp [G,select,h,off x]
  have gap (x : ι) (nz : G.term x ≠ 0) (s t : Config L) (ne : s ≠ t)
      (agree : ∀ j ∉ G.region x,s j=t j) :
      h ≤ |(D.short d).energy s-(D.short d).energy t| := by
    have px : pass x := by by_contra no; exact nz (by simp [G,select,no])
    have vn : V.term x ≠ 0 := by simpa [G,select,px] using nz
    have box : BoxSep J Δ ω (o+residualStart (center x) (p x)) (residualLength (center x) (p x)) (g x) := px
    have sub : ball (center x) (r x) ⊆ ball (center x) (r x+d) := by intro j hj; simp [ball] at hj ⊢; omega
    have loc := D.short_local ints (center x) (r x) d
    have tested := box.dressed_transition_gap_tail (center x) (hg x) U sub (η := 0) le_rfl
      (fun s t out z => by rw [loc s t out z,sub_self,abs_zero]) (hε x) (pull x) T.region T.supported
      form' ne (by simpa only [← Gcore x] using agree)
    have budget := margin x px vn
    have touch := touching_norm σ₀ (bounded_append hV longD) (ball (center x) (r x+d))
    change (∑ j ∈ Finset.univ.filter (fun j => ¬ Disjoint (T.region j) (ball (center x) (r x+d))), ‖T.term j‖) ≤ _ at touch
    linarith only [budget,tested,touch]
  dsimp only
  intro small
  obtain ⟨A,S,R,unit,skew,reg,hA,hrot,ri,rB⟩ := nonresonant_step_of_short_gap D G diag ints center r d Gcore GH GO
    hν hμ hσ hb ht hh longD (bounded_select pass hV) gap small
  have ai := intervals_of_balls center (fun x => r x+d) reg
  have ki : K.Intervals := intervals_select (intervals_of_balls center r core) _
  have kne (x : ι) : (K.region x).Nonempty := ⟨center x,by change _ ∈ V.region x; simp [core,ball]⟩
  obtain ⟨T,keq,ti,tB⟩ := retained_correction A K ai ki kne hν hμ ha hb (hA.weaken hσ.le)
    ((bounded_select _ hV).weaken hσ.le) small
  have rotK : inEigenbasis S K.total=K.total+T.total := by
    simpa only [inEigenbasis,unit,star_exp,skew] using keq
  have split : V.total=G.total+K.total := select_complement V pass
  refine ⟨A,S,R.append T,unit,skew,ai,hA,?_,intervals_append ri ti,?_⟩
  · have comp : inEigenbasis (S*U) (boxHam J Δ ω o L) = inEigenbasis S (inEigenbasis U (boxHam J Δ ω o L)) := by
      simp [inEigenbasis,star_mul,mul_assoc]
    rw [comp,form,split,← add_assoc,inEigenbasis, mul_add,add_mul]
    change inEigenbasis S (D.total+G.total)+inEigenbasis S K.total=_
    rw [hrot,rotK,append_total]
    abel
  · have both := bounded_append rB tB
    intro i
    exact (both i).trans_eq (by dsimp [a]; ring)

/-- After a finite sequence of interval rotations, the accumulated generator
strength supplies both errors in the next physical comparison test. -/
theorem physical_elimination_after_product {τ : ℕ → Type} [∀ j,Fintype (τ j)]
    (G : (j : ℕ) → Interaction L (τ j)) (U : ℕ → unitaryGroup (Config L) ℂ)
    (s : ℕ → ℝ) (n : ℕ) {M ξ : ℝ} (hξ : 0 < ξ)
    (room : 2*(∑ j ∈ Finset.range n,s j)+ξ ≤ M)
    (gi : ∀ j < n,(G j).Intervals) (gs : ∀ j < n,0 ≤ s j)
    (gb : ∀ j < n,(G j).Bounded M (s j))
    (fr : ∀ j < n,(U j : Op L)=exp (G j).total)
    (sk : ∀ j < n,star (G j).total = -(G j).total)
    (D : Interaction L κ) (V : Interaction L ι) (diag : D.RealDiagonal)
    (ints : D.Intervals) (center : ι → Fin L) (r p : ι → ℕ) (d : ℕ)
    (core : ∀ x,V.region x=ball (center x) (r x))
    (herm : ∀ x,(V.term x).IsHermitian) (off : ∀ x,(V.term x).diag=0)
    {σ μ ν b t h : ℝ} (hν : 0 ≤ ν) (hμ : ν < μ) (hσ : μ < σ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hh : 0 < h) (longD : (D.long d).Bounded σ t) (hV : V.Bounded σ b)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (fields : ∀ j : Fin L, |ω (o+j.val)| ≤ 1)
    (form : inEigenbasis (frameProduct U n) (boxHam J Δ ω o L) = D.total+V.total)
    (g : ι → ℝ) (hg : ∀ x,0 < g x) :
    let f x := Real.exp (M*(ball (center x) (r x+d)).card)
    let ε x := Real.exp (-ξ*p x)*f x
    let k x := 6*(1+2*|J|+|Δ|)*Real.exp (-(ξ/2)*p x)/(ξ/2)*f x
    let a := ((2/h)*Real.exp (σ*(2*d)))*((2*d+1 : ℕ)*b)
    let c := 4*a*t/(σ-μ)
    let q := 4*Real.exp 1*a/(μ-ν)
    let K := open Classical in V.select fun x => ¬ passingCore J Δ ω o center p g x
    (∀ x, passingCore J Δ ω o center p g x → V.term x ≠ 0 →
      h+2*((ball (center x) (r x+d)).card*(b+t)) ≤
        (g x*(1-ε x-Real.sqrt (ε x*(2+ε x)))-4*k x)/4) →
    q < 1 → ∃ (A : Interaction L ι) (S : unitaryGroup (Config L) ℂ)
      (R : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
      (S : Op L)=exp A.total ∧ star A.total = -A.total ∧ A.Intervals ∧ A.Bounded σ a ∧
      inEigenbasis (S*frameProduct U n) (boxHam J Δ ω o L) = D.total+K.total+R.total ∧
      R.Intervals ∧ R.Bounded ν ((2*b*q+c)/(1-q)) := by
  dsimp only
  intro margin
  apply physical_elimination D V diag ints center r p d core herm off hν hμ hσ hb ht hh longD hV
    J Δ ω o (frameProduct U n) form g _ _ hg (fun x => by positivity) _ margin
  intro x X supp _
  exact frameProduct_window G U s n hξ room gi gs gb fr sk (center x) (r x+d) (p x) supp J Δ ω o fields

end Interaction

/-- The length-dependent gap scale in exponential form. -/
theorem historyGap_eq_exp (v : ℝ) (C : ℝ) (m : ℕ) :
    historyGap v C m = Real.exp (-(Real.log (128*(1+|C|))/v)*m) := by
  let z := 128*(1+|C|)
  have hz : 0 < z := by dsimp [z]; positivity
  change ((1/z)^m : ℝ)^(1/v) = _
  rw [Real.rpow_def_of_pos (pow_pos (one_div_pos.mpr hz) _),Real.log_pow,one_div,Real.log_inv]
  congr 1
  dsimp [z]
  ring

/-- Clipping either end of the comparison box preserves the failure bound
for its proposed length, uniformly in the offset and the center. -/
theorem LLA.law_product_comparison_failure {J Δ v C : ℝ} (lla : LLA J Δ v C) (hv : 0 < v)
    (o : ℕ) (i : Fin L) (p : ℕ) :
    law {ω | ¬ BoxSep J Δ ω (o+residualStart i p) (residualLength i p) (historyGap v C (2*p+3))} ≤
      (ENNReal.ofReal (1/128))^(2*p+3) := by
  exact (lla _ _ _ (by unfold historyGap; positivity)).trans
    (historyGap_rate_of_le hv C (by unfold residualLength residualStart; omega))

/-- The radius at which truncation fits inside the physical gap budget.
For fixed weights this grows linearly with the number of input sites. -/
def comparisonRadius (M ξ γ D : ℝ) (s : ℕ) : ℕ :=
  ⌈(M*s+3*γ+Real.log (16*(1+D)))/(ξ/2-2*γ)⌉₊

/-- At the LLA threshold for a box of up to `2*p+3` sites, a spatial rate
above four times the logarithmic cost per physical site leaves at least
one sixteenth of the gap after both frame truncation errors. -/
theorem historyGap_product_margin {v M ξ : ℝ} (hv : 0 < v) (C J Δ : ℝ) (s p : ℕ) :
    let γ := Real.log (128*(1+|C|))/v
    let D := 6*(1+2*|J|+|Δ|)/(ξ/2)
    let g := historyGap v C (2*p+3)
    let f := Real.exp (M*s)
    let ε := Real.exp (-ξ*p)*f
    let k := 6*(1+2*|J|+|Δ|)*Real.exp (-(ξ/2)*p)/(ξ/2)*f
    4*γ < ξ → comparisonRadius M ξ γ D s ≤ p →
      g/16 ≤ (g*(1-ε-Real.sqrt (ε*(2+ε)))-4*k)/4 := by
  intro γ D g f ε k rate hp
  have hg0 : 0 ≤ γ := div_nonneg (Real.log_nonneg (by linarith [abs_nonneg C] : 1 ≤ 128*(1+|C|))) hv.le
  have hξ : 0 < ξ := by linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let B := 16*(1+D)
  have hB : 0 < B := by dsimp [B]; positivity
  have den : 0 < ξ/2-2*γ := by linarith
  have radius : M*s+3*γ+Real.log B ≤ (p:ℝ)*(ξ/2-2*γ) :=
    (div_le_iff₀ den).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hp))
  have geq : g = Real.exp (-γ*(2*(p:ℝ)+3)) := by
    simp only [g,historyGap_eq_exp v,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,γ]
  have gpos : 0 < g := geq ▸ Real.exp_pos _
  have gsmall : g ≤ 1 := by rw [geq]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg0) (by positivity))
  let E := Real.exp (-(ξ/2)*p)*f
  have en : 0 ≤ E := by dsimp [E,f]; positivity
  have paid : B*E ≤ g := by
    rw [geq,show B=Real.exp (Real.log B) from (Real.exp_log hB).symm]
    simp only [E,f,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [radius]
  have es : ε ≤ E := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith : -ξ ≤ -(ξ/2)) (Nat.cast_nonneg _)
  have en' : 0 ≤ ε := by dsimp [ε,f]; positivity
  have ks : k=D*E := by dsimp [k,D,E]; ring
  have both : 16*E+16*(D*E) ≤ g := by calc
    _ = B*E := by dsimp [B]; ring
    _ ≤ _ := paid
  have eps : ε ≤ 1/16 := by linarith only [es,both,gsmall,mul_nonneg hD en]
  have arg : ε*(2+ε) ≤ (7/16:ℝ)^2 := by
    have m := mul_le_mul eps (show 2+ε ≤ 2+1/16 by linarith) (by linarith : 0 ≤ 2+ε) (by norm_num : (0:ℝ) ≤ 1/16)
    norm_num at m ⊢
    linarith
  have sq : Real.sqrt (ε*(2+ε)) ≤ 7/16 := (Real.sqrt_le_iff.mpr ⟨by norm_num,arg⟩)
  have factor : 1/2 ≤ 1-ε-Real.sqrt (ε*(2+ε)) := by linarith only [eps,sq]
  rw [ks]
  linarith only [both,en,mul_le_mul_of_nonneg_left factor gpos.le]

end BoundedMBL
