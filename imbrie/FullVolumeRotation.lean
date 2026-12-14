import imbrie.LogPowerFamilyResponse

/-! # A single exact rotation with the full source and the old reserve -/
noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix NormedSpace BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FullVolume
open FiniteOrder FrozenEpoch Interaction
variable {L : ℕ} {ι : Type} [Fintype ι]

def nextSource (G : Interaction L ι) (X S : Interaction L (Region L)) (W : ℕ) :=
  ((X.long W).append (SweptPulledLie.correction G X S)).bySupport.hermitianPart

/-- The long part of the incoming source is retained exactly. All Lie
terms, including feedback on that long part, enter the next source. -/
theorem rotate {γ t A A' μ v ν p : ℝ} {o : ℤ} {ω : Disorder} {d r W k : ℕ}
    {marks marks' old : Region L}
    (x : LogPower.State γ t o ω L A μ d r marks (LogPower.transportLoss k))
    (g : ℝ) (hg : 0 < g) (G : Interaction L ι)
    (same : G.total = (generator x.energy g d old (x.X.short W).offPart x.local_gaps).total)
    (ints : G.Intervals) (bound : G.Bounded v p)
    (inside : ∀ j, x.P.term j ≠ 0 → x.P.region j ⊆ old)
    (grow : marks ⊆ marks') (cover : Covers x.energy g d W old marks')
    (vle : v ≤ μ) (ν0 : 2 ≤ ν) (loss : ν < v) (p0 : 0 ≤ p)
    (slots : 2*p ≤ 1/(((2:ℕ)^(k+2):ℕ)+1:ℝ))
    (half : 4*Real.exp 1*p/(v-ν) < 1)
    (price : Real.exp (-(μ-ν)*W)*Real.exp (-A) +
      (Real.exp (-A)+2*(2*Real.exp (-A)))*(4*Real.exp 1*p/(v-ν))/(1-4*Real.exp 1*p/(v-ν))
        ≤ Real.exp (-A')) :
    let Y := x.X.short W
    let S := accepted x.energy g d old Y.offPart
    ∃ y : LogPower.State γ t o ω L A' ν (max d W) (max r W) marks' (LogPower.transportLoss (k+1)),
      y.D = (x.D.append Y.diagPart).bySupport ∧ y.X = nextSource G x.X S W ∧
      y.P = (x.P.append (deferred x.energy g d old Y.offPart)).bySupport ∧
      ∀ i : Fin L, ‖lbit y.U i 2 - lbit x.U i 2‖ ≤ 2*p := by
  intro Y S
  let B := deferred x.energy g d old Y.offPart
  let D := diagonal (fun s => (x.energy s:ℂ))
  let T := SweptPulledLie.correction G x.X S
  let Z := ((x.X.long W).append T).bySupport
  let DD := x.D.append Y.diagPart
  let PP := x.P.append B
  have yHerm (j) : (Y.term j).IsHermitian := by
    change (if _ then x.X.term j else 0).IsHermitian
    split_ifs <;> first | exact x.sourceHerm _ | exact isHermitian_zero
  have yi : Y.Intervals := intervals_select x.sourceIntervals _
  have sk : star G.total = -G.total := same ▸ skew x.energy g d old Y.offPart x.local_gaps (off_herm Y yHerm)
  let V := ClearSweep.frame G sk
  have cancelG : G.total*D-D*G.total = -S.total := by
    rw [same]
    exact cancel x.energy hg d old Y.offPart x.local_gaps (off_zero Y yHerm)
  have yBound := Interaction.bounded_select (fun j => (x.X.region j).card < W) (x.sourceMass.weaken vle)
  have sb : S.Bounded v (2*Real.exp (-A)) := bounded_select _ (Y.offPart_bound yBound)
  obtain ⟨rot,ti,tb⟩ := SweptPulledLie.eliminate G x.X S D cancelG ints x.sourceIntervals
    (intervals_select (Y.part_intervals yi).2 _) (by linarith only [ν0]) loss p0 (Real.exp_pos _).le
    (by positivity) bound (x.sourceMass.weaken vle) sb half
  have fixed : inEigenbasis V x.P.total = x.P.total := by
    have f := fixes_reserve x.energy g d old Y.offPart x.local_gaps (off_herm Y yHerm) x.P inside
    simpa only [V,ClearSweep.frame,inEigenbasis,same] using f
  have rotated : inEigenbasis V (D+x.X.total) = D+(x.X.total-S.total)+T.total := by
    simpa only [V,ClearSweep.frame,inEigenbasis,star_exp,sk,T] using rot
  have partition : Y.total = Y.diagPart.total+(S.total+B.total) := by
    rw [← show Y.offPart.total = S.total+B.total from select_complement Y.offPart _,Y.offPart_total,Y.diagPart_total]
    abel
  have form : inEigenbasis (V*x.U) (boxHam γ ω o L) = bareDiagonal ω o L+DD.total+PP.total+Z.total := by
    have h : inEigenbasis x.U (boxHam γ ω o L) = (D+x.X.total)+x.P.total := by rw [x.installed_form]; dsimp only [D]; abel
    have comp : inEigenbasis (V*x.U) (boxHam γ ω o L) = inEigenbasis V (inEigenbasis x.U (boxHam γ ω o L)) := by
      simp [inEigenbasis,Matrix.mul_assoc]
    rw [comp,h,show inEigenbasis V ((D+x.X.total)+x.P.total) =
      inEigenbasis V (D+x.X.total)+inEigenbasis V x.P.total from by simp [inEigenbasis,mul_add,add_mul],rotated,fixed]
    dsimp only [D,DD,PP,Z]
    rw [x.energy_eq,bySupport_total,append_total,append_total,append_total,x.X.split_total W,← show x.X.short W = Y from rfl,partition]
    abel
  have hd : DD.RealDiagonal := by rintro (j|j); exact x.diag j; exact Y.diagPart_real j
  have ph (j) : (PP.term j).IsHermitian := by
    rcases j with j|j
    · exact x.reserveHerm j
    · change (if _ then Y.offPart.term j else 0).IsHermitian
      split_ifs <;> first | exact off_herm Y yHerm j | exact isHermitian_zero
  have zh : Z.total.IsHermitian := by
    have eq : Z.total = inEigenbasis (V*x.U) (boxHam γ ω o L)-(bareDiagonal ω o L+DD.total+PP.total) := by rw [form]; abel
    have dh : DD.total.IsHermitian := by rw [hd.total_eq]; exact isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
    rw [eq]
    exact (isHermitian_inEigenbasis (boxHam_isHermitian γ ω o L)).sub
      (((bareDiagonal_isHermitian ..).add dh).add (total_hermitian PP ph))
  have sum : Z.hermitianPart.total = Z.total := by
    rw [hermitianPart_total,(show IsSelfAdjoint Z.total from zh.star_eq).coe_selfAdjointPart_apply ℝ]
  have short (j) (nz : Y.term j ≠ 0) : (Y.region j).card ≤ W := by
    by_contra! big
    apply nz
    exact ite_eq_right (Nat.not_lt.mpr big.le)
  have zbd : Z.hermitianPart.Bounded ν (Real.exp (-A')) := fun i =>
    ((Interaction.bySupport_bounded (bounded_append (long_bounded (loss.le.trans vle) x.sourceMass W) tb)).hermitianPart i).trans price
  refine ⟨{ D := DD.bySupport, P := PP.bySupport, X := Z.hermitianPart, U := V*x.U
            form := by simpa only [bySupport_total,sum] using form
            diag := grouped_diag hd
            diagIntervals := grouped_intervals (intervals_append x.diagIntervals (Y.part_intervals yi).1)
            collar := x.collar.trans (le_max_left ..)
            diagWidth := ?_
            reserveHerm := ?_
            reserveAnchor := ?_
            sourceHerm := Z.hermitianPart_term
            sourceIntervals := (grouped_intervals (intervals_append (intervals_select x.sourceIntervals _) ti)).hermitianPart
            sourceMass := zbd
            transport := ?_ },rfl,rfl,rfl,?_⟩
  · intro F nz
    obtain ⟨j,rfl,live⟩ := DD.bySupport_witness F nz
    rcases j with j|j
    · exact (x.diagWidth _ live).trans (le_max_left ..)
    · exact (short j (fun z => live (by change realDiag (Y.term j)=0; simp [z,realDiag]))).trans (le_max_right ..)
  · intro F
    change star (PP.piece F) = _
    simp only [piece,star_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : PP.region j = F <;> simp [h,(ph j).star_eq]
  · intro F nz
    obtain ⟨j,rfl,live⟩ := PP.bySupport_witness F nz
    rcases j with j|j
    · obtain ⟨i,inM,fit⟩ := x.reserveAnchor _ live
      exact ⟨i,grow inM,fit.trans (ball_subset_ball (by simp))⟩
    · have fail : ¬Pass x.energy g d old (Y.region j) := by
        intro ok
        exact live (ite_eq_right (not_not.mpr ok))
      have nzY : Y.term j ≠ 0 := by
        intro z
        apply live
        change (if _ then Y.term j-realDiag (Y.term j) else 0) = 0
        simp [z,realDiag]
      obtain ⟨i,inM,fit⟩ := cover _ (short j nzY) (yi j nzY) fail
      exact ⟨i,inM,fit.trans (ball_subset_ball (by simp))⟩
  · let n := (2:ℕ)^(k+2)
    have move : LogSquaredSweep.Transport n 1 (V*1) := LogSquaredSweep.transport_step (LogSquaredSweep.transport_one (L:=L) n) G ints
      (V:=V) rfl sk p0 (bound.weaken (by linarith only [ν0,loss])) slots
    rw [mul_one] at move
    rw [LogPower.transportLoss_succ]
    apply x.transport.product (LogPower.TransportBudget.of_sweep move ?_)
    unfold LogPower.epochLoss
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have eq : (1/2:ℝ)^(k+2)*(n:ℝ) = 1 := by dsimp [n]; push_cast; rw [← mul_pow]; norm_num
    nlinarith only [eq,show 0 ≤ (1/2:ℝ)^(k+2) by positivity]
  · intro i
    change ‖lbit (V*x.U) i 2 - lbit x.U i 2‖ ≤ 2*p
    have pull : lbit (V*x.U) i 2 - lbit x.U i 2 =
        inEigenbasis (star x.U) (lbit V i 2 - siteOp i (pauli 2)) := by
      simp only [lbit,inEigenbasis,Unitary.coe_star,star_star,Submonoid.coe_mul,star_mul,
        mul_sub,sub_mul,Matrix.mul_assoc]
    rw [pull,norm_inEigenbasis]
    exact FreeRotation.pauli_motion G V rfl sk (by linarith only [ν0,loss]) p0 bound i 2

end ImbrieModel.Multiscale.FullVolume
