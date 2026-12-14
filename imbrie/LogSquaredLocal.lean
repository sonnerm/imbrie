import imbrie.LogSquaredLocalTerminal
import imbrie.LogSquaredLocalLaw
import imbrie.LogSquaredLocalDensity
import imbrie.LogSquaredSchedule
import imbrie.LogSquaredRun

/-! # Logarithm-squared conservation of dressed z-spins -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale MeasureTheory Filter
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogSquaredSweep

/-- Number of perturbative orders reached before terminal settlement. -/
def lastOrder (t : ℝ) : ℕ := ⌊t/256000000⌋₊

/-- The physical schedule attains an explicit linear lower bound after rounding. -/
theorem lastOrder_linear :
    ∀ᶠ t : ℝ in atTop, (1/512000000)*t ≤ (lastOrder t:ℝ) := by
  filter_upwards [eventually_ge_atTop (512000000:ℝ)] with t ht
  have floor := Nat.lt_floor_add_one (t/256000000)
  dsimp only [lastOrder]
  linarith only [floor,ht]

/-- The volume-scaled terminal error is uniform over the whole linear
run. The factor `1+n` is paid for by the extra power of the coupling. -/
private theorem finish_budget {t : ℝ} {n : ℕ} (ht : 0 ≤ t) (hn : (n:ℝ) ≤ t) :
    FiniteOrder.mass n t+(n:ℝ)*Real.exp (-((n:ℝ)+2)*t) ≤ Real.exp (-(1/4)*t*n) := by
  have nh := Nat.cast_nonneg (α:=ℝ) n
  have hi : Real.exp (-((n:ℝ)+2)*t) ≤ FiniteOrder.mass n t := by
    apply Real.exp_le_exp.mpr
    unfold FiniteOrder.order
    linarith only [ht,mul_nonneg nh ht]
  have cost : 1+(n:ℝ) ≤ Real.exp t := by linarith only [hn,Real.add_one_le_exp t]
  calc
    _ ≤ FiniteOrder.mass n t+(n:ℝ)*FiniteOrder.mass n t :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hi nh)
    _ = (1+(n:ℝ))*FiniteOrder.mass n t := by ring
    _ ≤ Real.exp t*FiniteOrder.mass n t :=
      mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le
    _ = _ := by
      rw [FiniteOrder.mass,← Real.exp_add,FiniteOrder.order]
      congr 1
      ring

/-- The terminal cutoff accommodates the chosen linear order. -/
theorem order_room {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (first : 1 ≤ n) (cap : n ≤ lastOrder t) :
    let N := ⌊t/2000000⌋₊
    (n:ℝ) ≤ t/2048 ∧ 64*(n+2) ≤ LogSquaredSchedule.width N ∧ 1 ≤ N := by
  intro N
  have ord : (n:ℝ) ≤ t/256000000 :=
    (Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
  have rounded : 128*n ≤ N := by
    apply Nat.le_floor
    push_cast
    linarith only [ord]
  have width : 64*(n+2) ≤ LogSquaredSchedule.width N := by
    unfold LogSquaredSchedule.width
    omega
  exact ⟨by linarith only [ord,ht],width,by omega⟩

/-- Padded components used by the terminal rotation at coupling logarithm `t`. -/
def terminalHulls (t : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) : Hulls L :=
  let w := LogSquaredSchedule.width ⌊t/2000000⌋₊
  FiniteOrderHull.paid w (w+max w 2) t o L ω

/-- Error, conservation, and locality estimates for one chosen physical frame.
The almost-sure clause records the cost of the hull at each individual site. -/
structure FrameBounds (P : DisorderLaw) (γ t ε κ K : ℝ) (o : ℤ) (L : ℕ)
    (U : Disorder → Frame L) : Prop where
  box : ∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
    opNorm (inEigenbasis (U ω) (boxHam γ ω o L)-D) ≤ (L:ℝ)*ε
  hullBound : ∀ᵐ ω ∂law P, ∀ (i : Fin L) (m : ℕ),
    (∀ I ∈ terminalHulls t o L ω, i ∈ I → I.card ≤ m) →
    opNorm (boxHam γ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam γ ω o L) ≤ 2*(2*(m:ℝ)+1)*ε
  conservation : ∀ i (M : ℝ), 0 < M → law P {ω | M*ε <
    opNorm (boxHam γ ω o L*lbit (U ω) i 2-lbit (U ω) i 2*boxHam γ ω o L)} ≤ ENNReal.ofReal (K/M)
  spatial : ∀ i (M : ℝ), 0 < M →
    law P {ω | ∃ a r, M < quasiWeight κ r * tail (U ω) i a r} ≤ ENNReal.ofReal (K/M)

  spinClose : ∀ i, law P {ω | Real.exp (-t/32) <
    opNorm (lbit (U ω) i 2-siteOp i (pauli 2))} ≤ ENNReal.ofReal (Real.exp (-t/32))

/-- One exceptional event at a site controls the motion of the dressed
spin simultaneously for every real evolution time. -/
theorem FrameBounds.evolution {P : DisorderLaw} {γ t ε κ K : ℝ} {o : ℤ} {L : ℕ}
    {U : Disorder → Frame L} (h : FrameBounds P γ t ε κ K o L U) (i : Fin L)
    (M : ℝ) (hM : 0 < M) :
    law P {ω | ∃ s : ℝ, |s| * (M*ε) <
      opNorm (evolve (boxHam γ ω o L) s (lbit (U ω) i 2) - lbit (U ω) i 2)} ≤ ENNReal.ofReal (K/M) := by
  apply le_trans _ (h.conservation i M hM)
  apply measure_mono
  rintro ω ⟨s,hit⟩
  change M*ε < opNorm _
  by_contra! small
  simp only [MFI.opNorm_eq] at hit small
  exact hit.not_ge ((norm_evolve_sub_le (boxHam_isHermitian γ ω o L) s _).trans
    (mul_le_mul_of_nonneg_left small (abs_nonneg s)))

/-- Every order through the explicit linear cutoff is witnessed by one
frame obeying both probability laws and the deterministic hull estimate. -/
theorem linear_frames :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ (P : DisorderLaw), ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ, |γ| = Real.exp (-t) →
      ∀ n : ℕ, 1 ≤ n → n ≤ lastOrder t → ∀ o L, ∃ U : Disorder → Frame L,
        FrameBounds P γ t (Real.exp (-(1/4)*t*n)) κ K o L U := by
  let C := 10*Real.exp (9/2)
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨κ,K,hκ,hK,tailLaw⟩ := terminal_repair_frame_law_for_frames 1 (2*Real.exp 2) zero_lt_one
    1 C zero_lt_one
  let K' := max K (max 4 (8*C))
  refine ⟨κ,K',hκ,hK.trans_le (le_max_left ..),?_⟩
  intro P
  filter_upwards [eventually_ge_atTop (4:ℝ), reaches_controlled, LogSquaredSchedule.eventually_hull P,
    LogSquaredSchedule.eventually_paid_density P] with t ht steps hull density
  have t0 : 0 ≤ t := by linarith
  intro γ size n first cap o L
  let N := ⌊t/2000000⌋₊
  let w := LogSquaredSchedule.width N
  obtain ⟨depth,large,positive⟩ := order_room t0 first cap
  let H := terminalHulls t o L
  let ε := Real.exp (-(1/4)*t*n)
  have budget := finish_budget t0 (show (n:ℝ) ≤ t by linarith only [depth,t0])
  have errWeight : 0 ≤ errorWeight n t := by unfold errorWeight μ; linarith only [depth,t0]
  have pick (ω : Disorder) : ∃ U V : Frame L, (∀ j, |transverse ω j| ≤ 1) →
      (∀ i s r, tail U i s r ≤ (2*Real.exp 2)*Real.exp (-(r:ℝ))) ∧ RepairLocal (H ω) V ∧
      (∃ D : Op L, D.IsDiag ∧ ‖inEigenbasis (V*U) (boxHam γ ω o L)-D‖ ≤ (L:ℝ)*ε) ∧
      (∀ i m, (∀ I ∈ H ω, i ∈ I → I.card ≤ m) →
        ‖boxHam γ ω o L*lbit (V*U) i 2-lbit (V*U) i 2*boxHam γ ω o L‖ ≤ 2*(2*(m:ℝ)+1)*ε) ∧
      ∀ i, (∀ I ∈ H ω, i ∉ I) → ‖lbit (V*U) i 2-siteOp i (pauli 2)‖ ≤ Real.exp (-t/32) := by
    by_cases amp : ∀ j, |transverse ω j| ≤ 1
    · obtain ⟨x,hx⟩ := steps n w depth large γ size o L ω amp
      obtain ⟨X,eq,_,bound⟩ := hx.localError
      obtain ⟨V,loc,⟨D,diag,err⟩,comm,fixed⟩ := FiniteOrder.settle_state_local x (errorPrice_nonneg n n t)
        (fun S Y supp => by rw [← eq]; exact FiniteOrder.interaction_commutator_bound (bound.weaken errWeight) supp)
      refine ⟨x.U,V,fun _ => ⟨transport_tail hx.trans,loc,
        ⟨D,diag,err.trans (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _))⟩,?_,?_⟩⟩
      · intro i m hm
        exact (comm i m hm).trans (mul_le_mul_of_nonneg_left (finish_local_budget n ht) (by positivity))
      · intro i clear
        have same : lbit (V*x.U) i 2 = lbit x.U i 2 := by
          calc
            _ = star (x.U : Op L) * lbit V i 2 * (x.U : Op L) := by simp [lbit,Matrix.mul_assoc]
            _ = _ := by rw [fixed i clear]; rfl
        rw [same]
        exact (hx.motion i).trans (perturbative_motion_price depth)
    · exact ⟨1,1,fun h => (amp h).elim⟩
  choose U V cert using pick
  have localControl : ∀ᵐ ω ∂law P, ∀ i m, (∀ I ∈ H ω, i ∈ I → I.card ≤ m) →
      opNorm (boxHam γ ω o L*lbit (V ω*U ω) i 2-lbit (V ω*U ω) i 2*boxHam γ ω o L) ≤
        2*(2*(m:ℝ)+1)*ε := (ae_transverse_bound P).mono fun ω amp => by
    simpa only [MFI.opNorm_eq] using (cert ω amp).2.2.2.1
  have hullLaw := FiniteOrderHull.law_paid P w (w+max w 2) t (hull N positive le_rfl) o (L:=L)
  refine ⟨fun ω => V ω*U ω,⟨?_,localControl,?_,?_,?_⟩⟩
  · filter_upwards [ae_transverse_bound P] with ω amp
    simpa only [MFI.opNorm_eq] using (cert ω amp).2.2.1
  · intro i M hM
    apply (conservation_law_of_hulls H cpos (Real.exp_pos _) hullLaw _ localControl i M hM).trans
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right ..) hM.le)
  · intro i M hM
    have sp := tailLaw (P:=P) U H V (by
      filter_upwards [ae_transverse_bound P] with ω amp j s r _
      simpa only [neg_one_mul,one_mul] using (cert ω amp).1 j s r)
      (by intro j m; simpa only [neg_one_mul,C,H,terminalHulls,w,N] using hullLaw j m)
      ((ae_transverse_bound P).mono fun ω amp => (cert ω amp).2.1) i M hM
    rw [Real.rpow_neg_one,← div_eq_mul_inv] at sp
    exact sp.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_left ..) hM.le))

  · intro i
    apply le_trans _ (density o L i)
    apply measure_mono_ae
    filter_upwards [ae_transverse_bound P] with ω amp hit
    by_contra absent
    have clear : ∀ I ∈ H ω, i ∉ I := fun I mem here => absent ⟨I,mem,here⟩
    exact hit.not_ge (by simpa only [MFI.opNorm_eq] using (cert ω amp).2.2.2.2 i clear)

/-- The hull-dependent estimate is almost sure simultaneously at all sites.
The same frame supplies the two probability laws and the extensive approximation. -/
theorem local_frames :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ P : DisorderLaw,
      ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ o L, ∃ U : Disorder → Frame L,
        FrameBounds P γ t (Real.exp (-t^2/2048000000)) κ K o L U := by
  obtain ⟨κ,K,hκ,hK,run⟩ := linear_frames
  refine ⟨κ,K,hκ,hK,fun P => ?_⟩
  filter_upwards [run P,lastOrder_linear,eventually_ge_atTop (512000000:ℝ)] with t ready lower warm
  intro γ size o L
  have pos : 1 ≤ lastOrder t := by
    have h : (1:ℝ) ≤ (lastOrder t:ℝ) := by linarith only [lower,warm]
    exact_mod_cast h
  obtain ⟨U,bounds⟩ := ready γ size (lastOrder t) pos le_rfl o L
  have cost : Real.exp (-(1/4)*t*(lastOrder t:ℝ)) ≤ Real.exp (-t^2/2048000000) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left lower (show 0 ≤ t by linarith only [warm])]
  refine ⟨U,⟨?_,?_,?_,bounds.spatial,bounds.spinClose⟩⟩
  · filter_upwards [bounds.box] with ω h
    obtain ⟨D,diag,err⟩ := h
    exact ⟨D,diag,err.trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))⟩
  · filter_upwards [bounds.hullBound] with ω h i m cover
    exact (h i m cover).trans (mul_le_mul_of_nonneg_left cost (by positivity))
  · intro i M hM
    apply le_trans _ (bounds.conservation i M hM)
    exact measure_mono fun ω hit => lt_of_le_of_lt (mul_le_mul_of_nonneg_left cost hM.le) hit

end ImbrieModel.Multiscale.LogSquaredSweep

namespace ImbrieModel

/-- Fable §24. One physical frame approximately conserves each dressed z-spin
with a probability law uniform in the volume, without limited level attraction. -/
theorem logSquaredLocalStatement (P : DisorderLaw) : LogSquaredLocalStatement P := by
  obtain ⟨κ,K,hκ,hK,run⟩ := Multiscale.LogSquaredSweep.local_frames
  obtain ⟨T,frames⟩ := eventually_atTop.mp (run P)
  refine ⟨1/2048000000,κ,K,max 1 T,by norm_num,hκ,hK,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro γ t ht size o L
  obtain ⟨U,bounds⟩ := frames t ((le_max_right ..).trans ht) γ size o L
  rw [show -(1/2048000000:ℝ)*t^2 = -t^2/2048000000 by ring]
  exact ⟨U,bounds.box,fun i M hM => ⟨bounds.conservation i M hM,bounds.spatial i M hM⟩⟩

end ImbrieModel
