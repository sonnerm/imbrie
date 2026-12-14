import imbrie.ext.bounded_mbl.ExteriorScale
import imbrie.ext.common.Twirl

/-! # Finite-volume stopping and exact repair of a common spin frame -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Dephase in the computational Z basis at the sites of S. -/
def dephase (S : Finset (Fin L)) (H : Op L) : Op L :=
  Matrix.of fun a b => if ∀ i ∈ S, a i=b i then H a b else 0

private theorem avg_entry (H : Op L) (i : Fin L) (a b : Config L) :
    Anderson.avg (siteOp i (pauli 2)) H a b = if a i=b i then H a b else 0 := by
  simp only [Anderson.avg,Anderson.siteOp_pauli_two,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    mul_diagonal,diagonal_mul,Anderson.zsign]
  have bits (k : Fin 2) : k=0 ∨ k=1 := by decide +revert
  rcases bits (a i) with ha|ha <;> rcases bits (b i) with hb|hb <;> simp [ha,hb] <;> ring

theorem dephase_insert (S : Finset (Fin L)) (i : Fin L) (H : Op L) :
    dephase (insert i S) H = Anderson.avg (siteOp i (pauli 2)) (dephase S H) := by
  ext a b
  rw [avg_entry]
  by_cases h : a i=b i <;> simp [dephase,h]

/-- Summing the dressed-Z commutator norms controls the operator norm of the
entire off-diagonal part. The factor is independent of the Hilbert dimension. -/
theorem offdiag_le_spin_defect (H : Op L) :
    ‖H - diagonal H.diag‖ ≤
      ∑ i : Fin L, (1/2 : ℝ)*‖H * siteOp i (pauli 2) - siteOp i (pauli 2) * H‖ := by
  have partialBound (S : Finset (Fin L)) :
      ‖H - dephase S H‖ ≤ ∑ i ∈ S, (1/2 : ℝ)*‖H * siteOp i (pauli 2) - siteOp i (pauli 2) * H‖ := by
    induction S using Finset.induction_on with
    | empty =>
      have eq : dephase ∅ H=H := by ext; simp [dephase]
      simp [eq]
    | insert i S hi ih =>
      let Z := siteOp i (pauli 2)
      have hz : Z*Z=1 := by rw [show Z=siteOp i (pauli 2) from rfl,MFI.siteOp_mul_siteOp,MFI.pauli_two_sq,MFI.siteOp_one]
      rw [dephase_insert,Finset.sum_insert hi]
      exact (norm_sub_le_norm_sub_add_norm_sub H (Anderson.avg Z H) _).trans
        (add_le_add (Anderson.norm_sub_avg_le Z H (MFI.norm_siteOp_pauli_two_le i) hz)
          (by rw [← Anderson.avg_sub]; exact (Anderson.norm_avg_le Z _ (MFI.norm_siteOp_pauli_two_le i)).trans ih))
  have full : dephase Finset.univ H = diagonal H.diag := by
    ext a b
    by_cases eq : a=b
    · subst b; simp [dephase,Matrix.diag]
    · have miss : ¬∀ i, a i=b i := fun h => eq (funext h)
      simp [dephase,miss,diagonal_apply_ne _ eq]
  simpa only [full] using partialBound Finset.univ

/-- Sum of the errors in the conservation equations, for a single common
frame. -/
def spinDefect (H : Op L) (U : unitaryGroup (Config L) ℂ) :=
  ∑ i : Fin L, ‖H*lbit U i 2 - lbit U i 2*H‖

theorem frame_residual_le_spinDefect (H : Op L) (U : unitaryGroup (Config L) ℂ) :
    ‖inEigenbasis U H - diagonal (inEigenbasis U H).diag‖ ≤ spinDefect H U / 2 := by
  refine (offdiag_le_spin_defect _).trans_eq ?_
  dsimp only [spinDefect]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have fixed : inEigenbasis U (lbit U i 2)=siteOp i (pauli 2) :=
    (Unitary.conjStarAlgAut ℂ (Op L) U).apply_symm_apply _
  rw [← norm_inEigenbasis U (H*lbit U i 2-lbit U i 2*H),inEigenbasis_sub,inEigenbasis_mul,inEigenbasis_mul,fixed]
  ring

/-- The physical gap repairs all spins in the same frame. The displacement
from that frame is at most four times the total defect divided by the gap. -/
theorem BoxSep.repair_spinDefect {J Δ g : ℝ} {ω : Disorder} {o : ℕ}
    (gap : BoxSep J Δ ω o L g) (hg : 0<g) (U : unitaryGroup (Config L) ℂ)
    (small : 2*spinDefect (boxHam J Δ ω o L) U ≤ g) :
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (boxHam J Δ ω o L)).IsDiag ∧
      ‖(V:Op L)-(U:Op L)‖ ≤ 4*spinDefect (boxHam J Δ ω o L) U/g := by
  let H := boxHam J Δ ω o L
  let e (k : Config L) := ((inEigenbasis U H) k k).re
  have diag : diagonal (fun k => (e k:ℂ)) = diagonal (inEigenbasis U H).diag :=
    congrArg diagonal (funext fun k => (isHermitian_inEigenbasis (U := U) (boxHam_isHermitian ..)).coe_re_apply_self k)
  have residual := frame_residual_le_spinDefect H U
  rw [← diag] at residual
  obtain ⟨V,hd,near⟩ := gap.correct_basis_uniform hg (η := spinDefect H U/2) (by dsimp [H]; linarith) U e residual
  exact ⟨V,hd,near.trans_eq (by ring)⟩

/-- Enough total commutator accuracy for a box of length L. The first factor
pays for its physical level spacing and the exponential pays for the Pauli
tail at the largest relevant radius. -/
def stoppingDefect (ν C c β : ℝ) (L : ℕ) : ℝ :=
  historyGap ν C L / 2 * Real.exp (-c*(L:ℝ)^β)

/-- One approximate common frame at the stated finite accuracy suffices on a
passing box. A failed parent already belongs to the exterior hull at every
radius where its tails can be nonzero. -/
theorem exact_basis_at_stopping_scale {J Δ ν C κ A c β : ℝ}
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (L : ℕ) (ω : Disorder)
    (stop : BoxSep J Δ ω 0 L (historyGap ν C L) →
      ∃ W : unitaryGroup (Config L) ℂ, DecayOutsideGapHulls J Δ ν C κ A c ω W β ∧
        spinDefect (hamiltonian J Δ L ω) W ≤ stoppingDefect ν C c β L) :
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (hamiltonian J Δ L ω)).IsDiag ∧
      DecayOutsideGapHulls J Δ ν C κ (A+8) c ω V β := by
  let g := historyGap ν C L
  have hg : 0<g := by dsimp [g,historyGap]; positivity
  by_cases sep : BoxSep J Δ ω 0 L g
  · obtain ⟨W,loc,defect⟩ := stop sep
    rw [hamiltonian_eq_boxHam] at defect
    let H := boxHam J Δ ω 0 L
    let damp (r : ℕ) := Real.exp (-c*(r:ℝ)^β)
    change spinDefect H W ≤ g/2 * damp L at defect
    have leOne : damp L ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hc) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
    have small : 2*spinDefect H W ≤ g := by
      have := mul_le_mul_of_nonneg_left leOne (by positivity : 0≤g/2)
      linarith
    obtain ⟨V,hd,near⟩ := sep.repair_spinDefect hg W small
    refine ⟨V,by rwa [hamiltonian_eq_boxHam],?_⟩
    intro i a r exterior
    by_cases long : L ≤ r
    · rw [MBL.tail_eq_zero _ _ _ long]; positivity
    have mono : damp L ≤ damp r := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow (Nat.cast_nonneg r) (by exact_mod_cast (Nat.le_of_not_ge long)) hβ)
      (neg_nonpos.mpr hc))
    have bound : ‖(V:Op L)-(W:Op L)‖ ≤ 2*damp L := by
      apply near.trans ((div_le_iff₀ hg).mpr ?_)
      linarith only [defect]
    have tails := WeakLink.tail_le_tail_add V W i a r
    have localTail := loc i a r exterior
    change tail W i a r ≤ A*damp r at localTail
    change tail V i a r ≤ (A+8)*damp r
    linarith only [tails,localTail,bound,mono]
  · let hh := boxHam_isHermitian J Δ ω 0 L
    refine ⟨star hh.eigenvectorUnitary,?_,?_⟩
    · have e := hh.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at e
      rw [hamiltonian_eq_boxHam,inEigenbasis,Unitary.coe_star,star_star,e]
      exact isDiag_diagonal _
    · intro i a r exterior
      have long : L ≤ r := by
        by_contra! short
        apply exterior
        apply BondHistory.largeHull_subset_collaredHull
        simpa only [Nat.zero_add] using mem_largeHull_of_not_boxSep (δ := historyGap ν C) hκ sep i short.le
      rw [MBL.tail_eq_zero _ _ _ long]; positivity

/-- Under LLA only one precision per volume must be reached, and only on
passing whole boxes. The same exterior constants and hopping apply to every
volume and all spin configurations. -/
theorem LLA.pliom_of_stopping_scale {J Δ ν C κ A c β : ℝ} (lla : LLA J Δ ν C)
    (hν : 0<ν) (hκ : 0≤κ) (hκ1 : κ≤1) (hA : 0≤A) (hc : 0<c)
    (hβ : 0<β) (hcap : β≤collarExponent κ)
    (stop : ∀ L, ∀ᵐ ω ∂law, BoxSep J Δ ω 0 L (historyGap ν C L) →
      ∃ W : unitaryGroup (Config L) ℂ, DecayOutsideGapHulls J Δ ν C κ A c ω W β ∧
        spinDefect (hamiltonian J Δ L ω) W ≤ stoppingDefect ν C c β L) :
    IsPLIOMLocalized law (hamiltonian J Δ) β := by
  classical
  let Good (L : ℕ) (ω : Disorder) (V : unitaryGroup (Config L) ℂ) :=
    (inEigenbasis V (hamiltonian J Δ L ω)).IsDiag ∧ DecayOutsideGapHulls J Δ ν C κ (A+8) c ω V β
  let V (L : ℕ) (ω : Disorder) : unitaryGroup (Config L) ℂ :=
    if h : ∃ U, Good L ω U then h.choose else 1
  have good (L : ℕ) : ∀ᵐ ω ∂law, Good L ω (V L ω) := by
    filter_upwards [stop L] with ω h
    have existsV : ∃ U, Good L ω U := exact_basis_at_stopping_scale hκ hA hc.le hβ.le L ω h
    simpa only [V,dite_eq_left existsV] using existsV.choose_spec
  apply lla.pliom_of_exterior_exponent hν hκ hκ1 (by positivity : 0≤A+8) hc hβ hcap V
  · exact fun L => (good L).mono fun ω h i => Anderson.commute_lbit_of_diagonal (V L ω) _ h.1 i
  · exact fun L => (good L).mono fun _ h => h.2

/-- A per-site rate whose L-th power pays for the volume sum, the physical
gap, and the exterior tail through radius L. -/
def stoppingRate (ν C c : ℝ) : ℝ := historyGap ν C 1 * Real.exp (-c) / 4

theorem stoppingDefect_of_site_errors {ν C c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β)
    (hβ1 : β ≤ 1) (H : Op L) (W : unitaryGroup (Config L) ℂ)
    (errors : ∀ i, ‖H*lbit W i 2 - lbit W i 2*H‖ ≤ stoppingRate ν C c ^ L) :
    spinDefect H W ≤ stoppingDefect ν C c β L := by
  have gapPower : historyGap ν C 1 ^ L = historyGap ν C L := by
    unfold historyGap
    rw [pow_one, ← Real.rpow_mul_natCast (by positivity), mul_comm (1/ν),
      Real.rpow_natCast_mul (by positivity)]
  have count (n : ℕ) : 2*(n:ℝ) ≤ (4:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [one_le_pow₀ (by norm_num : 1 ≤ (4:ℝ)) (n := n)]
  have stretch : (L:ℝ)^β ≤ L := by
    cases L with
    | zero => simp [Real.zero_rpow hβ.ne']
    | succ n => exact Real.rpow_le_self_of_one_le (by exact_mod_cast Nat.succ_pos n) hβ1
  have decay : Real.exp (-c)^L ≤ Real.exp (-c*(L:ℝ)^β) := by
    rw [← Real.exp_nat_mul, mul_comm (L:ℝ)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left stretch (neg_nonpos.mpr hc))
  calc
    spinDefect H W ≤ ∑ _i : Fin L, stoppingRate ν C c ^ L :=
      Finset.sum_le_sum fun i _ => errors i
    _ = ((L:ℝ)/4^L) * historyGap ν C L * Real.exp (-c)^L := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        stoppingRate, div_pow, mul_pow, gapPower]
      ring
    _ ≤ (1/2) * historyGap ν C L * Real.exp (-c*(L:ℝ)^β) := by
      have fraction : (L:ℝ)/4^L ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith [count L])
      have gapNN : 0 ≤ historyGap ν C L := by unfold historyGap; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_right fraction gapNN) decay
        (by positivity) (by positivity)
    _ = stoppingDefect ν C c β L := by unfold stoppingDefect; ring

/-- Full-chain square-root exponential locality and an order-L site error
on passing boxes suffice on any volume-independent hopping interval. -/
theorem pStatement_of_linear_order_frames
    (boxes : ∀ Δ ν C : ℝ, 0 < ν → ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, |J| ≤ J₀ →
      LLA J Δ ν C → ∃ κ A c : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ 0 ≤ A ∧ 0 < c ∧
        ∀ L, ∀ᵐ ω ∂law, BoxSep J Δ ω 0 L (historyGap ν C L) →
          ∃ W : unitaryGroup (Config L) ℂ, DecayOutsideGapHulls J Δ ν C κ A c ω W (1/2) ∧
            ∀ i, ‖hamiltonian J Δ L ω*lbit W i 2 - lbit W i 2*hamiltonian J Δ L ω‖ ≤
              stoppingRate ν C c ^ L) : PStatement := by
  intro Δ ν C hν
  obtain ⟨J₀,hJ₀,hbox⟩ := boxes Δ ν C hν
  refine ⟨J₀,hJ₀,?_⟩
  intro J hJ lla
  obtain ⟨κ,A,c,hκ,hκ1,hA,hc,frames⟩ := hbox J hJ lla
  refine ⟨1/2,lla.pliom_of_stopping_scale hν hκ hκ1 hA hc (by norm_num) ?_ ?_⟩
  · apply (le_div_iff₀ (Real.log_pos (by linarith : 1 < 2+κ))).mpr
    have h := Real.log_le_log (by linarith : 0 < 2+κ) (show 2+κ ≤ (2:ℝ)^2 by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  · intro L
    filter_upwards [frames L] with ω h sep
    obtain ⟨W,loc,errors⟩ := h sep
    exact ⟨W,loc,stoppingDefect_of_site_errors hc.le (by norm_num) (by norm_num) _ W errors⟩

end BoundedMBL
