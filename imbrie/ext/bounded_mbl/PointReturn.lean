import imbrie.ext.bounded_mbl.FinitePoleLaw
import imbrie.ext.bounded_mbl.ReturnFaces

/-! # Fixed-energy Schur entries of a complete one-sided channel -/

open MBL Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL

/-- The exact failure event can be tested through the determinant and adjugate. -/
theorem measurable_returnBelow {m n Ω : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (D : Ω → Matrix n n ℂ) (md : Measurable D) (V : Ω → Matrix m n ℂ) (mv : Measurable V) (x y : m) (t : ℝ) :
    MeasurableSet {ω | ReturnBelow (D ω) (V ω) x y t} := by
  have det : Measurable fun ω => (D ω).det :=
    (continuous_id.matrix_det (n := n) (R := ℂ)).measurable.comp md
  have adj : Measurable fun ω => (D ω).adjugate :=
    (continuous_id.matrix_adjugate (n := n) (R := ℂ)).measurable.comp md
  have mi : Measurable fun ω => (D ω)⁻¹ := by
    apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact det.inv.mul adj.eval_matrix
  have entry : Measurable fun ω => (V ω*(D ω)⁻¹*(V ω)ᴴ) x y := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun j _ => (Finset.measurable_sum _ fun i _ =>
      mv.eval_matrix.mul mi.eval_matrix).mul (by exact (continuous_star.measurable.comp mv.eval_matrix))
  have eq : {ω | ReturnBelow (D ω) (V ω) x y t} = {ω | (D ω).det ≠ 0} ∩
      {ω | ‖(V ω*(D ω)⁻¹*(V ω)ᴴ) x y‖ < t} := by
    ext ω
    constructor
    · rintro ⟨R,_,rd,small⟩
      exact ⟨(isUnit_det_of_left_inverse rd).ne_zero,by simpa only [Set.mem_ofPred_eq,inv_eq_left_inv rd] using small⟩
    · rintro ⟨nz,small⟩
      exact ⟨_,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nz),small⟩
  rw [eq]
  exact (measurableSet_eq_fun det measurable_const).compl.inter (measurableSet_lt entry.norm measurable_const)

/-- Sum of the absolute entries of the distinct energy projectors between
two channel coordinates, in a channel eigenbasis U with energies p. -/
def projectorCorrelator {n : Type*} [Fintype n] (p : n → ℝ) (U : Matrix n n ℂ) (l r : n) :=
  PoleLaw.residueMass p (fun j => U l j*star (U r j))

/-- Resolve the two bond probes in channel coordinates. Spatial information
enters only through the projector entries connecting their supports. -/
theorem probe_residueMass_le {m n : Type*} [Fintype n] (p : n → ℝ) (U : Matrix n n ℂ)
    (B : Matrix m n ℂ) (x y : m) :
    PoleLaw.residueMass p (fun j => (B*U) x j*star ((B*U) y j)) ≤
      ∑ l, ∑ r, (‖B x l‖*‖B y r‖)*projectorCorrelator p U l r := by
  classical
  let A := Finset.univ.image p
  let F (u : ℝ) := Finset.univ.filter (fun j => p j=u)
  let P (u : ℝ) (l r : n) := ∑ j ∈ F u,U l j*star (U r j)
  have decomp (u : ℝ) :
      ∑ j ∈ F u,(B*U) x j*star ((B*U) y j) =
        ∑ l,∑ r,(B x l*star (B y r))*P u l r := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [P,Matrix.mul_apply,star_sum,star_mul',Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro j _
    ring
  have step u : ‖∑ j ∈ F u,(B*U) x j*star ((B*U) y j)‖ ≤
      ∑ l,∑ r,(‖B x l‖*‖B y r‖)*‖P u l r‖ := by
    rw [decomp]
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
    intro l _
    simpa only [norm_mul,norm_star] using norm_sum_le Finset.univ (fun r => (B x l*star (B y r))*P u l r)
  apply (Finset.sum_le_sum (s := A) (fun u _ => step u)).trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  exact (Finset.mul_sum ..).symm

/-- A fixed-energy return pays for the total variation of its two-probe spectral
measure. Opposite residues at a repeated pole cancel before taking norms. -/
theorem channel_point_line_residues {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i∈S) (s : Config L) (T : Finset (Config L))
    {a k : ℝ} (sgn : |a|=1) (hk : |k|=1) (side : ∀ u : T, 2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : ℝ) (ω : Disorder) (V : Matrix m T ℂ) (x y : m) {t : ℝ} (ht : 0<t) :
    let line (v : ℝ) := shiftFields (regionFields o S) (k*(v+1)) ω
    let X := V*diagonal (fun j : T => (chargeScale S s T a j:ℂ))*(channelBasis J Δ o S i s T a z ω : Matrix T T ℂ)
    let p := fun j => channelPole J Δ o S i s T a z j ω
    PoleLaw.halfVolume {v | ¬ ReturnBelow (chargeChannel J Δ o S i s T z (line v)) V x y t} ≤
      ENNReal.ofReal (8*PoleLaw.residueMass p (fun j => X x j*star (X y j))/t) := by
  classical
  dsimp only
  let line (v : ℝ) := shiftFields (regionFields o S) (k*(v+1)) ω
  let U := channelBasis J Δ o S i s T a z ω
  let W := diagonal (fun j : T => (chargeScale S s T a j:ℂ))
  let X := V*W*(U:Matrix T T ℂ)
  let p (j : T) := channelPole J Δ o S i s T a z j ω
  let w (j : T) := X x j * star (X y j)
  have aff := PoleLaw.halfVolume_affine_residues p w (show |a*k|=1 by rw [abs_mul,sgn,hk,mul_one]) ht
  apply le_trans (measure_mono _) aff
  intro v fail
  by_contra! good
  change ¬ ((∃ j, p j+(a*k)*(v+1)=0) ∨ t ≤ ‖∑ j,w j/((p j+(a*k)*(v+1):ℝ):ℂ)‖) at good
  push Not at good
  obtain ⟨nz,small⟩ := good
  let e (j : T) := p j+(a*k)*(v+1)
  have poles j : channelPole J Δ o S i s T a z j (line v)=e j := by
    rw [show line v=_ from rfl,channelPole_shift J Δ o S i hi]
    dsimp only [p,e]; ring
  let ds := insert (1:ℝ) (Finset.univ.image (fun j => |e j|))
  have ne : ds.Nonempty := Finset.insert_nonempty ..
  let g := ds.min' ne
  have hg : 0 < g := by
    rcases Finset.mem_insert.mp (ds.min'_mem ne) with eq|mem
    · change 0 < ds.min' ne
      rw [eq]; norm_num
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mem
      exact (abs_pos.mpr (nz j)).trans_eq eq
  have gap j : g ≤ |channelPole J Δ o S i s T a z j (line v)| := by
    rw [poles]
    exact ds.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have sign : a^2=1 := by rw [← sq_abs,sgn]; norm_num
  obtain ⟨dr,rd,_⟩ := channelGreen_inverse J Δ o S i hi s T sign side z (line v) hg gap
  apply fail
  refine ⟨_,dr,rd,?_⟩
  have same : channelBasis J Δ o S i s T a z (line v)=U := by simp only [line,U,channelBasis,center_shift S o i hi]
  have ww : Wᴴ = W := by simp [W,diagonal_conjTranspose]
  have decomp : V*channelGreen J Δ o S i s T a z (line v)*Vᴴ =
      X*diagonal (fun j => ((e j:ℂ)⁻¹))*Xᴴ := by
    simp only [X,conjTranspose_mul,star_eq_conjTranspose,ww,channelGreen,same,poles,Matrix.mul_assoc]
    rfl
  rw [decomp,Matrix.mul_apply]
  convert small using 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_diagonal,conjTranspose_apply,div_eq_mul_inv,w,e]
  ring

/-- On either orientation of a field-shift line, signed poles give a fixed-energy
entry bound independent of the number of states in the one-sided channel. -/
theorem channel_point_line_volume {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i∈S) (s : Config L) (T : Finset (Config L))
    {a k : ℝ} (sgn : |a|=1) (hk : |k|=1) (side : ∀ u : T, 2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : ℝ) (ω : Disorder) (V : Matrix m T ℂ) (x y : m) {b : ℝ}
    (bd : ∀ r,r=x ∨ r=y → ∑ j,‖V r j‖^2 ≤ b) {t : ℝ} (ht : 0<t) :
    let line (v : ℝ) := shiftFields (regionFields o S) (k*(v+1)) ω
    PoleLaw.halfVolume {v | ¬ ReturnBelow (chargeChannel J Δ o S i s T z (line v)) V x y t} ≤
      ENNReal.ofReal (4*b/t) := by
  classical
  intro line
  let U := channelBasis J Δ o S i s T a z ω
  let W := diagonal (fun j : T => (chargeScale S s T a j:ℂ))
  let X := V*W*(U:Matrix T T ℂ)
  let p (j : T) := channelPole J Δ o S i s T a z j ω
  let w (j : T) := X x j * star (X y j)
  have mass : ∑ j, ‖w j‖ ≤ b/2 := by
    calc
      _ ≤ ∑ j,(‖X x j‖^2+‖X y j‖^2)/2 := by
        apply Finset.sum_le_sum
        intro j _
        simp only [w,norm_mul,norm_star]
        nlinarith only [sq_nonneg (‖X x j‖-‖X y j‖)]
      _ ≤ _ := by
        rw [← Finset.sum_div,Finset.sum_add_distrib]
        have rx : ∑ j,‖X x j‖^2 ≤ b/2 := charge_scaled_row S s T side V U x (bd x (Or.inl rfl))
        have ry : ∑ j,‖X y j‖^2 ≤ b/2 := charge_scaled_row S s T side V U y (bd y (Or.inr rfl))
        linarith
  have ref := channel_point_line_residues J Δ o S i hi s T sgn hk side z ω V x y ht
  apply ref.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ ht.le))
  change 8*PoleLaw.residueMass p w ≤ 4*b
  linarith only [(PoleLaw.residueMass_le p w).trans mass]

theorem channel_point_line {L : ℕ} {m : Type*} (J Δ : ℝ) (o : ℕ)
    (S : Finset (Fin L)) (i : Fin L) (hi : i∈S) (s : Config L) (T : Finset (Config L))
    {a k : ℝ} (sgn : |a|=1) (hk : |k|=1) (side : ∀ u : T, 2 ≤ a*(blockCharge S u.val-blockCharge S s))
    (z : ℝ) (ω : Disorder) (V : Matrix m T ℂ) (x y : m) {b : ℝ}
    (bd : ∀ r,r=x ∨ r=y → ∑ j,‖V r j‖^2 ≤ b) {t : ℝ} (ht : 0<t) :
    let line (v : ℝ) := shiftFields (regionFields o S) (k*(v+1)) ω
    WeakLink.unif {v | ¬ ReturnBelow (chargeChannel J Δ o S i s T z (line v)) V x y t} ≤
      ENNReal.ofReal (4*b/t) := by
  apply (PoleLaw.unif_le_halfVolume _).trans
  exact channel_point_line_volume J Δ o S i hi s T sgn hk side z ω V x y bd ht

end BoundedMBL
