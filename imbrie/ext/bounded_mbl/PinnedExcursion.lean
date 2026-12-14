import imbrie.ext.bounded_mbl.PieceReturn
import imbrie.ext.bounded_mbl.MovingReturn
import imbrie.ext.bounded_mbl.ExactCutRepair
import imbrie.ext.bounded_mbl.InteriorCut

/-! # Return through the opposite pinned-spin sector at a restored level -/
open MBL Matrix MeasureTheory MBL.Imbrie
open scoped ENNReal
noncomputable section
namespace BoundedMBL.FrozenExterior
variable {L : ℕ}

private theorem pinned_shift (i : Fin L) (c : Config L) (J Δ : ℝ) (ω : Disorder) (o : ℕ) (v : ℝ) :
    let embed := pieces (Finset.Iio i) (Finset.Ioi i) c
    (boxHam J Δ (shiftFields (regionFields o {i}) v ω) o L).submatrix embed embed =
      (boxHam J Δ ω o L).submatrix embed embed + ((v*blockCharge {i} c:ℝ):ℂ) • 1 := by
  intro embed
  rw [boxHam_shiftFields]
  ext s t
  simp only [submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_apply]
  by_cases eq : s=t
  · subst t; simp [blockCharge,embed,pieces_pin_value]
  · have ne : embed s≠embed t := (pieces_pin_injective i c).ne eq
    simp [eq,diagonal_apply_ne _ ne]

/-- The child frames depend only on the base sample. The source row of the
full Hamiltonian may vary with the field. On its matched samples the exact
opposite-sector Green entry is bounded using both child correlators. -/
theorem matched_pinned_excursion {m : Type*} (i : Fin L) (c s : Config L) (opposite : c i ≠ s i)
    (a₀ : Inner (Finset.Iio i)) (b₀ : Inner (Finset.Ioi i)) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    let A := Finset.Iio i
    let B := Finset.Ioi i
    let H := boxHam J Δ ω o L
    let embed := pieces A B c
    let left := centered A (fill B c b₀) a₀ H
    let right := H.submatrix (fun w => embed (a₀,w)) (fun w => embed (a₀,w))
    ∃ (U : unitaryGroup (Inner A) ℂ) (V : unitaryGroup (Inner B) ℂ) (p : Inner A → ℝ) (q : Inner B → ℝ),
      (∀ k,left *ᵥ U.val.col k=(p k:ℂ) • U.val.col k) ∧
      (∀ k,right *ᵥ V.val.col k=(q k:ℂ) • V.val.col k) ∧
      ∀ (T : Matrix m (Inner A × Inner B) ℂ) (a b : m) (G : Set ℝ) (W : ℝ → unitaryGroup (Config L) ℂ)
        (P : unitaryGroup (Config L) ℂ) (r : Config L) (t : ℝ), 0<t →
        let Hx x := boxHam J Δ (shiftFields (regionFields o {i}) x ω) o L
        let D x := inEigenbasis (W x) (Hx x)
        (∀ x∈G, (D x).IsDiag) →
        (∀ x∈G, 3/4 ≤ ‖((W x:Op L)*star (P:Op L)) s r‖^2) →
        (∀ x∈G, labelChargeMoment {i} (W x) s ≤ 1/16) →
        let M x := (Hx x).submatrix embed embed-(D x s s) • 1
        WeakLink.unif {x | x∈G ∧ ((M x).det=0 ∨ t ≤ ‖(T*(M x)⁻¹*Tᴴ) a b‖)} ≤ ENNReal.ofReal
          (8*probeCost p q U.val V.val T a b/t) := by
  classical
  intro A B H embed left right
  obtain ⟨U,V,p,q,hl,hr,volume⟩ := pieces_inverse_volume (m := m) (separated_at_site i) c a₀ b₀ J Δ ω o
  refine ⟨U,V,p,q,hl,hr,?_⟩
  intro T a b G W P r t ht Hx D diag overlap moment M
  let qs := blockCharge {i} s
  let qc := blockCharge {i} c
  let d := qc-qs
  have hd : |d|=2 := by
    simp only [d,qc,qs,blockCharge,Finset.sum_singleton]
    generalize c i=u at opposite ⊢
    generalize s i=v at opposite ⊢
    fin_cases u <;> fin_cases v <;> norm_num [Anderson.zsign] at *
  have nz : d≠0 := abs_pos.mp (by rw [hd]; norm_num)
  let E x := (D x s s).re
  let err x := E x-x*qs
  let f x := x-err x/d
  have sec (x) (hx : x∈G) (y) (hy : y∈G) : |x-y| ≤ 2*|f x-f y| := by
    let line z := shiftFields (regionFields o {i}) z ω
    have shift : shiftFields (regionFields o {i}) (x-y) (line y)=line x := by
      funext n; by_cases mem : n∈regionFields o {i} <;> simp [line,shiftFields,mem]
    have bound := label_charge_secant J Δ o {i} (line y) (x-y) (W x) (W y) P s r
      (by rw [shift]; exact diag x hx) (diag y hy) (overlap x hx) (overlap y hy) (moment x hx)
    dsimp only at bound
    rw [shift] at bound
    let z := D x s s-D y s s-((x-y:ℝ):ℂ)*(qs:ℂ)
    have re : err x-err y=z.re := by dsimp only [err,E,z]; simp only [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re]; ring
    have drift : |err x-err y| ≤ |x-y|/2 := re ▸ (Complex.abs_re_le_norm z).trans bound
    have small : |(err x-err y)/d| ≤ |x-y|/2 := by rw [abs_div,hd]; linarith [abs_nonneg (x-y)]
    have dec : x-y=(f x-f y)+(err x-err y)/d := by dsimp only [f]; ring
    have tr := abs_add_le (f x-f y) ((err x-err y)/d)
    rw [← dec] at tr
    linarith
  let N z := H.submatrix embed embed+((d*z:ℝ):ℂ) • 1
  let bad := {z | (N z).det=0 ∨ t ≤ ‖(T*(N z)⁻¹*Tᴴ) a b‖}
  have same (x : ℝ) : M x=N (f x) := by
    have realD : (E x:ℂ)=D x s s := (LightCone.isHermitian_inEigenbasis (boxHam_isHermitian ..)).coe_re_apply_self s
    have scalar : d*f x=x*qc-E x := by dsimp only [f,err]; field_simp [nz]; dsimp only [d]; ring
    dsimp only [M,N,Hx,H,embed,A,B]
    rw [pinned_shift,scalar,← realD,Complex.ofReal_sub,sub_smul]
    abel
  change WeakLink.unif {x | x∈G ∧ ((M x).det=0 ∨ t ≤ ‖(T*(M x)⁻¹*Tᴴ) a b‖)} ≤ _
  have ev : {x | x∈G ∧ ((M x).det=0 ∨ t ≤ ‖(T*(M x)⁻¹*Tᴴ) a b‖)}=G ∩ f ⁻¹' bad := by
    ext x; simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_preimage,bad,same]
  rw [ev]
  let C := probeCost p q U.val V.val T a b
  have fixed : PoleLaw.halfVolume bad ≤ ENNReal.ofReal (8*C/t/2) := by
    simpa only [zero_add,hd] using volume T a b 0 d t nz ht
  apply (unif_pullback_on G bad f sec).trans ((mul_le_mul_right fixed 2).trans_eq ?_)
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  dsimp only [C]
  ring

/-- Actual hopping probe into a fixed pin sector. The same matrix applies
at every field value and every interaction strength. -/
def pinProbe (i : Fin L) (c : Config L) (J : ℝ) :=
  (pinHopping J i).submatrix id (pieces (Finset.Iio i) (Finset.Ioi i) c)

theorem pinProbe_row (i : Fin L) (c s : Config L) (J : ℝ) :
    ∑ l,‖pinProbe i c J s l‖ ≤ 4*|J| := by
  classical
  let embed := pieces (Finset.Iio i) (Finset.Ioi i) c
  let f k := ‖pinHopping J i s k‖
  change ∑ l,f (embed l) ≤ _
  rw [← Finset.sum_image (f := f) (g := embed) (s := Finset.univ) (pieces_pin_injective i c).injOn]
  apply (Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans
  change SectorRepair.row (pinHopping J i) s ≤ _
  unfold pinHopping
  split_ifs
  · rw [zero_add]; linarith only [row_cut_hopping J i s,abs_nonneg J]
  · let j : Fin L := ⟨i.val-1,by have := i.isLt; omega⟩
    calc
      _ ≤ ∑ k,(‖cutBond J 0 j s k‖+‖cutBond J 0 i s k‖) :=
        Finset.sum_le_sum fun _ _ => norm_add_le ..
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (row_cut_hopping J j s) (row_cut_hopping J i s) |>.trans_eq (by ring)

/-- A bound on child projector products is needed only between the
nonzero hopping endpoints of the two bare source rows. -/
theorem pinProbe_cost (i : Fin L) (c s s' : Config L) (J : ℝ)
    (p : Inner (Finset.Iio i) → ℝ) (q : Inner (Finset.Ioi i) → ℝ)
    (U : Matrix (Inner (Finset.Iio i)) (Inner (Finset.Iio i)) ℂ)
    (V : Matrix (Inner (Finset.Ioi i)) (Inner (Finset.Ioi i)) ℂ)
    (γ : ℝ) (nn : 0≤γ)
    (bounds : ∀ l r,pinProbe i c J s l≠0 → pinProbe i c J s' r≠0 →
      projectorCorrelator p U l.1 r.1*projectorCorrelator q V l.2 r.2 ≤ γ) :
    probeCost p q U V (pinProbe i c J) s s' ≤ 16*J^2*γ := by
  classical
  let T := pinProbe i c J
  calc
    _ ≤ ∑ l,∑ r,(‖T s l‖*‖T s' r‖)*γ := by
      apply Finset.sum_le_sum; intro l _
      apply Finset.sum_le_sum; intro r _
      change (‖T s l‖*‖T s' r‖)*_ ≤ (‖T s l‖*‖T s' r‖)*γ
      by_cases zl : T s l=0
      · simp [zl]
      by_cases zr : T s' r=0
      · simp [zr]
      exact mul_le_mul_of_nonneg_left (bounds l r zl zr) (by positivity)
    _ = ((∑ l,‖T s l‖)*(∑ r,‖T s' r‖))*γ := by simp only [← Finset.sum_mul,← Finset.mul_sum]
    _ ≤ ((4*|J|)*(4*|J|))*γ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pinProbe_row i c s J) (pinProbe_row i c s' J) (by positivity) (by positivity)) nn
    _ = _ := by rw [show 4 * |J| * (4 * |J|) = 16 * |J|^2 by ring,sq_abs]

end BoundedMBL.FrozenExterior
