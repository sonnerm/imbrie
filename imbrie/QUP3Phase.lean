import imbrie.QPDFull
import imbrie.QPGaugeAlg
import imbrie.QUGaugeBorel

/-! # QUP3Phase · the family's diagonaliser `D_full` is covariant under diagonal phases at EVERY spectrum

Round of 2026-12-07 21:00, row `QUP3`. Log: `QU_P3_log.md`, finding F1′.

Finding F1 of `QU_O2A_log.md` says that a ring birth absorbing a tested birth and DEGENERATE at `y` breaks the
phase gauge: "in the gauge run `B'` is rotated by `D_full(Φ K Φ*)`, a diagonaliser of `Φ K Φ*` that is not
`Ψ D_full(K) Φ*`" (citing `QP_GAUGE` F1, which compares two DIFFERENT canonical rules at one matrix). For the
family's rule `D_full` and a DIAGONAL phase `Φ` this is not so:

* the cluster projector is a polynomial in the matrix, so `P_a(ΦAΦ*) = Φ P_a(A) Φ*` (`projF_cj`);
* column `k` of `Φ P Φ*` is `conj(φ_{j_k}) · Φ (column k of P)` (`fcol_cj`);
* Gram–Schmidt commutes with a linear isometry and with unit rescalings of its inputs
  (`gramSchmidt_scale`), so the Gram–Schmidt vectors are `c_k Φ u_k` (`gsv_cj`, `gsn_cj`);
* the pick reads only zero patterns and eigenvalue clusters, which do not change (`pick_cj`);

hence **`UFm_cj_phase`**: `UFm(Φ A Φ*) = C · UFm(A) · Φ*` with `C` a diagonal phase, for EVERY matrix `A`
(degenerate Hermitian included; non-Hermitian: both sides are the fallback), and at a birth
**`rotF_cj_phase`**: `rotF Q (Φ H Φ*) = q · rotF Q H · Φ*` with `q` a diagonal phase, for every birth matrix `H`.
So an in-run birth of the gauge run (ring birth, rule `D_full`) is phase-covariant without any condition on its
spectrum; only the aligned provider (tested births) needs simple slices (`QUO2bSlice.rotAc_gauge`), and those
births are tested by `Dr''`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Matrix Finset InnerProductSpace

namespace QUP3

open QPDFull QPGauge
open QUGaugeBorel (eig eig_of fac lab)

/-! ## 1. Gram–Schmidt under an isometry and unit rescalings -/

section GS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ}

/-- **Gram–Schmidt commutes with a linear isometry and with unit rescalings of its inputs.** -/
theorem gramSchmidt_scale (U : E →ₗᵢ[ℂ] E) (c : Fin N → ℂ) (hc : ∀ k, ‖c k‖ = 1) (f : Fin N → E)
    (k : Fin N) : gramSchmidt ℂ (fun m => c m • U (f m)) k = c k • U (gramSchmidt ℂ f k) := by
  induction k using WellFoundedLT.induction with
  | _ k ih =>
  have h1 := gramSchmidt_def'' ℂ (fun m => c m • U (f m)) k
  have h2 := gramSchmidt_def'' ℂ f k
  have hsum : ∑ i ∈ Iio k, (inner ℂ (gramSchmidt ℂ (fun m => c m • U (f m)) i) (c k • U (f k)) /
        ((‖gramSchmidt ℂ (fun m => c m • U (f m)) i‖ : ℂ)) ^ 2) •
          gramSchmidt ℂ (fun m => c m • U (f m)) i =
      c k • U (∑ i ∈ Iio k, (inner ℂ (gramSchmidt ℂ f i) (f k) / ((‖gramSchmidt ℂ f i‖ : ℂ)) ^ 2) •
        gramSchmidt ℂ f i) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (Finset.mem_Iio.1 hi), inner_smul_left, inner_smul_right, U.inner_map_map, norm_smul,
      hc i, one_mul, U.norm_map, map_smul, smul_smul, smul_smul]
    congr 1
    have hci : (starRingEnd ℂ) (c i) * c i = 1 := by
      rw [Complex.conj_mul', hc i]
      simp
    calc (starRingEnd ℂ) (c i) * (c k * inner ℂ (gramSchmidt ℂ f i) (f k)) /
          ((‖gramSchmidt ℂ f i‖ : ℂ)) ^ 2 * c i
        = ((starRingEnd ℂ) (c i) * c i) *
            (c k * (inner ℂ (gramSchmidt ℂ f i) (f k) / ((‖gramSchmidt ℂ f i‖ : ℂ)) ^ 2)) := by ring
      _ = _ := by rw [hci, one_mul]
  have hG : gramSchmidt ℂ (fun m => c m • U (f m)) k = c k • U (f k) -
      c k • U (∑ i ∈ Iio k, (inner ℂ (gramSchmidt ℂ f i) (f k) / ((‖gramSchmidt ℂ f i‖ : ℂ)) ^ 2) •
        gramSchmidt ℂ f i) := by
    rw [← hsum]
    exact eq_sub_of_add_eq h1.symm
  rw [hG, ← smul_sub, ← map_sub]
  congr 2
  exact (eq_sub_of_add_eq h2.symm).symm

end GS

/-! ## 2. The phase as an isometry of the Euclidean space -/

section Iso
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiplication by the phases, as a linear map of `EuclideanSpace ℂ ι`. -/
def phaseLin (Ψ : Phase ι) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 (fun i => Ψ.φ i * x.ofLp i)
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext i
    simp [mul_add]
  map_smul' r x := by
    apply WithLp.ofLp_injective
    funext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Multiplication by the phases is an isometry. -/
def phaseIso (Ψ : Phase ι) : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap := phaseLin Ψ
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    show ‖Ψ.φ i * x.ofLp i‖ ^ 2 = ‖x.ofLp i‖ ^ 2
    rw [norm_mul, Ψ.norm, one_mul]

theorem phaseIso_apply (Ψ : Phase ι) (x : EuclideanSpace ℂ ι) (i : ι) :
    (phaseIso Ψ x).ofLp i = Ψ.φ i * x.ofLp i := rfl

end Iso

/-! ## 3. The cluster projector, its columns, Gram–Schmidt, the pick -/

section Mat
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem herm_cj_iff (Ψ : Phase ι) (A : Matrix ι ι ℂ) :
    (cj Ψ.U A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    have := cj_isHermitian (star Ψ.U) h
    rwa [cj_star_cj] at this
  · exact cj_isHermitian Ψ.U

/-- The eigenvalues (`QUGaugeBorel.eig`) of a phase conjugate. -/
theorem eig_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) : eig (cj Ψ.U A) = eig A := by
  by_cases hA : A.IsHermitian
  · have hA' : (cj Ψ.U A).IsHermitian := cj_isHermitian Ψ.U hA
    rw [eig_of hA, eig_of hA']
    exact eigenvalues_cj hA Ψ.U hA'
  · have hA' : ¬ (cj Ψ.U A).IsHermitian := fun h => hA ((herm_cj_iff Ψ A).1 h)
    unfold eig
    rw [dite_eq_right hA, dite_eq_right hA']

theorem fac_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a b : ι) :
    fac (cj Ψ.U A) a b = cj Ψ.U (fac A a b) := by
  unfold fac
  rw [eig_cj, cj_smul, cj_sub, cj_smul, cj_one]

theorem facF_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a b : ι) :
    facF (cj Ψ.U A) a b = cj Ψ.U (facF A a b) := by
  unfold facF
  rw [eig_cj]
  split_ifs
  · exact (cj_one _).symm
  · exact fac_cj Ψ A a b

theorem list_prod_cj (W : unitaryGroup ι ℂ) (l : List (Matrix ι ι ℂ)) :
    (l.map (cj W)).prod = cj W l.prod := by
  induction l with
  | nil => simp [cj_one]
  | cons M l ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, cj_mul]

/-- **The cluster projector of a phase conjugate is the phase conjugate.** -/
theorem projF_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) :
    projF (cj Ψ.U A) a = cj Ψ.U (projF A a) := by
  unfold projF
  rw [← list_prod_cj, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  exact facF_cj Ψ A a b

/-- The rescaling of the Gram–Schmidt input `k`: `conj` of the phase at the label `lab⁻¹ k`. -/
def cs (Ψ : Phase ι) (k : Fin (Nn ι)) : ℂ := star (Ψ.φ (lab.symm k))

theorem norm_cs (Ψ : Phase ι) (k : Fin (Nn ι)) : ‖cs Ψ k‖ = 1 := by
  rw [cs, norm_star, Ψ.norm]

/-- **The columns of the cluster projector of a phase conjugate.** -/
theorem fcol_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) (k : Fin (Nn ι)) :
    fcol (cj Ψ.U A) a k = cs Ψ k • phaseIso Ψ (fcol A a k) := by
  apply WithLp.ofLp_injective
  funext i
  simp only [fcol, projF_cj, cj_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, phaseIso_apply,
    WithLp.ofLp_toLp, cs]
  ring

theorem gsv_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) (k : Fin (Nn ι)) :
    gsv (cj Ψ.U A) a k = cs Ψ k • phaseIso Ψ (gsv A a k) := by
  unfold gsv
  rw [show fcol (cj Ψ.U A) a = fun m => cs Ψ m • phaseIso Ψ (fcol A a m) from
    funext (fcol_cj Ψ A a)]
  exact gramSchmidt_scale (phaseIso Ψ) (cs Ψ) (norm_cs Ψ) (fcol A a) k

theorem norm_gsv_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) (k : Fin (Nn ι)) :
    ‖gsv (cj Ψ.U A) a k‖ = ‖gsv A a k‖ := by
  rw [gsv_cj, norm_smul, norm_cs, one_mul, LinearIsometry.norm_map]

theorem gsn_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) (k : Fin (Nn ι)) :
    gsn (cj Ψ.U A) a k = cs Ψ k • phaseIso Ψ (gsn A a k) := by
  rw [gsn_eq, gsn_eq, norm_gsv_cj, gsv_cj, map_smul, smul_comm]

theorem zpat_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) : zpat (cj Ψ.U A) a = zpat A a := by
  funext k
  apply propext
  unfold zpat
  rw [← norm_eq_zero, norm_gsv_cj, norm_eq_zero]

theorem cpat_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) : cpat (cj Ψ.U A) a = cpat A a := by
  unfold cpat
  rw [eig_cj]

theorem pick_cj (Ψ : Phase ι) (A : Matrix ι ι ℂ) (a : ι) (k : Fin (Nn ι)) :
    Pick (cj Ψ.U A) a k ↔ Pick A a k := by
  unfold Pick
  rw [zpat_cj, cpat_cj]

/-- **The frame column of a phase conjugate** at a picked slot `k`. -/
theorem colv_cj {Ψ : Phase ι} {A : Matrix ι ι ℂ} {a : ι} {k : Fin (Nn ι)} (hk : Pick A a k) :
    colv (cj Ψ.U A) a = fun i => cs Ψ k * (Ψ.φ i * colv A a i) := by
  rw [colv_eq ((pick_cj Ψ A a k).2 hk), colv_eq hk, gsn_cj]
  funext i
  rfl

/-- **`D_full`'s rotation is covariant under every diagonal phase, at every spectrum.** -/
theorem UFm_cj_phase (Ψ : Phase ι) (A : Matrix ι ι ℂ) :
    ∃ C : Phase ι, UFm (cj Ψ.U A) = C.U.val * UFm A * star Ψ.U.val := by
  by_cases hA : A.IsHermitian
  · have hA' : (cj Ψ.U A).IsHermitian := cj_isHermitian Ψ.U hA
    choose kf hkf using exists_pick hA
    refine ⟨⟨fun a => star (cs Ψ (kf a)), fun a => by rw [norm_star, norm_cs]⟩, ?_⟩
    have hW : Wm (cj Ψ.U A) = Ψ.U.val * Wm A * diagonal (fun a => cs Ψ (kf a)) := by
      ext i a
      rw [mul_diagonal, Phase.U_val, diagonal_mul]
      simp only [Wm, Matrix.of_apply]
      simp only [colv_cj (hkf a)]
      ring
    unfold UFm
    rw [ite_eq_left hA', ite_eq_left hA, hW, star_mul, star_mul,
      star_eq_conjTranspose (diagonal fun a => cs Ψ (kf a)), diagonal_conjTranspose, ← Matrix.mul_assoc]
    rfl
  · have hA' : ¬ (cj Ψ.U A).IsHermitian := fun h => hA ((herm_cj_iff Ψ A).1 h)
    refine ⟨Ψ, ?_⟩
    unfold UFm
    rw [ite_eq_right hA', ite_eq_right hA, Matrix.mul_one, Unitary.mul_star_self_of_mem Ψ.U.2]

end Mat

/-! ## 4. At a birth: the rotation `rotF` (rule `D_full`) of a phase conjugate -/

section Birth
variable {L : ℕ}

/-- **The birth rotation of `D_full` is covariant under every diagonal phase**, with NO condition on the
slices (degenerate ring absorbers included): `rotF Q (Φ H Φ*) = q · rotF Q H · Φ*`. -/
theorem rotF_cj_phase (Q : Finset (Fin L)) (H : MBL.Op L) (p : Phase (MBL.Config L)) :
    ∃ q : Phase (MBL.Config L),
      (rotF Q (cj p.U H)).val = q.U.val * (rotF Q H).val * star p.U.val := by
  have hb : ∀ e, ∃ q : Phase (ImbrieModel.BHFibers.Inside Q),
      UFm (ImbrieModel.BHFibers.slice Q (cj p.U H) e) =
        q.U.val * UFm (ImbrieModel.BHFibers.slice Q H e) * star (p.restr Q e).U.val := by
    intro e
    rw [slice_cj]
    exact UFm_cj_phase _ _
  choose q hq using hb
  refine ⟨Phase.glue Q q, ?_⟩
  show ImbrieModel.BHFibers.join Q (fun e => UFm (ImbrieModel.BHFibers.slice Q (cj p.U H) e)) =
    (Phase.glue Q q).U.val *
      ImbrieModel.BHFibers.join Q (fun e => UFm (ImbrieModel.BHFibers.slice Q H e)) * star p.U.val
  rw [funext hq, ImbrieModel.BHFibers.mul_join, ImbrieModel.BHFibers.mul_join]
  congr 1
  · congr 1
    rw [← join_phase (Phase.glue Q q) Q]
    simp only [Phase.restr_glue]
  · rw [← Phase.inv_U, ← join_phase p.inv Q]
    congr 1
    funext e
    rw [← Phase.restr_inv, Phase.inv_U]

end Birth

end QUP3
