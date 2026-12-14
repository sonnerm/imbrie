import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QFEtEng
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QRS4CUniq
import imbrie.QUCoreRow
import imbrie.QUCoreStep
import imbrie.QUCoreTab
import imbrie.QUGCbStmt
import imbrie.QUNearDef
import imbrie.QUO2aRun

/-! # QFEtOff · the core table at the tables-off mode: what it reads, and the core defect

QA workflow, round four, lead `engtyi`, worker task `coreoff` (truth-check of `QFEtEng.CoreDefect` at the mode
of the consumer of record, `cn := fun _ _ => false`). New file; nothing existing is edited.

**§1 Matrices.** `frd U B a b` is the read of `B` in the frame `U` at two labels (difference of the real
diagonal entries of `U B U*`); `CanonAt U A`: `U` sends `A` to the diagonal of its ordered eigenvalues.
* `frozen_two`: for EVERY unitary `U` on `Fin 2` and reals `g`, `t`, the Hermitian matrix
  `B = U* (g/2 σ_z + t σ_x) U` has `frd U B 0 1 = g` and `(λ_0(B) − λ_1(B))² = g² + 4 t²`; `U` diagonalises the
  member `t = 0` of the family. `frozen_two_ne`: for `t ≠ 0` the read in the frozen frame is not the eigenvalue
  difference. So the exact clause cannot follow from frame freezing.
* `frd_sub_eig_le`: if `U` is canonical for the Hermitian `A`, then for every Hermitian `B`, `u > 0`, real `c`:
  `|frd U B a b − (λ_a(B) − λ_b(B))| ≤ 4 ‖B − u A − c‖`; `frd_eq_eig_of_hom`: equality when `B = u A + c`.

**§2 One step.** `ftabT_eq`: under (BS) at the state, frame locality of the clock (`FrmLoc`: every rotation of
the clock is supported on the new cell of its birth) and the support of the birth matrix on its new cell, the
run-mode table of the birth `τ` is `t_τ K_τ t_τ*` (`K_τ` the birth matrix). `hasTab_new_off`.

**§3 The row.** `coreTab_off` (any provider, mode off at the core): the row's state has a table atom of the
core with operator `R_τ₀ K R_τ₀*`; `coreOp_off`: every table atom of the core has it (frozen provider).
`read_off`, `lamD_off`: the read of that atom and `lamD` as `frd` and the eigenvalue difference of the slice
`Ab` of the birth matrix at the row's context. `defect_pair`: the two-sample defect is at most
`4 ‖A_y − u A_x − c‖` when the frozen frame of the core is canonical for `A_x`.

**§4 Own frames.** `frame_own`, `canonAt_own`: at the frames `π x x` of the own provider and a canonical rule
the frame of the core is canonical for `A_x`; `read_x_eq_lamD`: the exact clause at `z = x`.

**§5 The leaf.** `BirthHomDefect`, **`coreDefect_of_homDefect`** (`QFEtEng.CoreDefect` at `β0 = 4 b`),
`coreDefect_of_hom` (`β0 = 0`), `BirthScaleDefect` / `coreDefect_of_scale` (a free scale `v > 0` in place of
`u`; `birthScale_of_hom`; `scalar_of_birthHom_null`: the form `v = u` forces a scalar slice at the points of `D`
whose `S`-coordinates vanish), `coreAtS_off`,
`canon_F3g`, the consumer check into `QFEtEng.needTRd_of_eng` (an `example`) and **`coreDisjunct_R3_off`**
(`QFEtEng.coreDisjunct_R3_eng` with `hcore`, `hdef` discharged).

**§6 Frame locality.** `regC_point`, `frmLoc_own`, `frmLoc_point`: `FrmLoc` at `x` from (BL) of the clock at
`x`, and at `y` from `x` (the register of the clock does not depend on the sample); `offAt_of_BL`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QFEtOff
open QPT1Price QPRLT1 QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore I1RLDefs QUNear QRD8
  QRS4C

/-! ## 1. Matrices: the read in a frozen frame against the eigenvalue difference -/

section Mat
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The read of `B` in the frame `U` at two labels**: the difference of the real diagonal entries of
`U B U*`. -/
def frd (U B : Matrix ι ι ℂ) (a b : ι) : ℝ :=
  ((U * B * star U) a a).re - ((U * B * star U) b b).re

/-- **`U` is canonical for `A`**: `U A U*` is the diagonal of the ordered eigenvalues of `A` (Mathlib's
labelling, `QUGaugeBorel.eig`). -/
def CanonAt (U A : Matrix ι ι ℂ) : Prop :=
  U * A * star U = diagonal fun i => ((QUGaugeBorel.eig A i : ℝ) : ℂ)

/-- In a canonical frame the read is the eigenvalue difference. -/
theorem frd_canon {U A : Matrix ι ι ℂ} (h : CanonAt U A) (a b : ι) :
    frd U A a b = QUGaugeBorel.eig A a - QUGaugeBorel.eig A b := by
  unfold frd
  rw [h, diagonal_apply_eq, diagonal_apply_eq, Complex.ofReal_re, Complex.ofReal_re]

/-- The read is linear in the matrix and blind to scalars. -/
theorem frd_split {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) (u c : ℝ)
    (a b : ι) :
    frd U B a b = frd U (B - (u : ℂ) • A - (c : ℂ) • 1) a b + u * frd U A a b := by
  have hUU : U * star U = 1 := mem_unitaryGroup_iff.1 hU
  have e : U * B * star U = U * (B - (u : ℂ) • A - (c : ℂ) • 1) * star U +
      (u : ℂ) • (U * A * star U) + (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hB : B = (B - (u : ℂ) • A - (c : ℂ) • 1) + (u : ℂ) • A + (c : ℂ) • 1 := by abel
    conv_lhs => rw [hB]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  unfold frd
  rw [e]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul,
    Matrix.one_apply_eq, mul_one]
  ring

/-- The read is at most twice the norm. -/
theorem abs_frd_le {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (E : Matrix ι ι ℂ) (a b : ι) :
    |frd U E a b| ≤ 2 * ‖E‖ := by
  have hn : ‖U * E * star U‖ = ‖E‖ := I1ETr.norm_conj_unitary hU E
  have ha := abs_le.1 (QUP4Mat.re_diag_le (U * E * star U) a)
  have hb := abs_le.1 (QUP4Mat.re_diag_le (U * E * star U) b)
  rw [hn] at ha hb
  unfold frd
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- **The defect of a frozen canonical frame.** If `U` is canonical for the Hermitian `A`, then for every
Hermitian `B`, every `u > 0` and every real `c`, the read of `B` in the frame `U` differs from the eigenvalue
difference of `B` by at most `4 ‖B − u A − c‖`. -/
theorem frd_sub_eig_le {U A B : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hc : CanonAt U A) {u : ℝ} (hu : 0 < u) (c : ℝ) (a b : ι) :
    |frd U B a b - (QUGaugeBorel.eig B a - QUGaugeBorel.eig B b)| ≤
      4 * ‖B - (u : ℂ) • A - (c : ℂ) • 1‖ := by
  have huA : ((u : ℂ) • A).IsHermitian := (QRM11W.isHermitian_smul_iff hu).2 hA
  have wa := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le hB huA c a
  have wb := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le hB huA c b
  rw [← QUGaugeBorel.eig_of hB, ← QUGaugeBorel.eig_of huA, QRM11W.eig_smul hA hu] at wa wb
  have h1 := abs_le.1 (abs_frd_le hU (B - (u : ℂ) • A - (c : ℂ) • 1) a b)
  have wa' := abs_le.1 wa
  have wb' := abs_le.1 wb
  rw [frd_split hU A B u c, frd_canon hc, abs_le]
  constructor <;> linarith [h1.1, h1.2, wa'.1, wa'.2, wb'.1, wb'.2]

/-- **Exactness under homogeneity up to a scalar.** If `U` is canonical for `A` and `B = u A + c`, `u > 0`,
the read of `B` in the frame `U` IS its eigenvalue difference. -/
theorem frd_eq_eig_of_hom {U A B : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hc : CanonAt U A) {u : ℝ} (hu : 0 < u) (c : ℝ)
    (h : B = (u : ℂ) • A + (c : ℂ) • 1) (a b : ι) :
    frd U B a b = QUGaugeBorel.eig B a - QUGaugeBorel.eig B b := by
  have h0 := frd_sub_eig_le hU hA hB hc hu c a b
  have e : B - (u : ℂ) • A - (c : ℂ) • 1 = 0 := by rw [h]; abel
  rw [e, norm_zero, mul_zero] at h0
  linarith [abs_nonpos_iff.1 h0]

/-- The two-level family `g/2 σ_z + t σ_x`. -/
def M2 (g t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((g / 2 : ℝ) : ℂ), (t : ℂ); (t : ℂ), ((-(g / 2) : ℝ) : ℂ)]

theorem M2_herm (g t : ℝ) : (M2 g t).IsHermitian := by
  unfold M2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- At `t = 0` the family is diagonal: `U` diagonalises `U* (M2 g 0) U`. -/
theorem M2_zero_isDiag (g : ℝ) : (M2 g 0).IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [M2] at hij ⊢

/-- **Counterexample at the level of matrices.** For EVERY unitary `U` on two levels and all reals `g`, `t`,
the Hermitian matrix `B = U* (g/2 σ_z + t σ_x) U` reads `g` in the frame `U`, while its eigenvalue difference
has square `g² + 4 t²`. -/
theorem frozen_two {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (g t : ℝ) :
    ∃ hB : (star U * M2 g t * U).IsHermitian,
      frd U (star U * M2 g t * U) 0 1 = g ∧
      (hB.eigenvalues 0 - hB.eigenvalues 1) ^ 2 = g ^ 2 + 4 * t ^ 2 := by
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.1 hU
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hB : (star U * M2 g t * U).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul U (M2_herm g t)
  refine ⟨hB, ?_, ?_⟩
  · have e : U * (star U * M2 g t * U) * star U = M2 g t := by
      calc U * (star U * M2 g t * U) * star U = (U * star U) * M2 g t * (U * star U) := by
            simp only [Matrix.mul_assoc]
        _ = M2 g t := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    unfold frd
    rw [e]
    simp only [M2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_re]
    ring
  · have htr := hB.trace_eq_sum_eigenvalues
    have hdet := hB.det_eq_prod_eigenvalues
    have etr : (star U * M2 g t * U).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      simp [M2, Matrix.trace_fin_two]
    have edet : (star U * M2 g t * U).det = -((((g / 2) ^ 2 + t ^ 2 : ℝ)) : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h2, Matrix.det_one, one_mul]
      simp only [M2, Matrix.det_fin_two_of]
      push_cast
      ring
    rw [etr, Fin.sum_univ_two] at htr
    rw [edet, Fin.prod_univ_two] at hdet
    have hs : hB.eigenvalues 0 + hB.eigenvalues 1 = 0 := by
      have h : ((hB.eigenvalues 0 : ℂ) + (hB.eigenvalues 1 : ℂ)) = 0 := htr.symm
      exact_mod_cast h
    have hp : hB.eigenvalues 0 * hB.eigenvalues 1 = -((g / 2) ^ 2 + t ^ 2) := by
      have h : ((hB.eigenvalues 0 : ℂ) * (hB.eigenvalues 1 : ℂ)) = -((((g / 2) ^ 2 + t ^ 2 : ℝ)) : ℂ) :=
        hdet.symm
      exact_mod_cast h
    have hsq : (hB.eigenvalues 0 - hB.eigenvalues 1) ^ 2 =
        (hB.eigenvalues 0 + hB.eigenvalues 1) ^ 2 - 4 * (hB.eigenvalues 0 * hB.eigenvalues 1) := by ring
    rw [hsq, hs, hp]
    ring

/-- **The exact clause fails in every frozen frame**: for `t ≠ 0` the read of `B = U* (g/2 σ_z + t σ_x) U` in
the frame `U` is not the eigenvalue difference of `B` (while at `t = 0` the frame `U` diagonalises it). -/
theorem frozen_two_ne {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (g : ℝ) {t : ℝ}
    (ht : t ≠ 0) :
    frd U (star U * M2 g t * U) 0 1 ≠
      QUGaugeBorel.eig (star U * M2 g t * U) 0 - QUGaugeBorel.eig (star U * M2 g t * U) 1 := by
  obtain ⟨hB, h1, h2⟩ := frozen_two hU g t
  rw [QUGaugeBorel.eig_of hB, h1]
  intro h
  rw [← h] at h2
  have : 0 < t ^ 2 := by positivity
  linarith

end Mat

/-! ## 2. One strong step of the copy: the run-mode table of a birth -/

section Step
variable {L : ℕ} (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- **Frame locality of a clock**: the rotation of every birth of the clock is supported on the new cell of
that birth. -/
def FrmLoc : Prop :=
  ∀ τ : TIx L bs, MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (t τ.1).val

theorem T_eqT (c' : Fin (sPart L R').n) :
    (stepDataT P Z R' bs t).T c' =
      if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then t (Classical.choose h).1 else 1 := rfl

theorem T_suppT (h : FrmLoc R' bs t) (c' : Fin (sPart L R').n) :
    MFI.SupportedOn ((sPart L R').cell c') ((stepDataT P Z R' bs t).T c' : Op L) := by
  rw [T_eqT]
  split_ifs with hex
  · have hc := Classical.choose_spec hex
    have h1 := h (Classical.choose hex)
    rw [hc] at h1
    exact h1
  · exact IntervalAverage.supportedOn_one _

theorem T_of_cellT (hs : I1VFrame.BirthSep P Z R' bs) (τ : TIx L bs) :
    (stepDataT P Z R' bs t).T (sCell R' bs τ) = t τ.1 := by
  rw [T_eqT]
  split_ifs with hex
  · have hτ : Classical.choose hex = τ := hs.cell_inj _ _ (Classical.choose_spec hex)
    rw [hτ]
  · exact absurd ⟨τ, rfl⟩ hex

/-- **The run-mode table of a birth is its birth matrix in the frame of that birth**, under (BS), frame
locality of the clock and the support of the birth matrix on its new cell. What enters besides the birth
matrix and the frame of the birth: nothing, under these three hypotheses; without them the table is
`Tall K Tall*` with `Tall` the product of ALL rotations of the clock. -/
theorem ftabT_eq (hs : I1VFrame.BirthSep P Z R' bs) (hf : FrmLoc R' bs t) (τ : TIx L bs)
    (hX : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (birthOp P Z (tC τ) (tB τ))) :
    (stepDataT P Z R' bs t).Ftab τ =
      (t τ.1).val * birthOp P Z (tC τ) (tB τ) * star (t τ.1).val := by
  have hK : (stepDataT P Z R' bs t).Atab τ = birthOp P Z (tC τ) (tB τ) :=
    QCPers.atabT_eq P Z R' bs (Diag.spectral L) t hs τ
  have hX' : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((stepDataT P Z R' bs t).Atab τ) := by
    rw [hK]
    exact hX
  have key := rsG_conj_gates ((sPart L R').cell (sCell R' bs τ)) ((sPart L R').cell_nonempty _)
    ((stepDataT P Z R' bs t).T (sCell R' bs τ)) ((stepDataT P Z R' bs t).Atab τ) hX'
    (T_suppT P Z R' bs t hf _) ((sPart L R').parts (stepDataT P Z R' bs t).T)
    (Partition.parts_supported _ _ (T_suppT P Z R' bs t hf)) (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : c' = sCell R' bs τ
      · subst hc
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ((sPart L R').cell_disjoint hc))
  have e1 : (stepDataT P Z R' bs t).Ftab τ =
      (BHComponents.gates ((sPart L R').parts (stepDataT P Z R' bs t).T) : Op L) *
        (stepDataT P Z R' bs t).Atab τ *
        star (BHComponents.gates ((sPart L R').parts (stepDataT P Z R' bs t).T) : Op L) := rfl
  rw [e1, key, ite_eq_left ⟨_, List.mem_ofFn.2 ⟨sCell R' bs τ, rfl⟩, rfl⟩,
    T_of_cellT P Z R' bs t hs τ, hK]

/-- A new table written in run mode has the operator `Ftab`. -/
theorem outAtom_off (cn : (stepDataT P Z R' bs t).tIdx → Bool) (τ : (stepDataT P Z R' bs t).tIdx)
    (h : cn τ = false) :
    (outAtom (stepDataT P Z R' bs t) cn (.inr τ)).op = (stepDataT P Z R' bs t).Ftab τ := by
  show (cond (cn τ)
      (⟨canonTab ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).Atab τ),
        .table ((stepDataT P Z R' bs t).tCore τ) ((stepDataT P Z R' bs t).rho τ),
        {(stepDataT P Z R' bs t).tCell τ}⟩ : Atom L (stepDataT P Z R' bs t).part.n)
      ((stepDataT P Z R' bs t).toStrongData.out.atom (.inr τ))).op = _
  rw [h]
  rfl

/-- **A new table written in run mode** is a table atom of the output with quantum interval `clip L B_τ` and
operator `Ftab τ`. -/
theorem hasTab_new_off (cn : (stepDataT P Z R' bs t).tIdx → Bool) (τ : (stepDataT P Z R' bs t).tIdx)
    (hcn : cn τ = false) :
    QCPers.HasTab (outR (stepDataT P Z R' bs t) cn).st (clip L (tB τ))
      ((stepDataT P Z R' bs t).Ftab τ) :=
  ⟨.inr τ, outAtom_off P Z R' bs t cn τ hcn, (stepDataT P Z R' bs t).rho τ,
    QRS4C.outR_kind_inr P Z R' bs t cn τ⟩

/-- **(TC) of a run-mode table at the rule `D_full`** (`QRRA.TabIsCanon`): under (BS), frame locality of the
clock and the support of the birth matrix on its new cell, if the rotation of the birth is the rule's own
rotation at THIS state, the run-mode table is the canonical table of its assigned sum. At the base sample the
mode "canonical at the core" therefore writes the same operator as the mode "off". -/
theorem tabIsCanon_Dfull (hs : I1VFrame.BirthSep P Z R' bs) (hf : FrmLoc R' bs t) (τ : TIx L bs)
    (hX : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) (birthOp P Z (tC τ) (tB τ)))
    (hH : I1WHerm.HermSt Z.st)
    (ht : t τ.1 = sRot P (QPDFull.Dfull L) Z (tC τ) (tB τ)) :
    QRRA.TabIsCanon P Z R' bs t τ := by
  unfold QRRA.TabIsCanon
  rw [ftabT_eq P Z R' bs t hs hf τ hX, ht, QPDFull.sRot_Dfull,
    QCPers.atabT_eq P Z R' bs (Diag.spectral L) t hs τ]
  exact conj_canonTab _ _ (hs.flips τ) fun e' => (I1VFrame.birthOp_herm P Z hH _ _).submatrix _

end Step

/-! ## 3. The row: the core table at a mode that writes the core's birth in run mode -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **(Q1) The core table at the row's clock, mode off at the core, any provider.** If the birth `τ₀` of the
local history at clock `k < jOf` is written in run mode, no birth of a clock in `(k, jOf)` meets its block,
(BS) holds at its step, the rotations of the clock are supported on the new cells of their births and the birth
matrix of `τ₀` is supported on its new cell, then the row's state has a table atom of core `clip L B_τ₀` whose
operator is the birth matrix of `τ₀` (at the post-pass state of clock `k` of THIS run) conjugated by the
rotation the provider gives to `τ₀`. -/
theorem coreTab_off (R : Prov L) (cn : TabMode) (z : coords e → ℝ) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r R cn z k)
      (regC F par' γ L e r R cn z k) (birthsAt (decH r.1) k))
    (hf : FrmLoc (regC F par' γ L e r R cn z k) (birthsAt (decH r.1) k)
      (fun i => R k ((birthsAt (decH r.1) k).get i) (QCRem.zR F par' γ L e r R cn z k)))
    (hX : MFI.SupportedOn
      ((sPart L (regC F par' γ L e r R cn z k)).cell
        (sCell (regC F par' γ L e r R cn z k) (birthsAt (decH r.1) k) τ₀))
      (birthOp (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r R cn z k) (tC τ₀) (tB τ₀))) :
    ∃ j₀ : (runR F par' γ L e r R cn z (jOf F.par e)).Y.st.aIdx,
      TabOf ((runR F par' γ L e r R cn z (jOf F.par e)).Y.st.atom j₀) (clip L (tB τ₀)) ∧
      ((runR F par' γ L e r R cn z (jOf F.par e)).Y.st.atom j₀).op =
        (R k ((birthsAt (decH r.1) k).get τ₀.1) (QCRem.zR F par' γ L e r R cn z k)).val *
          birthOp (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r R cn z k) (tC τ₀) (tB τ₀) *
          star (R k ((birthsAt (decH r.1) k).get τ₀.1) (QCRem.zR F par' γ L e r R cn z k)).val := by
  have h1 : QCPers.HasTab (runR F par' γ L e r R cn z (jOf F.par e)).Y.st (clip L (tB τ₀))
      ((gC F par' γ L e r R cn z k).Ftab τ₀) :=
    QCPers.hasTab_wRunR par' _ R cn _ 0 _ _ _ k
      (hasTab_new_off _ _ _ _ _ (fun τ' => cn k ((birthsAt (decH r.1) k).get τ'.1)) τ₀ h₀)
      (jOf F.par e) hk hlast
  obtain ⟨j₀, hop, ρ, hkind⟩ := h1
  refine ⟨j₀, tabOf_of_kind hkind, ?_⟩
  rw [hop]
  exact ftabT_eq _ _ _ _ _ hs hf τ₀ hX

/-- **(Q1, consumer form) Every table atom of the core at the all-frozen row state** has the operator
`p_τ₀ K p_τ₀*`: the birth matrix of `τ₀` in the run at `z`, in the frozen frame of `τ₀`. -/
theorem coreOp_off (cn : TabMode) (z : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k)
      (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k))
    (hf : FrmLoc (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k)
      (fun i => p (k, (birthsAt (decH r.1) k).get i)))
    (hX : MFI.SupportedOn
      ((sPart L (regC F par' γ L e r (frzProv p) cn z k)).cell
        (sCell (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k) τ₀))
      (birthOp (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k) (tC τ₀) (tB τ₀)))
    (j₀ : (stF F par' γ L e r cn z p).aIdx)
    (hj₀ : TabOf ((stF F par' γ L e r cn z p).atom j₀) (clip L (tB τ₀))) :
    ((stF F par' γ L e r cn z p).atom j₀).op =
      (p (k, (birthsAt (decH r.1) k).get τ₀.1)).val *
        birthOp (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k) (tC τ₀) (tB τ₀) *
        star (p (k, (birthsAt (decH r.1) k).get τ₀.1)).val := by
  obtain ⟨j', ht', hop'⟩ := coreTab_off F par' γ L e r (frzProv p) cn z hk τ₀ h₀ hlast hs hf hX
  have hj : j₀ = j' :=
    tabUniq2_runR F par' γ L e r (frzProv p) cn z _ hk τ₀ hs hlast j₀ j' hj₀ ht'
  rw [hj]
  exact hop'

/-- The birth matrix of the birth `τ₀` in the all-frozen run at `z` (frames `p`). -/
abbrev Kb (p : Bix → unitaryGroup (Config L) ℂ) (cn : TabMode) (z : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) : Op L :=
  birthOp (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k) (tC τ₀) (tB τ₀)

/-- **The slice of the birth matrix at the context of the row's first label.** -/
abbrev Ab (p : Bix → unitaryGroup (Config L) ℂ) (cn : TabMode) (z : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) : BHFibers.Block (clip L (tB τ₀)) :=
  BHFibers.slice (clip L (tB τ₀)) (Kb F par' γ L e r p cn z τ₀)
    (BHFibers.labels (clip L (tB τ₀)) (labL r.2.2.1)).2

/-- **The facts used at one sample** of the all-frozen run (frames `p`): (BS) at the core's step, frame
locality of the core's clock, the birth matrix of the core supported on its new cell and on `S'`. -/
structure OffAt (p : Bix → unitaryGroup (Config L) ℂ) (cn : TabMode) (z : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (S' : Finset (Fin L)) : Prop where
  sep : I1VFrame.BirthSep (F.Pr γ (ofBox e z)) (QCRem.zR F par' γ L e r (frzProv p) cn z k)
    (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k)
  frm : FrmLoc (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k)
    (fun i => p (k, (birthsAt (decH r.1) k).get i))
  cellK : MFI.SupportedOn
    ((sPart L (regC F par' γ L e r (frzProv p) cn z k)).cell
      (sCell (regC F par' γ L e r (frzProv p) cn z k) (birthsAt (decH r.1) k) τ₀))
    (Kb F par' γ L e r p cn z τ₀)
  suppK : MFI.SupportedOn S' (Kb F par' γ L e r p cn z τ₀)

/-- The post-pass states of every provider run are Hermitian. -/
theorem hermZ (R : Prov L) (cn : TabMode) (z : coords e → ℝ) (k : ℕ) :
    I1WHerm.HermSt (QCRem.zR F par' γ L e r R cn z k).st :=
  (QRRA.hermSt_wRunR_any
    (QUSup.herm_startStYm (WT F par' γ (ofBox e z)).P (F.n γ) (maskL e r) (ofBox e z) 0 L (F.plus L))
    k).2

theorem Ab_herm (p : Bix → unitaryGroup (Config L) ℂ) (cn : TabMode) (z : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) : (Ab F par' γ L e r p cn z τ₀).IsHermitian :=
  (I1VFrame.birthOp_herm _ _ (hermZ F par' γ L e r (frzProv p) cn z k) _ _).submatrix _

end Row

/-- **The read of a controlled conjugate**: for `K` flipping no site off `Q` and labels with the same context,
the read of `T K T*`, `T = controlled Q V`, is the read of the slice of `K` at that context in the frame
`V(context)`. -/
theorem dd_controlled {L : ℕ} (Q : Finset (Fin L))
    (V : BHFibers.Outside Q → unitaryGroup (BHFibers.Inside Q) ℂ) (K : Op L)
    (hf : BHFibers.flips K ⊆ Q) (u v : Config L)
    (hctx : (BHFibers.labels Q u).2 = (BHFibers.labels Q v).2) :
    dd ((BHFibers.controlled Q V).val * K * star (BHFibers.controlled Q V).val) u v =
      frd (V (BHFibers.labels Q u).2).val (BHFibers.slice Q K (BHFibers.labels Q u).2)
        (BHFibers.labels Q u).1 (BHFibers.labels Q v).1 := by
  rw [controlled_conj Q V K hf]
  unfold dd frd
  simp only [BHFibers.entry, ↓reduceIte]
  rw [← hctx]

section Row2
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The read of the core table at one sample**, when the frozen frame of the core is a controlled rotation
`controlled Q V`: the read of the slice `Ab` in the frame `V(context)`. -/
theorem read_off (p : Bix → unitaryGroup (Config L) ℂ) (cn : TabMode) (z : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)} (o : OffAt F par' γ L e r p cn z τ₀ S')
    (V : BHFibers.Outside (clip L (tB τ₀)) → unitaryGroup (BHFibers.Inside (clip L (tB τ₀))) ℂ)
    (hfr : p (k, (birthsAt (decH r.1) k).get τ₀.1) = BHFibers.controlled (clip L (tB τ₀)) V)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (j₀ : (stF F par' γ L e r cn z p).aIdx)
    (hj₀ : TabOf ((stF F par' γ L e r cn z p).atom j₀) (clip L (tB τ₀))) :
    dd ((stF F par' γ L e r cn z p).atom j₀).op (labL r.2.2.1) (labL r.2.2.2) =
      frd (V (BHFibers.labels (clip L (tB τ₀)) (labL r.2.2.1)).2).val (Ab F par' γ L e r p cn z τ₀)
        (BHFibers.labels (clip L (tB τ₀)) (labL r.2.2.1)).1
        (BHFibers.labels (clip L (tB τ₀)) (labL r.2.2.2)).1 := by
  rw [coreOp_off F par' γ L e r cn z p hk τ₀ h₀ hlast o.sep o.frm o.cellK j₀ hj₀, hfr]
  exact dd_controlled _ V _ (o.sep.flips τ₀) _ _ (ctx_eq_of_agree _ huv)

/-- **`lamD` at one sample is the eigenvalue difference of the slice `Ab`** (under the support of the birth
matrix on `S'`, `clip L B ⊆ S' ⊆ clip L S`, labels equal off the block). -/
theorem lamD_off (p : Bix → unitaryGroup (Config L) ℂ) (cn : TabMode) (z : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) {S' : Finset (Fin L)}
    (o : OffAt F par' γ L e r p cn z τ₀ S') (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i) :
    QUCore.lamD F par' γ L e r (frzProv p) cn z k τ₀ =
      QUGaugeBorel.eig (Ab F par' γ L e r p cn z τ₀)
          (BHFibers.labels (clip L (tB τ₀)) (labL r.2.2.1)).1 -
        QUGaugeBorel.eig (Ab F par' γ L e r p cn z τ₀)
          (BHFibers.labels (clip L (tB τ₀)) (labL r.2.2.2)).1 := by
  rw [lamD_eq_tabΛ F par' γ L e r (frzProv p) cn z τ₀ o.suppK hQ hS (fun i _ hi => huv i hi),
    tabΛ_eq_eig, ← ctx_eq_of_agree (clip L (tB τ₀)) huv]

/-- **(Q3) The two-sample defect of the core table at a mode off at the core.** Frames `p`, samples `x`, `y`;
if the frozen frame of the core is `controlled Q V` with `V(context)` canonical for the slice `A_x`, then for
every correspondence, every table atom `j₀` of the core, every `u > 0` and every real `c`, the defect
`read − lamD` moves from `x` to `y` by at most `4 ‖A_y − u A_x − c‖`. -/
theorem defect_pair (p : Bix → unitaryGroup (Config L) ℂ) (cn : TabMode) (x y : coords e → ℝ) {k : ℕ}
    (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (ox : OffAt F par' γ L e r p cn x τ₀ S') (oy : OffAt F par' γ L e r p cn y τ₀ S')
    (V : BHFibers.Outside (clip L (tB τ₀)) → unitaryGroup (BHFibers.Inside (clip L (tB τ₀))) ℂ)
    (hfr : p (k, (birthsAt (decH r.1) k).get τ₀.1) = BHFibers.controlled (clip L (tB τ₀)) V)
    (hcan : CanonAt (V (BHFibers.labels (clip L (tB τ₀)) (labL r.2.2.1)).2).val
      (Ab F par' γ L e r p cn x τ₀))
    (E : LocIso (UL L) (runR F par' γ L e r (frzProv p) cn x (jOf F.par e)).Y
      (runR F par' γ L e r (frzProv p) cn y (jOf F.par e)).Y)
    (j₀ : (stF F par' γ L e r cn x p).aIdx)
    (hj₀ : TabOf ((stF F par' γ L e r cn x p).atom j₀) (clip L (tB τ₀)))
    {u : ℝ} (hu : 0 < u) (c : ℝ) :
    |(dd ((stF F par' γ L e r cn y p).atom (eaU E j₀)).op (labL r.2.2.1) (labL r.2.2.2) -
          QUCore.lamD F par' γ L e r (frzProv p) cn y k τ₀) -
        (dd ((stF F par' γ L e r cn x p).atom j₀).op (labL r.2.2.1) (labL r.2.2.2) -
          QUCore.lamD F par' γ L e r (frzProv p) cn x k τ₀)| ≤
      4 * ‖Ab F par' γ L e r p cn y τ₀ - (u : ℂ) • Ab F par' γ L e r p cn x τ₀ - (c : ℂ) • 1‖ := by
  obtain ⟨jy, hty, -⟩ :=
    coreTab_off F par' γ L e r (frzProv p) cn y hk τ₀ h₀ hlast oy.sep oy.frm oy.cellK
  have huq : TabUniq (stF F par' γ L e r cn y p) (clip L (tB τ₀)) jy :=
    tabUniq_stF F par' γ L e r cn y p hk τ₀ hlast oy.sep jy hty
  have hea : eaU E j₀ = jy := eaU_coreTab E (clip L (tB τ₀)) hj₀ huq
  have hty' : TabOf ((stF F par' γ L e r cn y p).atom (eaU E j₀)) (clip L (tB τ₀)) := by
    rw [hea]
    exact hty
  rw [read_off F par' γ L e r p cn y hk τ₀ h₀ hlast oy V hfr huv _ hty',
    read_off F par' γ L e r p cn x hk τ₀ h₀ hlast ox V hfr huv j₀ hj₀,
    lamD_off F par' γ L e r p cn y τ₀ oy hQ hS huv, lamD_off F par' γ L e r p cn x τ₀ ox hQ hS huv,
    frd_canon hcan, sub_self, sub_zero]
  exact frd_sub_eig_le (V _).2 (Ab_herm F par' γ L e r p cn x τ₀) (Ab_herm F par' γ L e r p cn y τ₀)
    hcan hu c _ _

/-! ## 4. The frames of the own provider -/

/-- At the frames `π x x` of the own provider, the all-frozen run at `x` is the provider's own run. -/
theorem zR_frz_own (T : Bix → Prop) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) :
    QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn x k =
      QCRem.zR F par' γ L e r (ownAt F γ L e x) cn x k := by
  unfold QCRem.zR
  rw [piM_base, ← mixProv_true (framesR F par' γ L e r (ownAt F γ L e x) cn x) (ownAt F γ L e x),
    runR_freeze]

/-- **The frozen frame of a birth at the frames `π x x` of the own provider** is the rule applied to the
slices of the birth matrix of the all-frozen run at `x`. -/
theorem frame_own (T : Bix → Prop) (cn : TabMode) (x : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) :
    piM F par' γ L e r T (ownAt F γ L e) cn x x (k, (birthsAt (decH r.1) k).get τ₀.1) =
      BHFibers.controlled (clip L (tB τ₀)) (fun e' => (F.D L).U (clip L (tB τ₀))
        (BHFibers.slice (clip L (tB τ₀))
          (Kb F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀) e')) := by
  show _ = sRot (F.Pr γ (ofBox e x)) (F.D L)
    (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn x k)
    (tC τ₀) (tB τ₀)
  rw [zR_frz_own, piM_base]
  rfl

/-- A canonical rule gives a canonical frame on every Hermitian block. -/
theorem canonAt_of_canon {D : Diag L} (hD : QPGauge.Canon D) (Q : Finset (Fin L))
    (A : BHFibers.Block Q) (hA : A.IsHermitian) : CanonAt (D.U Q A).val A := by
  unfold CanonAt
  rw [QUGaugeBorel.eig_of hA]
  exact hD Q A hA

/-- **(Q2) The exact clause at `z = x`.** At the frames `π x x` of the own provider, a canonical rule and a
mode off at the core, every table atom of the core reads `lamD` at `x`. -/
theorem read_x_eq_lamD (hD : QPGauge.Canon (F.D L)) (T : Bix → Prop) (cn : TabMode) (x : coords e → ℝ)
    {k : ℕ} (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (ox : OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ S')
    (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T (ownAt F γ L e) cn x x)).aIdx)
    (hj₀ : TabOf ((stF F par' γ L e r cn x (piM F par' γ L e r T (ownAt F γ L e) cn x x)).atom j₀)
      (clip L (tB τ₀))) :
    dd ((stF F par' γ L e r cn x (piM F par' γ L e r T (ownAt F γ L e) cn x x)).atom j₀).op
        (labL r.2.2.1) (labL r.2.2.2) =
      QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn x k τ₀ := by
  rw [read_off F par' γ L e r _ cn x hk τ₀ h₀ hlast ox _ (frame_own F par' γ L e r T cn x τ₀) huv j₀ hj₀,
    lamD_off F par' γ L e r _ cn x τ₀ ox hQ hS huv]
  exact frd_canon (canonAt_of_canon L hD _ _ (Ab_herm F par' γ L e r _ cn x τ₀)) _ _

/-! ## 5. The replacement leaf and `QFEtEng.CoreDefect` -/

/-- **LEAF (homogeneity defect of the core's birth slice at frozen frames).** For every radial pair of `D`
there is a real shift `c` with `‖A_y − u A_x − c‖ ≤ Σ_{c'∈S} b c' |x c'| |u − 1|`, where `A_z` is the slice at
the row's context of the birth matrix of the core in the all-frozen run at `z` with the frames `π x x` of the
own provider (`A_x` is the run's own birth slice at `x`). -/
def BirthHomDefect (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e)) (cn : TabMode)
    {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (b : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∃ c : ℝ,
    ‖Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ -
        (u : ℂ) • Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ -
        (c : ℂ) • 1‖ ≤ ∑ c' ∈ S, b c' * (|x c'| * |u - 1|)

/-- **(Q4) `QFEtEng.CoreDefect` at a mode off at the core, from the homogeneity defect of the birth slice**,
with `β0 = 4 b`. Hypotheses: a canonical rule; `k < jOf`, `hlast`; `clip L B ⊆ S' ⊆ clip L S`; labels equal
off the block; `OffAt` at both samples of every pair. -/
theorem coreDefect_of_homDefect (hD : QPGauge.Canon (F.D L)) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hx : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ S')
    (hy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ S')
    {b : coords e → ℝ} (hhom : BirthHomDefect F par' γ L e r T D S cn τ₀ b) :
    QFEtEng.CoreDefect F par' γ L e r T D S (ownAt F γ L e) cn τ₀ (fun c => 4 * b c) := by
  intro x hxD u hu hux E j₀ hj₀
  obtain ⟨c, hc⟩ := hhom x hxD u hu hux
  have hcan := canonAt_of_canon L hD (clip L (tB τ₀))
    (Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀)
    (Ab_herm F par' γ L e r _ cn x τ₀)
  refine (defect_pair F par' γ L e r _ cn x (dil S u x) hk τ₀ h₀ hlast hQ hS huv (hx x hxD u hu hux)
    (hy x hxD u hu hux) _ (frame_own F par' γ L e r T cn x τ₀) hcan E j₀ hj₀ hu c).trans ?_
  calc 4 * ‖Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ -
          (u : ℂ) • Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ -
          (c : ℂ) • 1‖ ≤ 4 * ∑ c' ∈ S, b c' * (|x c'| * |u - 1|) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = ∑ c' ∈ S, 4 * b c' * (|x c'| * |u - 1|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Exact homogeneity up to a scalar gives the exact form** (`β0 = 0`): if at every pair the birth slice at
`y` (frozen frames) is `u` times the one at `x` plus a real scalar, the core defect vanishes. -/
theorem coreDefect_of_hom (hD : QPGauge.Canon (F.D L)) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hx : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ S')
    (hy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ S')
    (hhom : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∃ c : ℝ,
      Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ =
        (u : ℂ) • Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ +
          (c : ℂ) • 1) :
    QFEtEng.CoreDefect F par' γ L e r T D S (ownAt F γ L e) cn τ₀ (fun _ => 0) := by
  have hb : BirthHomDefect F par' γ L e r T D S cn τ₀ (fun _ => 0) := by
    intro x hxD u hu hux
    obtain ⟨c, hc⟩ := hhom x hxD u hu hux
    refine ⟨c, ?_⟩
    rw [hc, add_sub_cancel_left, sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ => by rw [zero_mul]
  have h := coreDefect_of_homDefect F par' γ L e r hD T D S cn hk τ₀ h₀ hlast hQ hS huv hx hy hb
  have e0 : (fun _ : coords e => 4 * (0 : ℝ)) = fun _ => 0 := funext fun _ => mul_zero 4
  rw [e0] at h
  exact h

/-- **The core table exists at the row's clock at a mode off at the core** (`QFEtEng.CoreAtS`), from `OffAt`
at the base sample of every pair. -/
theorem coreAtS_off (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)}
    (hx : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r (piM F par' γ L e r T Rx cn x x) cn x τ₀ S') :
    QFEtEng.CoreAtS F par' γ L e r T D S Rx cn τ₀ := by
  intro x hxD u hu hux
  obtain ⟨j₀, ht, -⟩ := coreTab_off F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x hk τ₀
    h₀ hlast (hx x hxD u hu hux).sep (hx x hxD u hu hux).frm (hx x hxD u hu hux).cellK
  exact ⟨j₀, ht⟩

end Row2

/-- The rule of `F3g` is canonical (`QPDFull.Dfull`). -/
theorem canon_F3g (Crec : QRPC.ConstRec) (P : DisorderLaw) (q : QXFinal3.Par) (L : ℕ) :
    QPGauge.Canon ((QXFinal3.F3g Crec P q).D L) :=
  QPDFull.Dfull_canon L

/-! ### Consumer check (Q5) -/

section Consumer
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **Consumer check: the table need of the frozen engine at tables off.** `QFEtEng.needTRd_of_eng` accepts
`coreDefect_of_homDefect` (at `cn := fun _ _ => false`, `β0 = 4 b`), and `CoreAtS` is `coreAtS_off`. -/
example (n : ℕ) (r : RowKey'') (hD : QPGauge.Canon (F.D L)) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) {k : ℕ} (hk : k < jOf F.par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ)
    {W ε us : ℝ} {φ : coords e → Fin L → ℝ} {b βT βFT : coords e → ℝ}
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hx : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r.1 (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) x τ₀ S')
    (hy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r.1 (piM F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) (dil S u x) τ₀ S')
    (hhom : BirthHomDefect F par' γ L e r.1 T D S (fun _ _ => false) τ₀ b)
    (heng : QFEtEng.EngTy F par' γ L e n r T D S (ownAt F γ L e) (fun _ _ => false) W ε us φ)
    (hsec : QFEtEng.TRSecL F par' γ L e r.1 T D S (ownAt F γ L e) (fun _ _ => false) τ₀ m W ε us φ βT)
    (hsum : ∀ c ∈ S, 4 * b c + βT c ≤ βFT c) :
    QFEtEng.NeedTRd F par' γ L e r.1 T D S (ownAt F γ L e) (fun _ _ => false) τ₀ m βFT :=
  QFEtEng.needTRd_of_eng n r T D S _ _ τ₀ m heng
    (coreAtS_off F par' γ L e r.1 T D S _ _ hk τ₀ rfl hlast hx)
    (coreDefect_of_homDefect F par' γ L e r.1 hD T D S _ hk τ₀ rfl hlast hQ hS huv hx hy hhom) hsec hsum

end Consumer

section Scale
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **LEAF (free-scale form).** For every radial pair of `D` there are a scale `v > 0` and a real shift `c`
with `‖A_y − v A_x − c‖ ≤ Σ_{c'∈S} b c' |x c'| |u − 1|`. `BirthHomDefect` is the case `v = u`; at a point whose
`S`-coordinates all vanish (`y = x` for every `u`) the case `v = u` asks `(1 − u) A_x` to be scalar, the
free-scale form asks nothing there (`v = 1`). -/
def BirthScaleDefect (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e)) (cn : TabMode)
    {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (b : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∃ v : ℝ, 0 < v ∧ ∃ c : ℝ,
    ‖Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ -
        (v : ℂ) • Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ -
        (c : ℂ) • 1‖ ≤ ∑ c' ∈ S, b c' * (|x c'| * |u - 1|)

theorem birthScale_of_hom {T : Bix → Prop} {D : Set (coords e → ℝ)} {S : Finset (coords e)}
    {cn : TabMode} {k : ℕ} {τ₀ : TIx L (birthsAt (decH r.1) k)} {b : coords e → ℝ}
    (h : BirthHomDefect F par' γ L e r T D S cn τ₀ b) :
    BirthScaleDefect F par' γ L e r T D S cn τ₀ b := fun x hx u hu hux =>
  ⟨u, hu, h x hx u hu hux⟩

/-- **The form `v = u` constrains the domain.** If `BirthHomDefect` holds on `D`, then at every point of `D`
whose `S`-coordinates all vanish the birth slice of the core is a real scalar matrix (there `dil S u x = x` for
every `u`, and the leaf at `u = 2` reads `‖A_x − 2 A_x − c‖ ≤ 0`). The free-scale form has no such
consequence. -/
theorem scalar_of_birthHom_null {T : Bix → Prop} {D : Set (coords e → ℝ)} {S : Finset (coords e)}
    {cn : TabMode} {k : ℕ} {τ₀ : TIx L (birthsAt (decH r.1) k)} {b : coords e → ℝ}
    (h : BirthHomDefect F par' γ L e r T D S cn τ₀ b) {x : coords e → ℝ} (hx : x ∈ D)
    (h0 : ∀ c' ∈ S, x c' = 0) :
    ∃ c : ℝ, Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ = (c : ℂ) • 1 := by
  have hd : dil S 2 x = x := by
    funext k'
    by_cases hk : k' ∈ S
    · simp [dil, hk, h0 k' hk]
    · simp [dil, hk]
  obtain ⟨c, hc⟩ := h x hx 2 (by norm_num) (by rw [hd]; exact hx)
  rw [hd] at hc
  have hz : ∑ c' ∈ S, b c' * (|x c'| * |(2 : ℝ) - 1|) = 0 :=
    Finset.sum_eq_zero fun c' hc' => by rw [h0 c' hc', abs_zero, zero_mul, mul_zero]
  rw [hz] at hc
  have h1 := norm_le_zero_iff.1 hc
  have e1 : Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ -
      ((2 : ℝ) : ℂ) • Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ -
      (c : ℂ) • (1 : BHFibers.Block (clip L (tB τ₀))) =
      -(Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ + (c : ℂ) • 1) := by
    push_cast
    rw [two_smul]
    abel
  rw [e1, neg_eq_zero] at h1
  refine ⟨-c, ?_⟩
  rw [eq_neg_of_add_eq_zero_left h1, Complex.ofReal_neg, neg_smul]

/-- **`QFEtEng.CoreDefect` from the free-scale leaf**, `β0 = 4 b`. The case `v = 1` is the form a two-sample
invariant of the assigned items gives (the plain movement `‖A_y − A_x‖` of the birth slice). -/
theorem coreDefect_of_scale (hD : QPGauge.Canon (F.D L)) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (cn : TabMode) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (h₀ : cn k ((birthsAt (decH r.1) k).get τ₀.1) = false)
    (hlast : ∀ k', k < k' → k' < jOf F.par e → ∀ b ∈ birthsAt (decH r.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1) k).get τ₀.1).2.2)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hx : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ S')
    (hy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ S')
    {b : coords e → ℝ} (hsc : BirthScaleDefect F par' γ L e r T D S cn τ₀ b) :
    QFEtEng.CoreDefect F par' γ L e r T D S (ownAt F γ L e) cn τ₀ (fun c => 4 * b c) := by
  intro x hxD u hu hux E j₀ hj₀
  obtain ⟨v, hv, c, hc⟩ := hsc x hxD u hu hux
  have hcan := canonAt_of_canon L hD (clip L (tB τ₀))
    (Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀)
    (Ab_herm F par' γ L e r _ cn x τ₀)
  refine (defect_pair F par' γ L e r _ cn x (dil S u x) hk τ₀ h₀ hlast hQ hS huv (hx x hxD u hu hux)
    (hy x hxD u hu hux) _ (frame_own F par' γ L e r T cn x τ₀) hcan E j₀ hj₀ hv c).trans ?_
  calc 4 * ‖Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn (dil S u x) τ₀ -
          (v : ℂ) • Ab F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn x τ₀ -
          (c : ℂ) • 1‖ ≤ 4 * ∑ c' ∈ S, b c' * (|x c'| * |u - 1|) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = ∑ c' ∈ S, 4 * b c' * (|x c'| * |u - 1|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

end Scale

/-! ### Consumer check at the row of record -/

section Core
open QUGCbStmt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Consumer check at the row of record (tables off, own provider, `D*`, `F3g`).**
`QFEtEng.coreDisjunct_R3_eng` with its hypotheses `hcore` (`CoreAtS`) and `hdef` (`CoreDefect`) replaced by
`coreAtS_off` and `coreDefect_of_homDefect` (`β0 = 4 b`): the core-row disjunct of `QFTyITop.RadDLeaf` from
the frozen engine, the sector interfaces, `OffAt` at both samples of every radial pair of `D*`, and the leaf
`BirthHomDefect`. Every other input is `coreDisjunct_R3_eng`'s, verbatim. -/
theorem coreDisjunct_R3_off {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hs : QFTyIR3.StripNeedC Crec P)
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
    (T : Bix → Prop) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ b βT βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hlam : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀)
    -- the high positive half from the frozen engine
    {We εe ue Cte : ℝ} {φe : coords e → Fin L → ℝ} (hWe : 0 ≤ We) (hεe : 0 ≤ εe)
    (hengHP : QFEtEng.EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) We εe ue φe)
    (hsecHP : HPSecEnv (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m We εe ue Cte φe βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    -- the table half from the frozen engine
    {Wt εt ut : ℝ} {φt : coords e → Fin L → ℝ}
    (hengTR : QFEtEng.EngTy (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) Wt εt ut φt)
    (hlast : ∀ k', k < k' → k' < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e → ∀ b' ∈ birthsAt (decH r.1.1) k',
      Disjoint (clip L (tB τ₀)) (clip L b'.2.1))
    {S' : Finset (Fin L)} (hQ : clip L (tB τ₀) ⊆ S')
    (hS : S' ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (hx : ∀ x ∈ (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r), ∀ u : ℝ, 0 < u →
      dil M.S u x ∈ (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) →
      OffAt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) x τ₀ S')
    (hy : ∀ x ∈ (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r), ∀ u : ℝ, 0 < u →
      dil M.S u x ∈ (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) →
      OffAt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (piM (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) x x)
        (fun _ _ => false) (dil M.S u x) τ₀ S')
    (hhom : BirthHomDefect (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S (fun _ _ => false) τ₀ b)
    (hsecTR : QFEtEng.TRSecL (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ m Wt εt ut φt βT)
    (hsum : ∀ c ∈ M.S, 4 * b c + βT c ≤ βFT c)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m)) :
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  QFEtEng.coreDisjunct_R3_eng hγ hneC hs M T τ₀ m βF β₁ (fun c => 4 * b c) βT βFT β₂ hW hε hk huv hBS huv' hTT
    hlam hWe hεe hengHP hsecHP hinv hd hend hprod hclos hengTR
    (coreAtS_off _ _ γ L e r.1 T _ M.S _ _ hk τ₀ rfl hlast hx)
    (coreDefect_of_homDefect _ _ γ L e r.1 (canon_F3g Crec P QUConst.qStar L) T _ M.S _ hk τ₀ rfl hlast hQ hS
      huv hx hy hhom)
    hsecTR hsum hlamS hwL hprod₂ hclos₂ β_nonneg budget

end Core

/-! ## 6. Frame locality from (BL) at the base sample -/

section Frm
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The register of the step of a clock is the same for every provider, table mode and sample.** -/
theorem regC_point (R1 R2 : Prov L) (cn1 cn2 : TabMode) (x y : coords e → ℝ) (k : ℕ) :
    regC F par' γ L e r R1 cn1 x k = regC F par' γ L e r R2 cn2 y k := by
  have h := QPD7.wRunR_kF par' par' (WT F par' γ (ofBox e x)) (WT F par' γ (ofBox e y)) rfl R1 R2 cn1 cn2
    (ofBox e x) (ofBox e y) 0 0
    (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L (F.plus L))
    I1Geom.reg0 (decH r.1) rfl k
  have e1 : (runR F par' γ L e r R1 cn1 x k).Y.st.k = (runR F par' γ L e r R2 cn2 y k).Y.st.k := h.1
  have e2 : (runR F par' γ L e r R1 cn1 x k).F = (runR F par' γ L e r R2 cn2 y k).F := h.2
  show cc (commitBs (cfg (WT F par' γ (ofBox e x)).par (runR F par' γ L e r R1 cn1 x k).Y.st.k)
      (runR F par' γ L e r R1 cn1 x k).F (birthsAt (decH r.1) k)) =
    cc (commitBs (cfg (WT F par' γ (ofBox e y)).par (runR F par' γ L e r R2 cn2 y k).Y.st.k)
      (runR F par' γ L e r R2 cn2 y k).F (birthsAt (decH r.1) k))
  rw [e1, e2]
  rfl

/-- **Frame locality at the base sample from (BL)**: at the frames `π x x` of the own provider, the frames of
the births of clock `k` are supported on their new cells when the births of that clock are local in the own
run at `x`. -/
theorem frmLoc_own (T : Bix → Prop) (cn : TabMode) (x : coords e → ℝ) (k : ℕ)
    (hl : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r (ownAt F γ L e x) cn x k)
      (regC F par' γ L e r (ownAt F γ L e x) cn x k) (birthsAt (decH r.1) k)) :
    FrmLoc (regC F par' γ L e r (ownAt F γ L e x) cn x k) (birthsAt (decH r.1) k)
      (fun i => piM F par' γ L e r T (ownAt F γ L e) cn x x (k, (birthsAt (decH r.1) k).get i)) := by
  intro τ
  obtain ⟨hcl, hK⟩ := hl τ
  have hs := I1VFrame.sRot_supp (F.Pr γ (ofBox e x)) (F.D L)
    (QCRem.zR F par' γ L e r (ownAt F γ L e x) cn x k) hcl hK
  show MFI.SupportedOn _
    (piM F par' γ L e r T (ownAt F γ L e) cn x x (k, (birthsAt (decH r.1) k).get τ.1)).val
  rw [piM_base]
  exact hs

/-- **Frame locality at every sample of the all-frozen run** (frames `π x x` of the own provider), from (BL)
of the clock in the own run at `x`: the field `frm` of `OffAt` at `z = x` and at `z = y`. -/
theorem frmLoc_point (T : Bix → Prop) (cn : TabMode) (x z : coords e → ℝ) (k : ℕ)
    (hl : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r (ownAt F γ L e x) cn x k)
      (regC F par' γ L e r (ownAt F γ L e x) cn x k) (birthsAt (decH r.1) k)) :
    FrmLoc (regC F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn z k)
      (birthsAt (decH r.1) k)
      (fun i => piM F par' γ L e r T (ownAt F γ L e) cn x x (k, (birthsAt (decH r.1) k).get i)) := by
  rw [← regC_point F par' γ L e r (ownAt F γ L e x) _ cn cn x z k]
  exact frmLoc_own F par' γ L e r T cn x k hl

/-- **`OffAt` at a sample `z` of the all-frozen run** (frames `π x x` of the own provider) from: (BL) of the
core's clock in the own run at `x`, (BS) at the core's step of the frozen run at `z`, and the support of the
birth matrix of the core at `z` on a set `S'` inside the new cell of the core. -/
theorem offAt_of_BL (T : Bix → Prop) (cn : TabMode) (x z : coords e → ℝ) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) {S' : Finset (Fin L)}
    (hl : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (QCRem.zR F par' γ L e r (ownAt F γ L e x) cn x k)
      (regC F par' γ L e r (ownAt F γ L e x) cn x k) (birthsAt (decH r.1) k))
    (hs : I1VFrame.BirthSep (F.Pr γ (ofBox e z))
      (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn z k)
      (regC F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn z k) (birthsAt (decH r.1) k))
    (hK : MFI.SupportedOn S' (Kb F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn z τ₀))
    (hcell : S' ⊆ (sPart L (regC F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn z k)).cell
      (sCell (regC F par' γ L e r (frzProv (piM F par' γ L e r T (ownAt F γ L e) cn x x)) cn z k) (birthsAt (decH r.1) k) τ₀)) :
    OffAt F par' γ L e r (piM F par' γ L e r T (ownAt F γ L e) cn x x) cn z τ₀ S' :=
  ⟨hs, frmLoc_point F par' γ L e r T cn x z k hl, hK.mono hcell, hK⟩

end Frm

end QFEtOff
