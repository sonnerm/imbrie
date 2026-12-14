import imbrie.QUFinQIn
import imbrie.QCCert
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QPRLKRow
import imbrie.QXFinal3

/-! # QUFinQ · the current conditional theorem, recombined: no `reach`, Type II at QULt's families,
Type I later clocks in CERTIFICATE form, `bx` abstract

Round of 2026-12-08 00:25, worker `QUCore`, block C2 (`UP_BRIEF2.md`). Log: `QU_FINQ_log.md`.

Inputs: QULr's audited assembly `QULr.RemainingNowPBr` (fields `opIn`, `opInF`, `t2`, `dr_route`, `bx`; no
`reach`), QULt's Type II root locality at QULk's families with gate depth `gdB` (`QULt.t2_rl_F3L` from the
class STEP `ClsStepB`), and the second reviewer's certificate form (`QCCert.Remaining3Cert`,
`qaStatement_of_remaining3Cert`, `rows_of_late`, `rowsLate_of_rad`).

* **`RemainingNowQ P`**: `opIn`, `opInF` (QULr's, verbatim), `t2s` (QULt's class step at `(0, 4000)`:
  the field of `QULt.RemainingNowPT`, which has no reach in it), `rows_late` (a transversality certificate
  for every witnessed row of a later clock: exactly the hypothesis `rows_late` of
  `QCCert.qaStatement_of_lateCerts`), `bx` (abstract).
* **`qaStatement_of_remainingNowQ : RemainingNowQ P → QAStatement P`**, through `toRemaining3Cert`
  (`prin`, `gate` from the two operator clauses the way `QULr.toRemaining3Br` gets them; `t2_rl` from
  `QULt.t2_rl_F3L`; the first clock inside `QCCert.rows_of_late`).
* **`remainingNowQ_of_PBr`**: `QULr.RemainingNowPBr P` and QULt's Type II field give `RemainingNowQ P`: the
  old field `dr_route` yields the certificates (`QXFinal3.t1Hyp … .row`), so the new structure asks no more
  than the old one on the Type I side.
* **`rowsLate_F3_of_rad`**: `rows_late` at a coupling from `prin`, `gate` and two-point radial row data on a
  family of domains (`QCCert.rowsLate_of_rad`); `rowsLate_of_opIn_rad`: with `prin`, `gate` from the operator
  clauses. **`RemainingNowQR P`** (the radial form: `opIn`, `opInF`, `t2s`, `bx`, and per coupling a family of
  domains with `hwit`, `meas`, `rad`) and `RemainingNowQR.toQ`, `qaStatement_of_remainingNowQR`: the open
  Type I later-clock mathematics is exactly `hwit`, `meas`, `rad`.
* `price_of_rows_late` (vacuity check): the certificate field commits to the Type I price of every
  later-clock row.
* Type II in split form: **`RemainingNowQA P`** (`t2p` the class pass, `t2i` the ATOMS-ONLY post-pass inputs
  `QUFinQ.ClsInBA`), `RemainingNowQA.toQ`, `qaStatement_of_remainingNowQA`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QXFinal QXFinal2

namespace QUFinQ
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3

/-! ## 1. The structure and the theorem -/

/-- **The final input at `qStar`, recombined**: the two operator clauses, the Type II class step at QULk's
families, a transversality certificate for every witnessed later-clock row, `bx`. -/
structure RemainingNowQ (P : DisorderLaw) : Prop where
  /-- shared: the operator clause of the local completed run (rule `F.D L`), clocks `< N` -/
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  /-- Type I only: the operator clause of the local formal run, clocks `< j` -/
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  /-- Type II root locality: the class STEP at QULk's families with gate depth `gdB` (QULt) -/
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- Type I, later clocks: a transversality certificate (free domain and function) for every witnessed
  row with `jOf ≠ 0` -/
  rows_late : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n))
  /-- Type II: upstream's `bx` field, abstract -/
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

section Thm
variable {P : DisorderLaw}

/-- **`prin ∧ gate` from the two operator clauses** (QULr's route: Type I at gate depth `gdB`,
`c_p = 4000`, `r0 = 0`; the reach of atoms proved, the pending records through (G4)). -/
theorem t1Cons_of_opIn
    (opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N →
      ∀ t < N,
        QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  QULr.t1Cons_of_resBA P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => QULr.t1ResBA_of_opIn hγ (opIn γ hγ) (opInF γ hγ)

/-- **`QCCert.Remaining3Cert P qStar` from `RemainingNowQ P`.** -/
theorem toRemaining3Cert (h : RemainingNowQ P) : QCCert.Remaining3Cert P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, h.bx,
    QULt.t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) h.t2s,
    fun γ hγ => QCCert.rows_of_late P hγ (t1Cons_of_opIn h.opIn h.opInF γ hγ).1
      (t1Cons_of_opIn h.opIn h.opInF γ hγ).2 (h.rows_late γ hγ)⟩

end Thm

/-- **`QAStatement P` from `RemainingNowQ P`**: no `reach`, Type II at QULt's families, the later clocks of
Type I in certificate form. -/
theorem qaStatement_of_remainingNowQ (P : DisorderLaw) (h : RemainingNowQ P) :
    ImbrieModel.QAStatement P :=
  QCCert.qaStatement_of_remaining3Cert P (toRemaining3Cert h)

/-! ## 2. The comparison with the audited assembly -/

/-- **`QULr.RemainingNowPBr P` and QULt's Type II class step give `RemainingNowQ P`.** The old field
`dr_route` yields a certificate for every witnessed row (`QXFinal3.t1Hyp`), so the certificate field asks no
more than the frozen route did; the Type II field is QULt's (the old `t2`, at QULd's families, is not used). -/
theorem remainingNowQ_of_PBr {P : DisorderLaw} (h : QULr.RemainingNowPBr P)
    (ht2 : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000) : RemainingNowQ P :=
  ⟨h.opIn, h.opInF, ht2,
    fun γ hγ L e n r hr _ => (QXFinal3.t1Hyp (QULr.toRemaining3Br h) γ hγ).row L e n r hr, h.bx⟩

/-! ## 3. The later-clock certificates from radial data on a family of domains -/

/-- **`rows_late` at a coupling from two-point radial row data** on a family of domains `D L e n r`
containing the witnesses' coordinates with measurable windows (`QCCert.rowsLate_of_rad` at `F3 P qStar`,
`K1`). -/
theorem rowsLate_F3_of_rad {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (prin : PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (gate : QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (D : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → Set (coords e → ℝ))
    (hwit : ∀ L e n (r : RowKey''), jOf (F3 P QUConst.qStar).par e ≠ 0 →
      ∀ ω ∈ rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        QPT2Moment.sample (coords e) ω ∈ D L e n r)
    (meas : ∀ L e n (r : RowKey''), jOf (F3 P QUConst.qStar).par e ≠ 0 → MeasurableSet
      {x | x ∈ D L e n r ∧ |Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r x - 0| ≤
        tI (F3 P QUConst.qStar) γ n})
    (rad : ∀ L e n (r : RowKey''),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e (D L e n r)
          (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n (D L e n r)
          (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))) :
    ∀ L e n (r : RowKey''),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n)) :=
  QCCert.rowsLate_of_rad K1 rfl (eps_X hγ).1 (eps_X hγ).2 (QPDRAe.κB_F3_nonneg P _)
    (QPDRAe.qm_F3_pos P _) prin (QPRLVGate.tests_of gate) D hwit meas rad

/-- **The final input in RADIAL form**: the two operator clauses, the Type II class step, `bx`, and for every
coupling a family of domains with the witnesses' coordinates in them (`hwit`), measurable windows (`meas`)
and two-point radial row data, free or core (`rad`). The open Type I later-clock mathematics is exactly the
field `late`. -/
structure RemainingNowQR (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- Type I, later clocks, radial form on a family of domains -/
  late : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ∃ D : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → Set (coords e → ℝ),
      (∀ L e n (r : RowKey''), jOf (F3 P QUConst.qStar).par e ≠ 0 →
        ∀ ω ∈ rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
          QPT2Moment.sample (coords e) ω ∈ D L e n r) ∧
      (∀ L e n (r : RowKey''), jOf (F3 P QUConst.qStar).par e ≠ 0 → MeasurableSet
        {x | x ∈ D L e n r ∧ |Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r x - 0| ≤
          tI (F3 P QUConst.qStar) γ n}) ∧
      ∀ L e n (r : RowKey''),
        (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
        jOf (F3 P QUConst.qStar).par e ≠ 0 →
        Nonempty (QCPair.FreeRowRad e (D L e n r)
            (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
          Nonempty (QCPair.CoreRowRad (F3 P QUConst.qStar) γ e n (D L e n r)
            (Fr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

/-- The radial form gives the certificate form. -/
theorem RemainingNowQR.toQ {P : DisorderLaw} (h : RemainingNowQR P) : RemainingNowQ P :=
  ⟨h.opIn, h.opInF, h.t2s,
    fun γ hγ => by
      obtain ⟨D, hwit, meas, rad⟩ := h.late γ hγ
      exact rowsLate_F3_of_rad hγ (t1Cons_of_opIn h.opIn h.opInF γ hγ).1
        (t1Cons_of_opIn h.opIn h.opInF γ hγ).2 D hwit meas rad,
    h.bx⟩

/-- **`QAStatement P` from the radial form.** -/
theorem qaStatement_of_remainingNowQR (P : DisorderLaw) (h : RemainingNowQR P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowQ P h.toQ

/-! ## 4. Type II in split form, with the atoms-only post-pass inputs -/

/-- **`RemainingNowQ` with the Type II class step split** into the class PASS (`t2p`, QULt's `ClsPassB`) and
the ATOMS-ONLY post-pass inputs (`t2i`, `QUFinQ.ClsInBA`: agreement on `Kg`, reach of the atoms of `Km` in
`Kg`, (G4) on the class formal state, the two outer supports). -/
structure RemainingNowQA (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  t2p : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULt.ClsPassB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  t2i : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ClsInBA (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  rows_late : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3 P QUConst.qStar).par e ≠ 0 →
    Nonempty (RowCert (coords e) (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (tI (F3 P QUConst.qStar) γ n) (slopeI (F3 P QUConst.qStar) K1 γ n))
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

theorem RemainingNowQA.toQ {P : DisorderLaw} (h : RemainingNowQA P) : RemainingNowQ P :=
  ⟨h.opIn, h.opInF,
    fun γ hγ => clsStepB_of_inA P QUConst.qStar hγ (by norm_num) (by norm_num) (by norm_num)
      (h.t2p γ hγ) (h.t2i γ hγ),
    h.rows_late, h.bx⟩

/-- **`QAStatement P` from the split form with atoms-only Type II inputs.** -/
theorem qaStatement_of_remainingNowQA (P : DisorderLaw) (h : RemainingNowQA P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowQ P h.toQ

/-! ## 5. Vacuity: the certificate field is a price bound for every later-clock row -/

/-- **What the field `rows_late` commits to**: every witnessed row of a later clock has the Type I price
`law (rowEv'' …) ≤ |T| (2ρ₀)^{|T|} · 2 t_I / s_I` (`QPT1PriceRow.law_le_of_cert`). A certificate with a thin
domain or a degenerate function still pays this bound, so the field cannot be met by a trivial witness unless
the row event itself has that small probability. -/
theorem price_of_rows_late {P : DisorderLaw} (h : RemainingNowQ P) {γ : ℝ}
    (hγ : (F3 P QUConst.qStar).InRange γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (h0 : jOf (F3 P QUConst.qStar).par e ≠ 0) (hs : 0 < slopeI (F3 P QUConst.qStar) K1 γ n) :
    law P (rowEv'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r) ≤
      ENNReal.ofReal ((coords e).card * (2 * (P.densityBound : ℝ)) ^ (coords e).card *
        (2 * tI (F3 P QUConst.qStar) γ n / slopeI (F3 P QUConst.qStar) K1 γ n)) := by
  obtain ⟨c⟩ := h.rows_late γ hγ L e n r hr h0
  exact law_le_of_cert P hs c

end QUFinQ
