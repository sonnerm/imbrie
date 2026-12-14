import imbrie.QPD4Cov
import imbrie.QPRun
import imbrie.QPRaise
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceCount
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QCIso
import imbrie.QXFinal3

/-! # QPD4Wit · D4 repair, witness side: `WitAgree` at canonical witnesses

REPAIR (labelled; nothing existing is changed).

* `rowBaseC''`: the witnesses of a row of the new catalogue whose history and mask are the rule's own
  (`QPD4.hR … j`, `SB.mask`); `rowBaseC_sub`: it lies in `rowBase''`.
* `WitAgreeC`: `QCDom.WitAgree` with `rowBase''` replaced by `rowBaseC''` (same body).
* **`witAgreeC_qStar`**: `WitAgreeC` at `F3 P qStar` from the two operator clauses and the repaired
  `CanonLowC` (port of `QUDom.witAgree_qStar`); with `QPD4.canonLowC_iff_R3` the only input left beyond the
  operator clauses is (R3) (`LowPendIn`, D5) at canonical witnesses.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.RS QPRun QPRaise QPT1Def

namespace QPD4
open QPT1Price QPT1PriceCount QPRLT1 QPRLK QCIso QXFinal3

/-- **REPAIR. The canonical witnesses of a row** of the new catalogue. -/
def rowBaseC'' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Set Disorder :=
  {ω | AJGood.UnitBox ω ∧ ∃ j,
    GF.AdmC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0
      (hR F γ ω L j) ∧
    BirthTestsIn F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) e ∧
    (F.P γ).a (j + 1) = CD.scale e ∧ locKey (Qiv e) (j + 1) (hR F γ ω L j) = r.1.1 ∧
    maskQ e (SB.mask (F.n γ) ω) = r.1.2.1 ∧
    PrincipalK'' F γ ω e n (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).Y.st
      (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).F r.1.2.2.1 r.1.2.2.2 r.2}

theorem rowBaseC_sub (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : rowBaseC'' F par' γ L e n r ⊆ rowBase'' F par' γ L e n r := by
  rintro ω ⟨hu, j, hA, hB, hj, hk, hm, hp⟩
  exact ⟨hu, hR F γ ω L j, SB.mask (F.n γ) ω, hA, rfl, hB, j, hj, hk, hm, hp⟩

/-- **REPAIR. Agreement at canonical witnesses** (`QCDom.WitAgree` on `rowBaseC''`). -/
structure WitAgreeC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Prop where
  agree : ∀ ω ∈ rowBaseC'' F par' γ L e n r, ∀ k, k < jOf F.par e → ∃ j,
    (∀ b ∈ QCDom.testedAt F γ L e r k, b ∈ births (F.logAt γ ω L (j + 1))) ∧
    (QCDom.zOwn F par' γ L e r (QPT2Moment.sample (coords e) ω) k).st.k = (passZ F γ ω L j).st.k ∧
    PendAgree (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) (passZ F γ ω L j)
      (QCDom.zOwn F par' γ L e r (QPT2Moment.sample (coords e) ω) k) (QCDom.testedAt F γ L e r k)

/-- `WitAgree` gives the repaired statement. -/
theorem witAgreeC_of {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (h : QCDom.WitAgree F par' γ L e n r) : WitAgreeC F par' γ L e n r :=
  ⟨fun ω hω => h.agree ω (rowBaseC_sub F par' γ L e n r hω)⟩

/-- **The canonical rows cover the canonical base** (port of `QPRLK.baseI_subset_rows''`): together with
`typeIC_cover`, every Type I failure lies in a canonical row event (non-vacuity of `rowBaseC''`). -/
theorem baseIC_subset_rowsC'' {F : RuleFam} {par' : I1FRun.Params} {γ C θ0 β' : ℝ}
    {K : Count.Consts} (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hτ : 0 < F.bp.τ0)
    (hϑ : ∀ s, s ≤ 1 / 4 → par'.ϑ s = 1) (L : ℕ) (e : CD.Key) (n : ℕ) :
    baseIC F par' γ L e n ⊆ ⋃ r ∈ keys'' F e, rowBaseC'' F par' γ L e n r := by
  rintro ω ⟨hu, j, hj, i, hi, hg, hlo, hhi, u, v, huv, hoff, hlt⟩
  have hW := rowWit_canon (L := L) h hτ hϑ hu j hj ∅ ∅
  have hj' : F.par.a (j + 1) = CD.scale e := (h.sched.a _).symm.trans hj
  have hJ := jOf_eq hj'
  refine Set.mem_iUnion₂.mpr ⟨((locKey (Qiv e) (j + 1) (hR F γ ω L j), maskQ e (SB.mask (F.n γ) ω),
    labSet e u, labSet e v),
    bookZ (runT F par' γ L ω (SB.mask (F.n γ) ω) (hR F γ ω L j) j).Y.st i), ?_,
    ⟨hu, j, hW.2.1, hW.2.2.2.1, hj, rfl, rfl, i, hi, hg, hlo, hhi, rfl, u, v, huv, hoff, hlt, rfl,
      rfl⟩⟩
  simp only [keys'', keys, Finset.mem_product, Finset.mem_powerset]
  refine ⟨⟨?_, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _⟩,
    bookZ_sub_resBox hlo hhi⟩
  rw [hJ]
  exact locKey_mem hW.2.1

section Star
variable {P : DisorderLaw} {γ : ℝ}

/-- **`WitAgreeC` at `F3 P qStar` from the two operator clauses and the repaired `CanonLowC`.** -/
theorem witAgreeC_qStar (hγ : (F3 P QUConst.qStar).InRange γ)
    (opIn : ∀ L e r x N, QUFinP.LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (opInF : ∀ L e r ω H μ j,
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
        QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
          (QPT2Moment.sample (coords e) ω) t)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (hL : 0 < L) (hc : CanonLowC P γ L e r) :
    WitAgreeC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r := by
  refine ⟨fun ω hω k hk => ?_⟩
  obtain ⟨hu, j, hA, hB, hj, hkey, hm, -⟩ := hω
  have hW : RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 ω
      (hR (F3 P QUConst.qStar) γ ω L j) (SB.mask ((F3 P QUConst.qStar).n γ) ω) j :=
    ⟨hu, hA, rfl, hB, hj, hkey, hm⟩
  have hjo : jOf (F3 P QUConst.qStar).par e = j :=
    QUSur.jOf_wit (QXFinal.legal_X P.densityBound hγ) hW
  have hkj : k < j := by rw [← hjo]; exact hk
  obtain ⟨j', hsub, hcan, hlow⟩ := hc ω _ _ j ⟨hW, j, le_rfl, rfl⟩ k hkj
  have hloc := QUDom.locEq_wit_loc hγ opIn opInF hW hL (Nat.lt_succ_of_lt hkj)
  have hag := QUDom.locEq_canon_own (r := r) hcan hloc
  refine ⟨j', hsub, ?_, QUDom.pendAgree_of_locEq hag hlow⟩
  obtain ⟨e', -⟩ := hag
  exact e'.k_eq

end Star

end QPD4
