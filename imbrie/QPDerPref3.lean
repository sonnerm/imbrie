import imbrie.QPDerPref
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDerFd

/-! # QPDerPref3 · `PrefDer` at a hard pivot at `F3` from the jet inventory (package DER-PREF)

The numbers of `F3 P q = FX ρ₀ ε_x`: `χ = Cutoff.witness` (`|χ| ≤ 1`, `|χ'| ≤ 64`), `τ₀ = τT ρ₀`,
`κ_pre = κT`, `ε = epsOf γ ≤ εb ≤ ePre`, `|γ_run| = ε^{162}`, `K = 39`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPT1Price QPRLT1

namespace QPDerPref3

/-- **The jet inventory at every row and every point of the product domain of `F`** (the only
input beyond the fixed numbers): `QPDerJet.JetStmt` with `C₀ = 1`, `C₁ = 64`. -/
def JetAll (F : QPRun.RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (z : coords e → ℝ), z ∈ QPDR.Prod (QPDRA.Ar (F.n γ).τ0 e r) →
    QPDerJet.JetStmt L (PX.SB.K (F.P γ)) (F.P γ).χ (F.n γ) 1 64 (F.n γ).τ0 e z d hd (maskL e r)
      (F.P γ).γ

/-- **`PrefDer` at a hard pivot of `F3`** from the jet inventory. -/
theorem prefDer_F3_of_jet {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hJ : JetAll (QXFinal3.F3 P q) γ)
    (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e) (hdh : ((d : ℕ) : ℤ) ∈ r.2.1) :
    QUPreAe.PrefDer (QXFinal3.F3 P q) γ L e r d hd := by
  have hr := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  refine QPDerPref.prefDer_of_jet_gen (QXFinal3.F3 P q) γ L e r d hd hdQ hdh
    (fun z hz => hJ L e r d hd z hz) (QPConstEx.τT_pos _)
    ((QPConstEx.τT_le _).trans (by norm_num)) hr.1
    (hr.2.le.trans (QPConstEx.εb_le_ePre _)) (QPConstEx.κT_pos.le) ?_ ?_ ?_ ?_ ?_
  · show QPConstEx.κT ≤ 1
    unfold QPConstEx.κT; norm_num
  · show |(QPConstEx.PT (QPConstEx.epsOf γ)).γ| = QPConstEx.epsOf γ ^ (162 : ℝ)
    have h := QPConstEx.PT_coupling γ
    change (QPConstEx.PT (QPConstEx.epsOf γ)).γ = |γ| at h
    rw [h, abs_abs, QPConstEx.epsOf_pow]
  · exact QPConstEx.K_PT _
  · exact QPDerFd.witness_le_one
  · exact QPDerFd.witness_deriv_le

/-- The labels of a witnessed first-clock row differ at some site (a fact about the witnesses of
`rowBase''`, not about the prefix: `QUPreAe.freeRowAe_clock0` needs it for `a_abs`; it is not
derivable from the definition of `rowBase''` without knowing that the principal's booking lies in
`Q`). It is used here only to name the pivot. -/
def LabDiff (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey''),
    (QPRLK.rowBase'' F par' γ L e n r).Nonempty → jOf F.par e = 0 →
      ∃ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d

/-- **The hypothesis `hpre` of `QUPreAe.dr_F3_of_clock0`** from the jet inventory (and the
existence of a differing label site, `LabDiff`). -/
theorem hpre_of_jet {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hJ : JetAll (QXFinal3.F3 P q) γ)
    (hlab : LabDiff (QXFinal3.F3 P q) q.par1 γ) :
    ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e = 0 →
      (∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d → ((d : ℕ) : ℤ) ∈ r.1.2.1) →
      ∃ (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e),
        (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧
          QUPreAe.PrefDer (QXFinal3.F3 P q) γ L e r.1 d hd := by
  intro L e n r hne h0 hall
  obtain ⟨d, hdd⟩ := hlab L e n r hne h0
  have hdQ := QUPreAe.pivot_resBox hne hdd
  exact ⟨d, resBox_subset_box e hdQ, hdd,
    prefDer_F3_of_jet hγ hJ L e r.1 d _ hdQ (hall d hdd)⟩

/-- **`QUPreAe.dr_F3_of_clock0` with `hpre` discharged by the jet inventory.** -/
theorem dr_F3_clock0_of_jet {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hJ : JetAll (QXFinal3.F3 P q) γ)
    (hlab : LabDiff (QXFinal3.F3 P q) q.par1 γ)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3 P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3 P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1 :=
  QUPreAe.dr_F3_of_clock0 hγ (hpre_of_jet hγ hJ hlab) hlate

end QPDerPref3

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPDerPref3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem prefDer_F3_of_jetg {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hJ : JetAll (QXFinal3.F3g Crec P q) γ)
    (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdQ : ((d : ℕ) : ℤ) ∈ QPT1Def.resBox e) (hdh : ((d : ℕ) : ℤ) ∈ r.2.1) :
    QUPreAe.PrefDer (QXFinal3.F3g Crec P q) γ L e r d hd := by
  have hr := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  refine QPDerPref.prefDer_of_jet_gen (QXFinal3.F3g Crec P q) γ L e r d hd hdQ hdh
    (fun z hz => hJ L e r d hd z hz) (QPConstEx.τT_pos _)
    ((QPConstEx.τT_le _).trans (by norm_num)) hr.1
    (hr.2.le.trans (QPConstEx.εb_le_ePre _)) (QPConstEx.κT_pos.le) ?_ ?_ ?_ ?_ ?_
  · show QPConstEx.κT ≤ 1
    unfold QPConstEx.κT; norm_num
  · show |(QPConstEx.PT (QPConstEx.epsOf γ)).γ| = QPConstEx.epsOf γ ^ (162 : ℝ)
    have h := QPConstEx.PT_coupling γ
    change (QPConstEx.PT (QPConstEx.epsOf γ)).γ = |γ| at h
    rw [h, abs_abs, QPConstEx.epsOf_pow]
  · exact QPConstEx.K_PT _
  · exact QPDerFd.witness_le_one
  · exact QPDerFd.witness_deriv_le

theorem hpre_of_jetg {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hJ : JetAll (QXFinal3.F3g Crec P q) γ)
    (hlab : LabDiff (QXFinal3.F3g Crec P q) q.par1 γ) :
    ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3g Crec P q).par e = 0 →
      (∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d → ((d : ℕ) : ℤ) ∈ r.1.2.1) →
      ∃ (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e),
        (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧
          QUPreAe.PrefDer (QXFinal3.F3g Crec P q) γ L e r.1 d hd := by
  intro L e n r hne h0 hall
  obtain ⟨d, hdd⟩ := hlab L e n r hne h0
  have hdQ := QUPreAe.pivot_resBox hne hdd
  exact ⟨d, resBox_subset_box e hdQ, hdd,
    prefDer_F3_of_jetg hγ hJ L e r.1 d _ hdQ (hall d hdd)⟩

theorem dr_F3_clock0_of_jetg {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ) (hJ : JetAll (QXFinal3.F3g Crec P q) γ)
    (hlab : LabDiff (QXFinal3.F3g Crec P q) q.par1 γ)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3g Crec P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3g Crec P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3g Crec P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3g Crec P q) q.par1 γ QXFinal2.K1 :=
  QUPreAe.dr_F3_of_clock0g hγ (hpre_of_jetg hγ hJ hlab) hlate

end QPDerPref3
