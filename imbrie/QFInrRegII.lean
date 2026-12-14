import imbrie.QFInrRegDef
import imbrie.QRM12ZL
import imbrie.I1OpRun
import imbrie.QPBXTCCert
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPFRow
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QXFinal3

/-! # QFInrRegII · the register data of a Type II class run, proved at `F3g`

Inert lead (Opus), round 3, worker `inr-r3-regII`. New file; nothing existing is edited.
Log: `QF_INR_regII.md`. Statement: `QFInrRegDef.RegRecII` (FROZEN, not changed).

At a record class `c = recC … pv keep τ` the history is the restriction `c.hist = (rHY …).restrict (QIv key)`
(`QRM12ZL.locData_recC`) of the admissible actual history (`QPBX.adm_rHY`), with no before-cut, so every field
holds at every clock (the bound `N ≤ j + 1` is not used). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPFRow I1OpRun
open QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC QPBXTCCert QXFinal3

namespace QFInrRegII

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- The cone-demoted row of the record class (the row of `RegRecII`). -/
abbrev RC (P : DisorderLaw) (q : Par) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool)
    (τ : CLEx L) (sp : ℕ → ℝ) (h : KRow) : FormalRow :=
  QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L (key (F3g Crec P q) γ ω L j i)
    (recC (F3g Crec P q) γ L ω j i pv keep τ) h

/-- **The history of a record class is the restriction of an admissible history.** -/
theorem hist_restrict (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hcap : CapFail (F3g Crec P q) γ L ω j i t)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L) :
    ∃ H : I1Hist.Hist, I1Geom.Adm (F3g Crec P q).par H ∧
      (recC (F3g Crec P q) γ L ω j i pv keep τ).hist = H.restrict (QIv (key (F3g Crec P q) γ ω L j i)) := by
  have hleg := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hleg hcap.1 L j
  refine ⟨_, (I1HistAdm.adm_of_FH hA).1, ?_⟩
  exact (QRM12ZL.locData_recC (F3g Crec P q) γ L ω j i pv keep τ).1


/-! ## 1. Generic facts of the restriction of an admissible history -/

section Restr
variable {par : PP.RegParams} {H : I1Hist.Hist}

theorem restrict_sub (Q : PP.Iv) : ∀ β ∈ H.restrict Q, β ∈ H := fun _ hβ => List.mem_of_mem_filter hβ

theorem sep_restrict (hA : I1Geom.Adm par H) (Q : PP.Iv) : QUGSep.SepList (H.restrict Q) :=
  (QUGSep.sepList_of_adm hA).filter _

theorem fReg_cells (hA : I1Geom.Adm par H) (Q : PP.Iv) (t : ℕ) :
    (I1Geom.fReg par (H.restrict Q) t).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  rw [(I1HistLoc.fReg_restrict hA Q t).2]
  exact (I1Geom.fwf hA t).cells_disjoint.filter _

theorem clockH_restrict (hA : I1Geom.Adm par H) (Q : PP.Iv) (t : ℕ) :
    I1TStep.ClockH (I1Geom.fReg par (H.restrict Q) t) (birthsAt (H.restrict Q) t) := by
  have hC := I1TAdm.clockH_of_adm hA t
  have hsep := sep_restrict hA Q
  have hb : ∀ {q : PP.Iv × PP.Iv × PP.Iv}, q ∈ birthsAt (H.restrict Q) t → q ∈ birthsAt H t := by
    intro q hq
    obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
    exact I1TAdm.mem_birthsAt.2 ⟨β, restrict_sub Q β hβ, hk, rfl⟩
  have hcore : ∀ Pc ∈ (I1Geom.fReg par (H.restrict Q) t).cores, Pc ∈ (I1Geom.fReg par H t).cores := by
    intro Pc hPc
    rw [(I1HistLoc.fReg_restrict hA Q t).1] at hPc
    exact (List.mem_filter.1 hPc).1
  refine ⟨fun q hq => hC.BS q (hb hq), ?_,
    fun q hq Pc hPc hm => hC.absorb q (hb hq) Pc (hcore Pc hPc) hm,
    fun q hq Pc hPc hm => hC.gsub q (hb hq) Pc (hcore Pc hPc) hm,
    fun Pc hPc => hC.K3 Pc (hcore Pc hPc), ?_⟩
  · intro i i' hii'
    set l := (H.restrict Q).filter (fun β => decide (β.k = t)) with hl
    have hbs : birthsAt (H.restrict Q) t = l.map (fun β => (β.C, β.B, β.S)) := rfl
    have hlen : (birthsAt (H.restrict Q) t).length = l.length := by rw [hbs, List.length_map]
    have hnd : l.Nodup := hsep.nodup.filter _
    have hget : ∀ x : Fin (birthsAt (H.restrict Q) t).length, (birthsAt (H.restrict Q) t).get x =
        (fun β : I1Geom.BirthRec => (β.C, β.B, β.S)) (l[x.1]'(hlen ▸ x.2)) := by
      intro x
      rw [List.get_eq_getElem]
      simp only [hbs, List.getElem_map]
    rw [hget i, hget i']
    have hm : ∀ x : Fin (birthsAt (H.restrict Q) t).length,
        l[x.1]'(hlen ▸ x.2) ∈ H.restrict Q ∧ (l[x.1]'(hlen ▸ x.2)).k = t := by
      intro x
      have h1 : l[x.1]'(hlen ▸ x.2) ∈ (H.restrict Q).filter (fun β => decide (β.k = t)) :=
        List.getElem_mem _
      rw [List.mem_filter, decide_eq_true_iff] at h1
      exact h1
    have hne : l[i.1]'(hlen ▸ i.2) ≠ l[i'.1]'(hlen ▸ i'.2) := by
      intro h
      apply hii'
      exact Fin.ext ((hnd.getElem_inj_iff).mp h)
    exact hsep.apart _ (hm i).1 _ (hm i').1 hne ((hm i).2.trans (hm i').2.symm)
  · show (I1Geom.fReg par (H.restrict Q) t).cores.Pairwise fun P Q => ¬ P.iv.Meets Q.iv
    rw [(I1HistLoc.fReg_restrict hA Q t).1]
    exact hC.regDisj.filter _

theorem inj_restrict {L : ℕ} (hA : I1Geom.Adm par H) (Q : PP.Iv) (k : ℕ) :
    Function.Injective
      (PX.FH.oCell (L := L) ((H.restrict Q).trips k)
        (FH.fRegFrom (FH.FPar.ofReg par).a (FH.Reg.cc I1Geom.reg0) (H.restrict Q) (k + 1))) :=
  QUZ.C.cellInj_of_hist (sep_restrict hA Q) (fun β hβ => (hA.2.2 β (restrict_sub Q β hβ)).BS)
    (QUGSep.cells_pairwise_up hA (hA.1.filter _) (sep_restrict hA Q) (restrict_sub Q)
      (fun r hr r' hr' => QUGSep.restrict_up Q H r hr r' hr' (k + 1)))
    (fun β hβ hβk => QUGSep.guard_mem_cells _ (hA.1.filter _) (sep_restrict hA Q) hβ
      (by omega))

end Restr


/-! ## 2. The eight fields at the cone-demoted row of a record class -/

section Fields
variable (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
  (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
  (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx) (hcap : CapFail (F3g Crec P q) γ L ω j i t)
  (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L) (sp : ℕ → ℝ) (h : KRow)
  (y : crd (QuC (key (F3g Crec P q) γ ω L j i)) → ℝ) (N : ℕ) (hN : N ≤ j + 1)
include hγ hcap

theorem regII_hL : 0 < (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).L :=
  (((St (F3g Crec P q) γ ω L j).ord.entry i).anchor.pos)

theorem regII_start :
    GF.StartM (W (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h) y).P
      (start (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h) y) I1Geom.reg0 :=
  QUSur.startM_free (QUDRFin.legal_F3g P q hγ) _ _ _ _ _

theorem regII_valid : (W (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h) y).P.Valid :=
  PX.SH.withRq_valid (F3g Crec P q).bp (QUDRFin.legal_F3g P q hγ).valid

theorem regII_hs : (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).hist.Pairwise
    (fun β β' => β.k ≤ β'.k) := by
  obtain ⟨H, hG, he⟩ := hist_restrict P q hγ i hcap pv keep τ
  show (recC (F3g Crec P q) γ L ω j i pv keep τ).hist.Pairwise _
  rw [he]
  exact hG.1.filter _

theorem regII_hA : ∀ β ∈ (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).hist,
    β.C.Sub β.B ∧ β.B.Sub β.S := by
  obtain ⟨H, hG, he⟩ := hist_restrict P q hγ i hcap pv keep τ
  intro β hβ
  have hβ' : β ∈ (recC (F3g Crec P q) γ L ω j i pv keep τ).hist := hβ
  rw [he] at hβ'
  have hr := hG.2.2 β (restrict_sub _ β hβ')
  exact ⟨hr.CB, hr.BS⟩

theorem regII_hfd : ∀ j' ≤ N, (I1Geom.fReg (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).F.par
    (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).hist j').cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
  obtain ⟨H, hG, he⟩ := hist_restrict P q hγ i hcap pv keep τ
  intro j' _
  show (I1Geom.fReg (F3g Crec P q).par (recC (F3g Crec P q) γ L ω j i pv keep τ).hist j').cells.Pairwise _
  rw [he]
  exact fReg_cells hG _ j'

theorem regII_hck : ∀ j' < N, I1TStep.ClockH
    (I1Geom.fReg (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).F.par
      (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).hist j')
    (birthsAt (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).hist j') := by
  obtain ⟨H, hG, he⟩ := hist_restrict P q hγ i hcap pv keep τ
  intro j' _
  show I1TStep.ClockH (I1Geom.fReg (F3g Crec P q).par
    (recC (F3g Crec P q) γ L ω j i pv keep τ).hist j')
    (birthsAt (recC (F3g Crec P q) γ L ω j i pv keep τ).hist j')
  rw [he]
  exact clockH_restrict hG _ j'

theorem regII_inj : ∀ j' < N, Function.Injective
    (PX.FH.oCell (L := (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).L)
      ((RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).hist.trips j')
      (FH.fRegFrom (FH.FPar.ofReg (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).F.par).a
        (FH.Reg.cc I1Geom.reg0) (RC (Crec := Crec) P q γ L ω j i pv keep τ sp h).hist (j' + 1))) := by
  obtain ⟨H, hG, he⟩ := hist_restrict P q hγ i hcap pv keep τ
  intro j' _
  show Function.Injective (PX.FH.oCell (L := L)
    (PX.FH.Hist.trips (recC (F3g Crec P q) γ L ω j i pv keep τ).hist j')
    (FH.fRegFrom (FH.FPar.ofReg (F3g Crec P q).par).a (FH.Reg.cc I1Geom.reg0)
      (recC (F3g Crec P q) γ L ω j i pv keep τ).hist (j' + 1)))
  rw [he]
  exact inj_restrict hG _ j'

end Fields

/-- **`RegRecII` at `F3g`** (assembly of the eight fields). -/
theorem regRecII_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) : QFInrRegDef.RegRecII (Crec := Crec) P q γ := by
  intro L ω j i t hcap pv keep τ sp h y N hN
  exact ⟨regII_hL P q hγ L ω j i t hcap pv keep τ sp h, regII_start P q hγ L ω j i t hcap pv keep τ sp h y,
    regII_valid P q hγ L ω j i t hcap pv keep τ sp h y, regII_hs P q hγ L ω j i t hcap pv keep τ sp h,
    regII_hA P q hγ L ω j i t hcap pv keep τ sp h, regII_hfd P q hγ L ω j i t hcap pv keep τ sp h N,
    regII_hck P q hγ L ω j i t hcap pv keep τ sp h N, regII_inj P q hγ L ω j i t hcap pv keep τ sp h N⟩

end QFInrRegII
