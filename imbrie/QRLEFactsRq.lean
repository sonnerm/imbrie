import imbrie.QRLEFactsLeft
import imbrie.QPD3Res
import imbrie.QRLEFactsPad
import imbrie.I1RLDefs
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRM11L

/-! # QRLEFactsRq · RQ (`HLFRqStmt`) at every record class

Both sides of the statement are class runs (same history, two disorders). The state of each run is coherent
with the register `fReg F.par c.hist j`, whose cells are a sub-list of the cells of the full register
(`QPD3.fReg_res`), so its window collar is contained in the collar for the full register, which carries the
(U) bound (`I1Geom.formal_U`). Hence the window box of a principal booked in `Km j` lies in `bbox b` (with its
left bond) as soon as the named arithmetic `RqArith` holds; `AgreeRd` then gives equal radii.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop I1RLDefs QRM11L

/-- Site bounds from membership in a box about `bS` (needs `0 ≤ bS.hi`). -/
theorem ball_site_bounds {L : ℕ} {bS : PP.Iv} {r : ℕ} {x : Fin L} (hh : 0 ≤ bS.hi)
    (hx : ((x : ℕ) : ℤ) ∈ (boxOf 0 L bS r).sites) :
    bS.lo - r ≤ ((x : ℕ) : ℤ) ∧ ((x : ℕ) : ℤ) ≤ bS.hi + r := by
  have hb := bS.le
  have hxL := x.2
  have hx0 : (0 : ℤ) ≤ ((x : ℕ) : ℤ) := Int.natCast_nonneg _
  have hxL' : ((x : ℕ) : ℤ) < L := by exact_mod_cast hxL
  simp only [boxOf, absIv, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad,
    Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc] at hx
  omega

/-- **The window box of a booked set lies in the box about `bS`, with its left bond.** -/
theorem box_in_bbox {L : ℕ} {cells cells' : List PP.Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ c ∈ cells', c ∈ cells) {C : ℝ}
    (hU : ∀ J : PP.Iv, PP.UnionOfCells cells J → (J.len : ℝ) ≤ 4 / 3 * ((PP.qcount cells J : ℝ) + C))
    {S : Finset (Fin L)} (hS : S.Nonempty) {bS : PP.Iv} (hh : 0 ≤ bS.hi) {r R n rr Wd : ℕ}
    (hSr : ∀ i ∈ S, ((i : ℕ) : ℤ) ∈ (boxOf 0 L bS r).sites)
    (hW : 4 / 3 * ((n : ℝ) + 1 + C) ≤ (Wd : ℝ) + 1) (har : r + Wd + rr + 1 ≤ R) :
    (boxOf 0 L (PP.preimage cells' (PX.RS.ivOf S) n) rr).sites ⊆ (boxOf 0 L bS R).sites ∧
      ((boxOf 0 L (PP.preimage cells' (PX.RS.ivOf S) n) rr).lo - 1 ∈ (boxOf 0 L bS R).sites ∨
        (boxOf 0 L (PP.preimage cells' (PX.RS.ivOf S) n) rr).lo = 0) := by
  obtain ⟨z, hzS, hIlo⟩ : ∃ z ∈ S, (PX.RS.ivOf S).lo = ((z : ℕ) : ℤ) :=
    ⟨S.min' hS, Finset.min'_mem S hS, by unfold PX.RS.ivOf; simp only [hS, ↓reduceDIte]⟩
  obtain ⟨w, hwS, hIhi⟩ : ∃ w ∈ S, (PX.RS.ivOf S).hi = ((w : ℕ) : ℤ) :=
    ⟨S.max' hS, Finset.max'_mem S hS, by unfold PX.RS.ivOf; simp only [hS, ↓reduceDIte]⟩
  have hz := ball_site_bounds hh (hSr z hzS)
  have hw := ball_site_bounds hh (hSr w hwS)
  have hzL : ((z : ℕ) : ℤ) < L := by exact_mod_cast z.2
  have hz0 : (0 : ℤ) ≤ ((z : ℕ) : ℤ) := Int.natCast_nonneg _
  have hzw : (PX.RS.ivOf S).lo ≤ (PX.RS.ivOf S).hi := (PX.RS.ivOf S).le
  have hcl := QULq.collarL_len hd hU (PX.RS.ivOf S) n
  have hcr := QULq.collarR_len hd hU (PX.RS.ivOf S) n
  have hsb := QUSur.preimage_sub hd hsub (PX.RS.ivOf S) n
  have hlo' := QULq.preimage_lo_le (cells := cells') (PX.RS.ivOf S) n
  have hhi' := QULq.le_preimage_hi (cells := cells') (PX.RS.ivOf S) n
  have hL1 : (PX.RS.ivOf S).lo - (PP.preimage cells (PX.RS.ivOf S) n).lo ≤ (Wd : ℤ) := by
    have h : (((PX.RS.ivOf S).lo - (PP.preimage cells (PX.RS.ivOf S) n).lo : ℤ) : ℝ) ≤ ((Wd : ℤ) : ℝ) := by
      push_cast at hcl ⊢
      linarith
    exact_mod_cast h
  have hR1 : (PP.preimage cells (PX.RS.ivOf S) n).hi - (PX.RS.ivOf S).hi ≤ (Wd : ℤ) := by
    have h : (((PP.preimage cells (PX.RS.ivOf S) n).hi - (PX.RS.ivOf S).hi : ℤ) : ℝ) ≤ ((Wd : ℤ) : ℝ) := by
      push_cast at hcr ⊢
      linarith
    exact_mod_cast h
  obtain ⟨hs1, hs2⟩ := hsb
  have hpre := (PP.preimage cells' (PX.RS.ivOf S) n).le
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [boxOf, absIv, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad,
      Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi,
      Finset.mem_Icc] at hx ⊢
    omega
  · simp only [boxOf, absIv, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad,
      Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi,
      Finset.mem_Icc]
    omega


/-- **The window collar arithmetic (named hypothesis).** For a birth `b` and a clock `j ≤ b.k` there is a
collar bound `Wd` for the `12 a_{j+1}`-collar under (U), with the radius of the pass ball about `b.S`, the collar,
and the window padding (plus one for the left bond) inside the birth box of `b`. -/
def RqArith (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (b : PX.FH.BirthRec) (j : ℕ), j ≤ b.k → ∃ Wd : ℕ,
    4 / 3 * (((12 * (F.P γ).a (j + 1) : ℕ) : ℝ) + 1 + F.par.G * F.par.a (j + 1) / F.par.qm) ≤ (Wd : ℝ) + 1 ∧
      rKm F γ b j + Wd + (reach F.bp (F.P γ) (j + 1) + 1) + 1 ≤ padB F γ (b.k + 1)

/-- The window factor is the radius of the box read from a register coherent with the state. -/
theorem rq_eq_rad (F : RuleFam) (γ : ℝ) {L : ℕ} (ω : Disorder) {Y : GState L} {R : PP.Reg}
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hp : PCoh Y.st R) (i : Y.st.ord.idx) :
    (F.Pr γ ω).rq L Y.st.part (Y.st.ord.entry i).book Y.st.k =
      rad ω (boxOf 0 L (PP.preimage R.cells (PX.RS.ivOf (Y.st.part.phys (Y.st.ord.entry i).book))
        (12 * (F.P γ).a Y.st.k)) (reach F.bp (F.P γ) Y.st.k + 1)) := by
  show rad ω (RT.boxP F.bp (F.P γ) 0 L Y.st.part (Y.st.ord.entry i).book Y.st.k) = _
  rw [RT.boxP_eq_boxG (bp := F.bp) (P := F.P γ) (o := 0) hd hp i]
  rfl

section Core
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C' θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}

/-- **RQ for the class run along a restriction of an admissible history**, at two arbitrary disorders. -/
theorem rq_cls (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (Q : PP.Iv)
    {L : ℕ} {e : CD.Key} {c : T2Class} (hH : c.hist = PX.FH.Hist.restrict Q H) (har : RqArith F γ)
    (b : PX.FH.BirthRec) (hh : 0 ≤ b.S.hi) :
    ∀ ω ω' : Disorder, AgreeRd F γ L b ω ω' → ∀ j ≤ b.k,
    ∀ (el : LocIso (KR F γ L b j) (rS T F γ L e c ω j).Y (rS T F γ L e c ω' j).Y)
      (g : OSub (KR F γ L b j) (rS T F γ L e c ω j).Y),
      (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book ⊆ KmR F γ L b j →
      (WT F T.fp γ ω').P.rq L (rS T F γ L e c ω' j).Y.st.part
          ((rS T F γ L e c ω' j).Y.st.ord.entry (el.eo g).1).book (rS T F γ L e c ω' j).Y.st.k =
        (WT F T.fp γ ω).P.rq L (rS T F γ L e c ω j).Y.st.part
          ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book (rS T F γ L e c ω j).Y.st.k := by
  intro ω ω' hag j hj el g hg
  have hAd := QPD3.adm_res hA
  have hM : ∀ ω'' : Disorder, GF.RunM T.fp (WT F T.fp γ ω'') (F.D L) ω'' 0 (startD T F γ L e c ω'')
      I1Geom.reg0 c.hist j := fun ω'' =>
    QUGCeRoster.runM_of_reg (PX.SJ.withRq_valid F.bp (F.P γ) ω'' 0 hL.valid)
      (QUSur.startM_free hL ω'' (maskFn (Qu e) c) ω'' 0 (F.plus L))
      (by rw [hH]; exact QULt.restrict_sorted hA Q)
      (by rw [hH]; exact fun β hβ => ⟨(hA.recs β (QULt.mem_of_restrict hβ)).CB,
        (hA.recs β (QULt.mem_of_restrict hβ)).BS⟩) j
      (fun t' _ => by rw [hH]; exact QPD3.cells_res hA Q t')
      (fun t' _ => by rw [hH]; exact QPD3.clockH_res hA Q t') j le_rfl
  have e1 : ∀ ω'' : Disorder, rS T F γ L e c ω'' j = runD T F γ L e c ω'' j :=
    fun ω'' => run_mSide T F γ L e c ω'' j
  have hk : ∀ ω'' : Disorder, (rS T F γ L e c ω'' j).Y.st.k = j + 1 := fun ω'' => by
    rw [e1]; exact (hM ω'').k
  have hpc : ∀ ω'' : Disorder, PCoh (rS T F γ L e c ω'' j).Y.st (I1Geom.fReg F.par c.hist j) :=
    fun ω'' => by
      rw [e1]
      have h := hM ω''
      have h2 := h.pcoh
      rw [h.F] at h2
      exact h2
  have hanc : ∀ ω'' : Disorder, ∀ i, ((rS T F γ L e c ω'' j).Y.st.ord.entry i).anchor ∈
      (rS T F γ L e c ω'' j).Y.st.part.phys ((rS T F γ L e c ω'' j).Y.st.ord.entry i).book :=
    fun ω'' => by
      have key : ∀ (X X' : I1WRun.WSt L), X = X' →
          (∀ i, (X.Y.st.ord.entry i).anchor ∈ X.Y.st.part.phys (X.Y.st.ord.entry i).book) →
          ∀ i, (X'.Y.st.ord.entry i).anchor ∈ X'.Y.st.part.phys (X'.Y.st.ord.entry i).book := by
        intro X X' h
        subst h
        exact id
      exact key _ _ (e1 ω'').symm (fun i => (hM ω'').roster.st.ordAnc i)
  have hd : (I1Geom.fReg F.par c.hist j).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hH]; exact QPD3.cells_res hA Q j
  have hbk := rq_eq_rad F γ ω' hd (hpc ω') (el.eo g).1
  have hbk0 := rq_eq_rad F γ ω hd (hpc ω) g.1
  obtain ⟨Wd, hW, har'⟩ := har b j hj
  have hS : ((rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book).Nonempty :=
    ⟨_, hanc ω g.1⟩
  have hSr : ∀ i ∈ (rS T F γ L e c ω j).Y.st.part.phys ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book,
      ((i : ℕ) : ℤ) ∈ (boxOf 0 L b.S (rKm F γ b j)).sites := by
    intro i hi
    have := hg hi
    simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and] at this
    have h3 := this.2.2 j le_rfl
    simpa only [ballS, Finset.mem_filter, Finset.mem_univ, true_and] using h3
  have hsubc : ∀ c' ∈ (I1Geom.fReg F.par c.hist j).cells, c' ∈ (I1Geom.fReg F.par H j).cells := by
    intro c' hc'
    rw [hH, (QPD3.fReg_res hA Q j).2] at hc'
    exact List.mem_of_mem_filter hc'
  have hdfull := (I1Geom.fwf hAd j).cells_disjoint
  have hbox := box_in_bbox (L := L) hdfull hsubc (fun J hJ => I1Geom.formal_U hAd j J hJ) hS hh
    (R := padB F γ (b.k + 1)) (n := 12 * (F.P γ).a (j + 1))
    (rr := reach F.bp (F.P γ) (j + 1) + 1) hSr hW har'
  calc (WT F T.fp γ ω').P.rq L (rS T F γ L e c ω' j).Y.st.part
          ((rS T F γ L e c ω' j).Y.st.ord.entry (el.eo g).1).book (rS T F γ L e c ω' j).Y.st.k
      = rad ω' (boxOf 0 L (PP.preimage (I1Geom.fReg F.par c.hist j).cells
          (PX.RS.ivOf ((rS T F γ L e c ω' j).Y.st.part.phys
            ((rS T F γ L e c ω' j).Y.st.ord.entry (el.eo g).1).book))
          (12 * (F.P γ).a (rS T F γ L e c ω' j).Y.st.k))
          (reach F.bp (F.P γ) (rS T F γ L e c ω' j).Y.st.k + 1)) := hbk
    _ = rad ω' (boxOf 0 L (PP.preimage (I1Geom.fReg F.par c.hist j).cells
          (PX.RS.ivOf ((rS T F γ L e c ω j).Y.st.part.phys
            ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book))
          (12 * (F.P γ).a (j + 1))) (reach F.bp (F.P γ) (j + 1) + 1)) := by
        rw [el.eo_book g, hk ω']
    _ = rad ω (boxOf 0 L (PP.preimage (I1Geom.fReg F.par c.hist j).cells
          (PX.RS.ivOf ((rS T F γ L e c ω j).Y.st.part.phys
            ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book))
          (12 * (F.P γ).a (j + 1))) (reach F.bp (F.P γ) (j + 1) + 1)) := by
        have hbb : QUBxRowsRef.bbox F γ L b.k b.S = (boxOf 0 L b.S (padB F γ (b.k + 1))).sites := rfl
        unfold rad
        refine (radius_congr_of_agreeOn (agreeOn_of (B := QUBxRowsRef.bbox F γ L b.k b.S) ?_ hag.1 hag.2
          ?_)).symm
        · rw [hbb]; exact hbox.1
        · rw [hbb]; exact hbox.2
    _ = (WT F T.fp γ ω).P.rq L (rS T F γ L e c ω j).Y.st.part
          ((rS T F γ L e c ω j).Y.st.ord.entry g.1).book (rS T F γ L e c ω j).Y.st.k := by
        have h5 := hbk0.symm
        rw [hk ω] at h5
        rw [hk ω]
        exact h5

end Core


/-- **`RQ` at every record class** from the named window arithmetic `RqArith` (no other hypothesis than
`LegalRunHyp`; GUARDLEFT is proved). -/
theorem allRec_hlfRq_of (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (har : RqArith F γ) :
    AllRec F γ cut fun L e n c => HLFRqStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P hP v bv hcore b hb hlt hsub
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh := allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep P hP v bv hcore b hb hlt hsub
  exact rq_cls (T := T) hL hA (QIv (key F γ ω L j i)) eH har b hh

/-! ## Arithmetic at the schedule `aT` -/

theorem reach_succ_aT (F : RuleFam) (γ : ℝ) (ha : (F.P γ).a = QPConstEx.aT) (hK : F.bp.Kcmp = 12145)
    (hC : F.bp.Cinv = 210) (hk0 : F.bp.k0 = 1) (m : ℕ) :
    reach F.bp (F.P γ) (m + 1 + 1) = reach F.bp (F.P γ) (m + 1) + 12358 * QPConstEx.aT (m + 1) := by
  unfold reach
  rw [ha, hk0, hC, hK, Finset.sum_Ico_succ_top (by omega)]

theorem reach_mono_aT (F : RuleFam) (γ : ℝ) (hk0 : F.bp.k0 = 1) {a b : ℕ} (h : a ≤ b) :
    reach F.bp (F.P γ) a ≤ reach F.bp (F.P γ) b := by
  unfold reach
  rw [hk0]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)

theorem rqArith_of_aT (F : RuleFam) (γ : ℝ) (ha : (F.P γ).a = QPConstEx.aT)
    (hpa : F.par.a = QPConstEx.aT) (hG : F.par.G = 216) (hq : F.par.qm = 17 / 10)
    (hK : F.bp.Kcmp = 12145) (hC : F.bp.Cinv = 210) (hk0 : F.bp.k0 = 1)
    (hg : ∀ k, QUGSep.gk F.par k = 216 * QPConstEx.aT (k + 1)) : RqArith F γ := by
  intro b j hj
  refine ⟨186 * QPConstEx.aT (j + 1) + 1, ?_, ?_⟩
  · rw [ha, hpa, hG, hq]
    have ha2 : (0 : ℝ) ≤ (QPConstEx.aT (j + 1) : ℝ) := Nat.cast_nonneg _
    push_cast
    have e7 : (216 : ℝ) * (QPConstEx.aT (j + 1) : ℝ) / (17 / 10) = 2160 / 17 * (QPConstEx.aT (j + 1) : ℝ) := by
      ring
    rw [e7]
    linarith
  · have hpB : ∀ k, padB F γ k = 12145 * QPConstEx.aT k + (reach F.bp (F.P γ) k + 210 * QPConstEx.aT k + 3) := by
      intro k
      unfold padB
      rw [ha, hK, hC]
    have hpos := QPConstEx.aT_pos
    have hmono := aT_mono_pad
    have hbk := hpB (b.k + 1)
    have hrk := reach_mono_aT F γ hk0 (show j + 1 ≤ b.k + 1 by omega)
    have hak := hmono (show j + 1 ≤ b.k + 1 by omega)
    cases j with
    | zero =>
      simp only [Nat.zero_add]
      have hr0 : reach F.bp (F.P γ) 1 = 0 := by
        unfold reach
        rw [hk0]
        simp
      have h1 : rKm F γ b 0 = padB F γ (b.k + 1) - 12145 * QPConstEx.aT 1 / 2 := by
        unfold rKm rK
        rw [ha, hK]
      rw [h1, hr0]
      have := QPConstEx.aT_one
      have hak1 := hmono (show 1 ≤ b.k + 1 by omega)
      omega
    | succ m =>
      have h1 : rKm F γ b (m + 1) = padB F γ (b.k + 1) - padB F γ (m + 1) - 216 * QPConstEx.aT (m + 1) -
          12145 * QPConstEx.aT (m + 1 + 1) / 2 := by
        unfold rKm
        show padB F γ (b.k + 1) - padB F γ (m + 1) - QUGSep.gk F.par m -
          F.bp.Kcmp * (F.P γ).a (m + 1 + 1) / 2 = _
        rw [ha, hK, hg m]
      have hpad := padArith_of_aT F γ ha hK hC hk0 hg m b.k (by omega)
      have hr := reach_succ_aT F γ ha hK hC hk0 m
      have hpm := hpB (m + 1)
      have hpm2 := hpB (m + 1 + 1)
      have hrk' := reach_mono_aT F γ hk0 (show m + 1 + 1 ≤ b.k + 1 by omega)
      have hak' := hmono (show m + 1 + 1 ≤ b.k + 1 by omega)
      have ham := hmono (show m + 1 ≤ m + 1 + 1 by omega)
      rw [hg m] at hpad
      rw [h1]
      omega

/-- **RQ at every record class of `F3g`.** -/
theorem allRec_hlfRq_F3g {Crec : QRPC.ConstRec} (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFRqStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  allRec_hlfRq_of T G C dstar cut hL
    (rqArith_of_aT _ γ rfl rfl rfl rfl rfl rfl rfl (fun k => QULd.gk_parT k))

end QRLE
