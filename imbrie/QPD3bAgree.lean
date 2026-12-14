import imbrie.QULtWin
import imbrie.QULhInd
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QLRun
import imbrie.QULtBox
import imbrie.QULtIv

/-! # QPD3bAgree · the field `agree` of `ClsInAF`: the two Type II formal runs agree on `KgT2 k` after the pass

Log: `QP_D3B_log.md`. Formal side only (identical for the filtered and the unfiltered class run).

Route (QULh's `agree_of_wide`, i.e. RLV's last step at the WIDE pair `(Kg k, K k)`): `iv k` on `K k`, `NearOK`
of both formal states at `(Kg k, K k)` (LR's `MInv.nearInv`, positive diameters `617 a_{k+1}` inside QULq's wide
margin `wide_F3B`), and RLV's `ValSt` at `(Kg k, K k)`:
* closures from the same diameters (`QULk.wideClos`); supports from the full run (`QULt.osupF`) and the formal
  atom supports both passes already carry (`PassC.val.asup'`);
* the window clause at `Kg k` (**`rqAt_T2Kg_succ`**, **`rqAt_T2Kg_zero`**): the Type II windows of QULt
  (`QULt.rqAt_T2_succ`) at `Kg` in place of `Km`. Type II needs ONE more site than Type I (the class sample reads
  the bond left of `lo e + 1` only from `ω` if the window box starts at `lo e + 2`, `QULt.rad_wC`); QULt had it
  from the `c_p a_{k+1}` between `Kg` and `Km`. At `Kg` itself it comes from the slack of QULq's depth
  `depthKg_F3B` (`≥ 213 a_{k+1}`): **`depthKg_F3B'`** (the same bound with `dKg − 1`).

Results: `depthKg_F3B'`, `rqAt_T2Kg_succ`, `rqAt_T2Kg_zero`, **`rqT2Kg_F3`**, **`agree_cls`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPD3

open ImbrieModel PX PX.PW PX.RP PX.FH PX.FC
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QPConstEx QXFinal3
open PX.LR QLRun
open QULt (Z2 KT2 KgT2)

variable {L : ℕ}

section F3
variable (P : DisorderLaw) (q : Par)

/-- **QULq's depth at `Kg (k+1)`, `gdB`, with one site to spare** (`dKg − 1` in place of `dKg`). -/
theorem depthKg_F3B' (γ : ℝ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    4 / 3 * (((12 * ((F3 P q).P γ).a (k + 1 + 1) : ℕ) : ℝ) + 1 +
        (F3 P q).par.G * (F3 P q).par.a (k + 1 + 1) / (F3 P q).par.qm) +
      ((reach (F3 P q).bp ((F3 P q).P γ) (k + 1 + 1) + 1 : ℕ) : ℝ) ≤
    ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1 : ℕ) : ℝ) + 1 := by
  have e1 : ((F3 P q).P γ).a (k + 1 + 1) = aT (k + 2) := rfl
  have e2 : (F3 P q).par.G = 216 := rfl
  have e3 : (F3 P q).par.a (k + 1 + 1) = aT (k + 2) := rfl
  have e4 : (F3 P q).par.qm = 17 / 10 := rfl
  have e5 : reach (F3 P q).bp ((F3 P q).P γ) (k + 1 + 1) = 12358 * QULk.ST (k + 1) :=
    QULk.reach_F3 P.densityBound (epsOf γ) (k + 1)
  have e6 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1 =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 2 + 186 * aT (k + 2) := by
    have h := QULq.dKg_succ_B (cp := cp) (r0 := r0) hcp' hr0 k
    have h' : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) =
        12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) := h
    omega
  rw [e1, e2, e3, e4, e5, e6, QULk.ST_succ]
  have ha1 : (0 : ℝ) ≤ (aT (k + 1) : ℝ) := Nat.cast_nonneg _
  have ha2 : (0 : ℝ) ≤ (aT (k + 2) : ℝ) := Nat.cast_nonneg _
  push_cast
  have e7 : (216 : ℝ) * (aT (k + 2) : ℝ) / (17 / 10) = 2160 / 17 * (aT (k + 2) : ℝ) := by ring
  rw [e7]
  linarith

/-- `1 ≤ dKg k` at `gdB`. -/
theorem one_le_dKg (cp r0 : ℕ) (k : ℕ) :
    1 ≤ QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB k := by
  refine le_trans ?_ (QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB k)
  rcases k with _ | k
  · show 1 ≤ 25161
    omega
  · show 1 ≤ QULk.gdT (k + 1) + 186 * aT (k + 2)
    have := aT_pos (k + 2)
    omega

/-- **The Type II windows at `Kg (k + 1)`** (history clock `k + 1 ≥ 1`), QULk's families at `gdB`, `F3`, the
class sample `ext (QuC e) ω`, any mask, the class history the restriction of the actual one (`QULt.rqAt_T2_succ`
with `Kg` in place of `Km`, depth `depthKg_F3B'`). -/
theorem rqAt_T2Kg_succ {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k : ℕ) :
    QULi.RqAt (wpar (T3 P q) (F3 P q) γ ω).P (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j (k + 1))
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' (k + 1)) := by
  subst hH'
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hd := QUGSep.cells_disjoint_adm hG (k + 1)
  have hd' := QULt.cells_cls hA (QIv e) (k + 1)
  have hne := QULt.book_neF (T := T3 P q) hL hϑ hτ hu L j (k + 1)
  have hH : FH.Hist.before (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1) =
      FH.Hist.before (FH.Hist.restrict (QIv e) (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)))
        (k + 1) := by
    rw [QULt.restrict_restrict]
  have hcm := QULi.cellsN hH (FPar.ofReg (F3 P q).par).a CC.empty (le_refl (k + 1))
  have hk1 := QULq.k_fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ)
    (SB.mask ((F3 P q).n γ) ω) ω 0 ((F3 P q).plus L) (QULg.HF (F3 P q) γ L ω j) (k + 1)
  have hdepth : 4 / 3 * (((12 * ((F3 P q).P γ).a
      (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (SB.mask ((F3 P q).n γ) ω)
        ω 0 ((F3 P q).plus L) (QULg.HF (F3 P q) γ L ω j) (k + 1)).st.k : ℕ) : ℝ) + 1 +
        (F3 P q).par.G * (F3 P q).par.a (k + 1 + 1) / (F3 P q).par.qm) +
      ((reach (F3 P q).bp ((F3 P q).P γ)
        (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ)
          (SB.mask ((F3 P q).n γ) ω) ω 0 ((F3 P q).plus L) (QULg.HF (F3 P q) γ L ω j) (k + 1)).st.k + 1 :
          ℕ) : ℝ) ≤
      ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1 : ℕ) : ℝ) + 1 := by
    rw [hk1]
    exact depthKg_F3B' P q γ hcp' hr0 k
  have hp := QULq.pcoh_fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ)
    (SB.mask ((F3 P q).n γ) ω) ω 0 ((F3 P q).plus L) (QULg.HF (F3 P q) γ L ω j) k hd
  have hp' := QULq.pcoh_fRun ((F3 P q).Pr γ (ext (QuC e) ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ)
    μ' (ext (QuC e) ω) 0 ((F3 P q).plus L) (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) k hd'
  have hD1 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1 + 1 =
      QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) := by
    have := one_le_dKg P q cp r0 (k + 1)
    omega
  have hKgi : KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1) ⊆
      QULd.inner L (QPT1Def.resBox e)
        (QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1 + 1) := by
    rw [hD1]
    exact Finset.Subset.refl _
  by_cases hclip : CD.lo e = -1
  · by_cases hsm : CD.hi e < CD.lo e + 1
    · refine QULt.rqAt_empty ?_ hne
      exact Finset.subset_empty.1 (hKgi.trans (QULt.inner_empty' hsm).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv e) →
          (d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := F3 P q) (γ := γ) (e := e)
        (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3 P q) (F3 P q) γ L ω j (k + 1))
        (Y' := Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1)
        (hKgi.trans (QULd.inner_anti (Nat.le_succ _))) hdepth hne
      exact QULt.rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · by_cases hsm : CD.hi e < CD.lo e + 2
    · refine QULt.rqAt_empty ?_ hne
      have h1 : 1 ≤ QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1 + 1 := by omega
      exact Finset.subset_empty.1 (hKgi.trans (QULt.inner_empty hclip hsm h1).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv (QULt.shiftKey e)) →
          (d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv, QULt.lo_shiftKey, QULt.hi_shiftKey] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := F3 P q) (γ := γ) (e := QULt.shiftKey e)
        (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3 P q) (F3 P q) γ L ω j (k + 1))
        (Y' := Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) - 1)
        (hKgi.trans (QULt.inner_shift hclip)) hdepth hne
      exact QULt.rqAt_of_winBoxC ω hW (by rw [QULt.lo_shiftKey]; omega) le_rfl
        (Or.inl (by rw [QULt.lo_shiftKey]))

/-- **The Type II windows at `Kg 0`** (single-site partitions; `Kg 0` lies `dKg 0 ≥ 25161` sites deep). -/
theorem rqAt_T2Kg_zero {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool}
    {H' : FH.Hist} :
    QULi.RqAt (wpar (T3 P q) (F3 P q) γ ω).P (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j 0)
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' 0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨hY, -, -, -⟩ := QUDRSupp.hyp_pr hL hu
  have hne : ∀ i, ((FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) (SB.mask ((F3 P q).n γ) ω) ω 0 L
      ((F3 P q).plus L)).st.ord.entry i).book.Nonempty :=
    fun i => ((GF.startS_fstartY hY 0 L ((F3 P q).plus L)).s.ord i).2.1
  have hd0 : 12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1) + 1 ≤
      QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0 := by
    have e0 : reach (bpT P.densityBound) (PT (epsOf γ)) 1 = 0 := by
      have := QULd.reach_bpT P.densityBound (epsOf γ) 0
      simpa using this
    have h25 : QULq.gdB 0 ≤ QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0 :=
      QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0
    have h0 : QULq.gdB 0 = 25161 := rfl
    show 12 * (PT (epsOf γ)).a 1 + (reach (bpT P.densityBound) (PT (epsOf γ)) 1 + 1) + 1 ≤ _
    rw [e0]
    show 12 * 40 + (0 + 1) + 1 ≤ _
    omega
  by_cases hclip : CD.lo e = -1
  · have hW := QULi.winBoxAt_zero (F := F3 P q) (γ := γ) (μ := SB.mask ((F3 P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := e)
      (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (QULd.inner_anti (le_trans (Nat.le_succ _) hd0) hx) y h1 h2)
    exact QULt.rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · have hW := QULi.winBoxAt_zero (F := F3 P q) (γ := γ) (μ := SB.mask ((F3 P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := QULt.shiftKey e)
      (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (QULt.inner_shift hclip (QULd.inner_anti hd0 hx)) y h1 h2)
    exact QULt.rqAt_of_winBoxC ω hW (by rw [QULt.lo_shiftKey]; omega) le_rfl
      (Or.inl (by rw [QULt.lo_shiftKey]))

/-- **The Type II windows at `Kg k`, every clock** (capped shell, class with the actual local data). -/
theorem rqT2Kg_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ) :
    QULi.RqAt (wpar (T3 P q) (F3 P q) γ ω).P
      (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j k)
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k) := by
  rcases k with _ | k
  · exact rqAt_T2Kg_zero P q hγ hf.1 c
  · exact rqAt_T2Kg_succ P q hγ hcp' hr0 hf.1 c hc.1 k

/-- **The two Type II formal runs agree on `Kg k` after the pass** (QULh's `agree_of_wide` at the wide pair
`(Kg k, K k)`), from `iv k` and the formal atom supports of both states (the fields `val.asup'` of the two
passes), any mask, the class history the restriction of the actual one. -/
theorem agree_res {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool}
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) {k : ℕ} (hkj : k ≤ j)
    (hasF : ∀ x, MFI.SupportedOn ((QULg.ZF (T3 P q) (F3 P q) γ L ω j k).st.part.phys
      ((QULg.ZF (T3 P q) (F3 P q) γ L ω j k).st.atom x).book) ((QULg.ZF (T3 P q) (F3 P q) γ L ω j k).st.atom x).op)
    (hasC : ∀ x, MFI.SupportedOn ((Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' k).st.part.phys
      ((Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' k).st.atom x).book)
      ((Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' k).st.atom x).op)
    (hiv : LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j k) (Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' k)) :
    LocEq (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' k)) := by
  have hrq : QULi.RqAt (wpar (T3 P q) (F3 P q) γ ω).P (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j k) (Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' k) := by
    rcases k with _ | k
    · exact rqAt_T2Kg_zero P q hγ hu c
    · exact rqAt_T2Kg_succ P q hγ hcp' hr0 hu c hH' k
  subst hH'
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  -- the full formal run
  have hMF := (LR.minv_run_core (QULk.lrParHyp_F3 P q γ hL ω) ((F3 P q).D L) (SB.mask ((F3 P q).n γ) ω) ω 0
    ((F3 P q).plus L) hA k).1
  have hdF : QLPass.AllDiam (617 * aT (k + 1)) (QULg.ZF (T3 P q) (F3 P q) γ L ω j k) :=
    QULk.allDiam_fRun (QULk.lrParHyp_F3 P q γ hL ω) ((F3 P q).D L) (SB.mask ((F3 P q).n γ) ω) ω 0
      ((F3 P q).plus L) hA k (QULk.cph_F3 P q γ ω k)
  -- the class formal run
  have hMC := (QULt.minv_runC hL hA (QIv e) (ext (QuC e) ω) μ' L k).1
  have hdC := QULt.allDiam_formalC (L := L) P q hL hA (QIv e) (ext (QuC e) ω) μ' k
  have hwide := QULq.wide_F3B (cp := cp) (r0 := r0) hcp' hr0 k
  have nW : I1RPPass.NearOK (wpar (T3 P q) (F3 P q) γ ω).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j k) :=
    I1RPRun.NearOK.of hMF.nearInv (QULk.widePos r0 _ _ QULq.gdB L e j hwide hdF)
  have nC : I1RPPass.NearOK (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) k) :=
    I1RPRun.NearOK.of hMC.nearInv (QULk.widePos r0 _ _ QULq.gdB L e j hwide hdC)
  exact QULh.agree_of_wide (QULh.sameMeta_Pr' (F3 P q) γ ω (ext (QuC e) ω))
    (QULk.KgT_sub_KT _ _ _ _ L e j k) nW nC
    ⟨QULi.sameVal_Pr (F3 P q) γ ω _, QULt.osupF hL hϑ hτ hu L j k hkj, hasF, hasC,
      QULk.wideClos r0 _ _ QULq.gdB L e j hwide hdF, QULk.wideClos r0 _ _ QULq.gdB L e j hwide hdC, hrq⟩
    hiv

end F3

end QPD3

/-! ## Generic siblings at F3g Crec -/

set_option linter.unusedSectionVars false

open scoped Classical
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.PW PX.RP PX.FH PX.FC
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QPConstEx QXFinal3
open PX.LR QLRun
open QULt (Z2 KT2 KgT2)
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par)
/-- Generic sibling at `F3g Crec` of `depthKg_F3B'`. -/
theorem depthKg_F3B'g (γ : ℝ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    4 / 3 * (((12 * ((F3g Crec P q).P γ).a (k + 1 + 1) : ℕ) : ℝ) + 1 +
        (F3g Crec P q).par.G * (F3g Crec P q).par.a (k + 1 + 1) / (F3g Crec P q).par.qm) +
      ((reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (k + 1 + 1) + 1 : ℕ) : ℝ) ≤
    ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1 : ℕ) : ℝ) + 1 := by
  have e1 : ((F3g Crec P q).P γ).a (k + 1 + 1) = aT (k + 2) := rfl
  have e2 : (F3g Crec P q).par.G = 216 := rfl
  have e3 : (F3g Crec P q).par.a (k + 1 + 1) = aT (k + 2) := rfl
  have e4 : (F3g Crec P q).par.qm = 17 / 10 := rfl
  have e5 : reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (k + 1 + 1) = 12358 * QULk.ST (k + 1) :=
    QULk.reach_F3 P.densityBound (epsOf γ) (k + 1)
  have e6 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1 =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 2 + 186 * aT (k + 2) := by
    have h := QULq.dKg_succ_B (cp := cp) (r0 := r0) hcp' hr0 k
    have h' : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) =
        12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) := h
    omega
  rw [e1, e2, e3, e4, e5, e6, QULk.ST_succ]
  have ha1 : (0 : ℝ) ≤ (aT (k + 1) : ℝ) := Nat.cast_nonneg _
  have ha2 : (0 : ℝ) ≤ (aT (k + 2) : ℝ) := Nat.cast_nonneg _
  push_cast
  have e7 : (216 : ℝ) * (aT (k + 2) : ℝ) / (17 / 10) = 2160 / 17 * (aT (k + 2) : ℝ) := by ring
  rw [e7]
  linarith

/-- Generic sibling at `F3g Crec` of `one_le_dKg`. -/
theorem one_le_dKgg (cp r0 : ℕ) (k : ℕ) :
    1 ≤ QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB k := by
  refine le_trans ?_ (QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB k)
  rcases k with _ | k
  · show 1 ≤ 25161
    omega
  · show 1 ≤ QULk.gdT (k + 1) + 186 * aT (k + 2)
    have := aT_pos (k + 2)
    omega

/-- Generic sibling at `F3g Crec` of `rqAt_T2Kg_succ`. -/
theorem rqAt_T2Kg_succg {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k : ℕ) :
    QULi.RqAt (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j (k + 1))
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' (k + 1)) := by
  subst hH'
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hd := QUGSep.cells_disjoint_adm hG (k + 1)
  have hd' := QULt.cells_cls hA (QIv e) (k + 1)
  have hne := QULt.book_neF (T := T3g Crec P q) hL hϑ hτ hu L j (k + 1)
  have hH : FH.Hist.before (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1) =
      FH.Hist.before (FH.Hist.restrict (QIv e) (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)))
        (k + 1) := by
    rw [QULt.restrict_restrict]
  have hcm := QULi.cellsN hH (FPar.ofReg (F3g Crec P q).par).a CC.empty (le_refl (k + 1))
  have hk1 := QULq.k_fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ)
    (SB.mask ((F3g Crec P q).n γ) ω) ω 0 ((F3g Crec P q).plus L) (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)
  have hdepth : 4 / 3 * (((12 * ((F3g Crec P q).P γ).a
      (LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) (SB.mask ((F3g Crec P q).n γ) ω)
        ω 0 ((F3g Crec P q).plus L) (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).st.k : ℕ) : ℝ) + 1 +
        (F3g Crec P q).par.G * (F3g Crec P q).par.a (k + 1 + 1) / (F3g Crec P q).par.qm) +
      ((reach (F3g Crec P q).bp ((F3g Crec P q).P γ)
        (LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ)
          (SB.mask ((F3g Crec P q).n γ) ω) ω 0 ((F3g Crec P q).plus L) (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).st.k + 1 :
          ℕ) : ℝ) ≤
      ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1 : ℕ) : ℝ) + 1 := by
    rw [hk1]
    exact depthKg_F3B'g P q γ hcp' hr0 k
  have hp := QULq.pcoh_fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ)
    (SB.mask ((F3g Crec P q).n γ) ω) ω 0 ((F3g Crec P q).plus L) (QULg.HF (F3g Crec P q) γ L ω j) k hd
  have hp' := QULq.pcoh_fRun ((F3g Crec P q).Pr γ (ext (QuC e) ω)) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ)
    μ' (ext (QuC e) ω) 0 ((F3g Crec P q).plus L) (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) k hd'
  have hD1 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1 + 1 =
      QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) := by
    have := one_le_dKgg (Crec := Crec) P q cp r0 (k + 1)
    omega
  have hKgi : KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1) ⊆
      QULd.inner L (QPT1Def.resBox e)
        (QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1 + 1) := by
    rw [hD1]
    exact Finset.Subset.refl _
  by_cases hclip : CD.lo e = -1
  · by_cases hsm : CD.hi e < CD.lo e + 1
    · refine QULt.rqAt_empty ?_ hne
      exact Finset.subset_empty.1 (hKgi.trans (QULt.inner_empty' hsm).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv e) →
          (d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := F3g Crec P q) (γ := γ) (e := e)
        (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j (k + 1))
        (Y' := Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1)
        (hKgi.trans (QULd.inner_anti (Nat.le_succ _))) hdepth hne
      exact QULt.rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · by_cases hsm : CD.hi e < CD.lo e + 2
    · refine QULt.rqAt_empty ?_ hne
      have h1 : 1 ≤ QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1 + 1 := by omega
      exact Finset.subset_empty.1 (hKgi.trans (QULt.inner_empty hclip hsm h1).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv (QULt.shiftKey e)) →
          (d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv, QULt.lo_shiftKey, QULt.hi_shiftKey] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := F3g Crec P q) (γ := γ) (e := QULt.shiftKey e)
        (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j (k + 1))
        (Y' := Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) - 1)
        (hKgi.trans (QULt.inner_shift hclip)) hdepth hne
      exact QULt.rqAt_of_winBoxC ω hW (by rw [QULt.lo_shiftKey]; omega) le_rfl
        (Or.inl (by rw [QULt.lo_shiftKey]))

/-- Generic sibling at `F3g Crec` of `rqAt_T2Kg_zero`. -/
theorem rqAt_T2Kg_zerog {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool}
    {H' : FH.Hist} :
    QULi.RqAt (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j 0)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' 0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨hY, -, -, -⟩ := QUDRSupp.hyp_pr hL hu
  have hne : ∀ i, ((FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) (SB.mask ((F3g Crec P q).n γ) ω) ω 0 L
      ((F3g Crec P q).plus L)).st.ord.entry i).book.Nonempty :=
    fun i => ((GF.startS_fstartY hY 0 L ((F3g Crec P q).plus L)).s.ord i).2.1
  have hd0 : 12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1) + 1 ≤
      QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0 := by
    have e0 : reach (bpT P.densityBound) (PT (epsOf γ)) 1 = 0 := by
      have := QULd.reach_bpT P.densityBound (epsOf γ) 0
      simpa using this
    have h25 : QULq.gdB 0 ≤ QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0 :=
      QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0
    have h0 : QULq.gdB 0 = 25161 := rfl
    show 12 * (PT (epsOf γ)).a 1 + (reach (bpT P.densityBound) (PT (epsOf γ)) 1 + 1) + 1 ≤ _
    rw [e0]
    show 12 * 40 + (0 + 1) + 1 ≤ _
    omega
  by_cases hclip : CD.lo e = -1
  · have hW := QULi.winBoxAt_zero (F := F3g Crec P q) (γ := γ) (μ := SB.mask ((F3g Crec P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := e)
      (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (QULd.inner_anti (le_trans (Nat.le_succ _) hd0) hx) y h1 h2)
    exact QULt.rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · have hW := QULi.winBoxAt_zero (F := F3g Crec P q) (γ := γ) (μ := SB.mask ((F3g Crec P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := QULt.shiftKey e)
      (Km := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (QULt.inner_shift hclip (QULd.inner_anti hd0 hx)) y h1 h2)
    exact QULt.rqAt_of_winBoxC ω hW (by rw [QULt.lo_shiftKey]; omega) le_rfl
      (Or.inl (by rw [QULt.lo_shiftKey]))

/-- Generic sibling at `F3g Crec` of `rqT2Kg_F3`. -/
theorem rqT2Kg_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ) :
    QULi.RqAt (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P
      (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k) := by
  rcases k with _ | k
  · exact rqAt_T2Kg_zerog P q hγ hf.1 c
  · exact rqAt_T2Kg_succg P q hγ hcp' hr0 hf.1 c hc.1 k

/-- Generic sibling at `F3g Crec` of `agree_res`. -/
theorem agree_resg {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool}
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) {k : ℕ} (hkj : k ≤ j)
    (hasF : ∀ x, MFI.SupportedOn ((QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k).st.part.phys
      ((QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k).st.atom x).book) ((QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k).st.atom x).op)
    (hasC : ∀ x, MFI.SupportedOn ((Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' k).st.part.phys
      ((Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' k).st.atom x).book)
      ((Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' k).st.atom x).op)
    (hiv : LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k) (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' k)) :
    LocEq (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' k)) := by
  have hrq : QULi.RqAt (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k) (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' k) := by
    rcases k with _ | k
    · exact rqAt_T2Kg_zerog P q hγ hu c
    · exact rqAt_T2Kg_succg P q hγ hcp' hr0 hu c hH' k
  subst hH'
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  -- the full formal run
  have hMF := (LR.minv_run_core (QULk.lrParHyp_F3g P q γ hL ω) ((F3g Crec P q).D L) (SB.mask ((F3g Crec P q).n γ) ω) ω 0
    ((F3g Crec P q).plus L) hA k).1
  have hdF : QLPass.AllDiam (617 * aT (k + 1)) (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k) :=
    QULk.allDiam_fRun (QULk.lrParHyp_F3g P q γ hL ω) ((F3g Crec P q).D L) (SB.mask ((F3g Crec P q).n γ) ω) ω 0
      ((F3g Crec P q).plus L) hA k (QULk.cph_F3g P q γ ω k)
  -- the class formal run
  have hMC := (QULt.minv_runC hL hA (QIv e) (ext (QuC e) ω) μ' L k).1
  have hdC := QULt.allDiam_formalCg (L := L) P q hL hA (QIv e) (ext (QuC e) ω) μ' k
  have hwide := QULq.wide_F3B (cp := cp) (r0 := r0) hcp' hr0 k
  have nW : I1RPPass.NearOK (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k) :=
    I1RPRun.NearOK.of hMF.nearInv (QULk.widePos r0 _ _ QULq.gdB L e j hwide hdF)
  have nC : I1RPPass.NearOK (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) k) :=
    I1RPRun.NearOK.of hMC.nearInv (QULk.widePos r0 _ _ QULq.gdB L e j hwide hdC)
  exact QULh.agree_of_wide (QULh.sameMeta_Pr' (F3g Crec P q) γ ω (ext (QuC e) ω))
    (QULk.KgT_sub_KT _ _ _ _ L e j k) nW nC
    ⟨QULi.sameVal_Pr (F3g Crec P q) γ ω _, QULt.osupF hL hϑ hτ hu L j k hkj, hasF, hasC,
      QULk.wideClos r0 _ _ QULq.gdB L e j hwide hdF, QULk.wideClos r0 _ _ QULq.gdB L e j hwide hdC, hrq⟩
    hiv

end F3

end QPD3

