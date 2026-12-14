import imbrie.QULtIv
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QULtWin · the windows of the two Type II formal runs at QULk's families, gate depth `gdB` (worker QULt)

Round of 2026-12-07 22:25 (extra worker); log `QU_LT_log.md`.

The Type II port of QULq's windows. A record booked in `Km k` reads its window factor `rq` (the coordinate
radius of its window box `RT.boxP`) at the run's own sample. The class sample `ext (QuC e) ω` agrees with
`ω` on `QuC e`, which is `Qu e = [lo e + 1, hi e]` except at left-clipped keys (`lo e = −1`, where it is the
collared box). The radius of a box `B` reads the bonds `J_{B.lo − 1}, …, J_{B.hi}`, so at a key with
`lo e ≠ −1` the window box must start at `lo e + 2`, ONE site deeper than for Type I (`QULi.rad_wL`, where
the local sample keeps the collar block `lo e`). QULq's depth for `Kg` (`depthKg_F3B`) has `Km` one site
deeper at least (`dKm = dKg + c_p a`), so the extra site costs nothing:

* `rad_wC` (the class sample has the radius of `ω` on such boxes), `rqAt_of_winBoxC`;
* `shiftKey` (the key with `lo` raised by one), `inner_shift` (`inner Q (d + 1) ⊆ inner Q' d` when
  `lo e ≠ −1`), `inner_empty` (degenerate keys);
* the two registers: the full run's (admissible) and the class run's (`QULtDiam.cells_cls`) agree on the
  cells meeting `QIv e` at every clock (`restrict_restrict`, `QULi.cellsN`), QULq's (U) bound on the full
  register (`formalU_cells`), nonempty bookings of the full formal state (`book_neF`);
* **`rqAt_T2_succ`** (clocks `k + 1 ≥ 1`, through QULq's `winBoxAt_of` at the key or the shifted key),
  **`rqAt_T2_zero`** (clock `0`, QULi's `winBoxAt_zero`), **`rqT2B_F3`** (`RqT2B` proved at `F3` for
  `c_p ≤ 4000`, `r0 ≤ 481`), and **`t2_rl_F3L`**: the field `t2_rl` from the class step `ClsStepB` ALONE. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULt

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH QPRun
open QPT2Cat QPT2Code QPRLT2

variable {L : ℕ}

/-! ## 1. The window factor at the class sample -/

/-- **The class sample has the radius of `ω` on a box inside `Qu e` whose left bond lies in `QuC e`.** -/
theorem rad_wC {e : CD.Key} (ω : Disorder) {B : Birth.Geometry.Ival} (h1 : CD.lo e + 1 ≤ B.lo)
    (h2 : B.hi ≤ CD.hi e) (h3 : CD.lo e + 2 ≤ B.lo ∨ CD.lo e = -1) :
    rad (ext (QuC e) ω) B = rad ω B := by
  have hb := blockEq_ext (QuC e) ω
  have hag : Birth.Records.AgreeOn B ω (ext (QuC e) ω) := by
    refine ⟨fun x hx => ?_, fun k hk1 hk2 => ?_⟩
    · have hm : x ∈ QuC e := Qu_subset_QuC e (by
        simp only [Qu, Finset.mem_Icc]
        exact ⟨by have := hx.1; omega, by have := hx.2; omega⟩)
      exact ⟨(hb x hm).1, (hb x hm).2.1⟩
    · have hm : k ∈ QuC e := by
        rw [mem_QuC_iff]
        by_cases hk : CD.lo e + 1 ≤ k
        · left
          simp only [Qu, Finset.mem_Icc]
          exact ⟨hk, by omega⟩
        · right
          rcases h3 with h3 | h3
          · omega
          · exact ⟨h3, by omega, by omega⟩
      exact (hb k hm).2.2
  exact (Prefix.Inventory.radius_agrees B hag).symm

/-- **The window clause at the class sample from the window boxes at a key `e'` inside `e`** whose boxes
start at `lo e + 2` (or `lo e = −1`). -/
theorem rqAt_of_winBoxC {F : RuleFam} {γ : ℝ} {e e' : CD.Key} (ω : Disorder) {Km K : Finset (Fin L)}
    {Y Y' : GState L} (h : QULi.WinBoxAt F γ e' Km K Y Y') (hlo : CD.lo e ≤ CD.lo e')
    (hhi : CD.hi e' ≤ CD.hi e) (h3 : CD.lo e + 1 ≤ CD.lo e' ∨ CD.lo e = -1) :
    QULi.RqAt (F.Pr γ ω) (F.Pr γ (ext (QuC e) ω)) Km K Y Y' := by
  intro ei g hg
  obtain ⟨hb, h1, h2⟩ := h ei g hg
  rw [QULi.rq_Pr, QULi.rq_Pr, hb]
  refine rad_wC ω (by omega) (by omega) ?_
  rcases h3 with h3 | h3
  · left; omega
  · right; exact h3

/-! ## 2. The shifted key -/

/-- The key with `lo` raised by one (its residual box drops the site `lo e + 1`). -/
def shiftKey (e : CD.Key) : CD.Key := (e.1, CD.lo e + 1, CD.hi e)

theorem lo_shiftKey (e : CD.Key) : CD.lo (shiftKey e) = CD.lo e + 1 := rfl

theorem hi_shiftKey (e : CD.Key) : CD.hi (shiftKey e) = CD.hi e := rfl

/-- **At a key with `lo e ≠ −1`, the inner box of depth `d + 1` of `resBox e` lies in the inner box of
depth `d` of the shifted residual box** (`Λ`-relative: the site `lo e` blocks the first site of `resBox e`
when `lo e ≥ 0`; when `lo e ≤ −2` the first site is not in `Λ`). -/
theorem inner_shift {e : CD.Key} (he : CD.lo e ≠ -1) {d : ℕ} :
    QULd.inner L (QPT1Def.resBox e) (d + 1) ⊆ QULd.inner L (QPT1Def.resBox (shiftKey e)) d := by
  intro x hx
  rw [QULd.mem_inner] at hx ⊢
  intro y h1 h2
  have hy := hx y (by push_cast; omega) (by push_cast; omega)
  simp only [QPT1Def.resBox, Finset.mem_Icc, lo_shiftKey, hi_shiftKey] at hy ⊢
  refine ⟨?_, hy.2⟩
  by_contra hlt
  have hye : (y.val : ℤ) = CD.lo e + 1 := by omega
  have hy0 : (0 : ℤ) ≤ (y.val : ℤ) := Nat.cast_nonneg _
  rcases lt_or_ge (CD.lo e) 0 with hneg | hpos
  · omega
  · have hyL := y.2
    have hz0 : (((CD.lo e).toNat : ℕ) : ℤ) = CD.lo e := Int.toNat_of_nonneg hpos
    have hzL : (CD.lo e).toNat < L := by omega
    have hz := hx ⟨(CD.lo e).toNat, hzL⟩
      (by show (((CD.lo e).toNat : ℕ) : ℤ) ≤ (x.val : ℤ) + ((d + 1 : ℕ) : ℤ); push_cast; omega)
      (by show (x.val : ℤ) ≤ (((CD.lo e).toNat : ℕ) : ℤ) + ((d + 1 : ℕ) : ℤ); push_cast; omega)
    have hz' : (((⟨(CD.lo e).toNat, hzL⟩ : Fin L).val : ℕ) : ℤ) = CD.lo e := hz0
    rw [hz'] at hz
    simp only [QPT1Def.resBox, Finset.mem_Icc] at hz
    omega

/-- **Degenerate keys**: when `lo e ≠ −1` and `hi e < lo e + 2`, every inner box of depth `≥ 1` is empty. -/
theorem inner_empty {e : CD.Key} (he : CD.lo e ≠ -1) (hsmall : CD.hi e < CD.lo e + 2) {d : ℕ}
    (hd : 1 ≤ d) : QULd.inner L (QPT1Def.resBox e) d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hd' : QULd.inner L (QPT1Def.resBox e) d ⊆ QULd.inner L (QPT1Def.resBox e) (0 + 1) :=
    QULd.inner_anti (by omega)
  have h := inner_shift he (hd' hx)
  have hm := QULd.inner_mem h
  simp only [QPT1Def.resBox, Finset.mem_Icc, lo_shiftKey, hi_shiftKey] at hm
  omega

/-- **Left-clipped degenerate keys**: when `hi e < lo e + 1` the residual box is empty. -/
theorem inner_empty' {e : CD.Key} (hsmall : CD.hi e < CD.lo e + 1) {d : ℕ} :
    QULd.inner L (QPT1Def.resBox e) d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hm := QULd.inner_mem hx
  simp only [QPT1Def.resBox, Finset.mem_Icc] at hm
  omega

/-- A window clause on an empty value box holds (every booking is nonempty). -/
theorem rqAt_empty {P P' : Params} {Km K : Finset (Fin L)} {Y Y' : GState L} (hKm : Km = ∅)
    (hne : ∀ i, (Y.st.ord.entry i).book.Nonempty) : QULi.RqAt P P' Km K Y Y' := by
  intro ei g hg
  rw [hKm] at hg
  obtain ⟨x, hx⟩ := Y.st.part.phys_nonempty (hne g.1)
  exact absurd (hg hx) (Finset.notMem_empty x)

/-! ## 3. The full formal run: nonempty bookings -/

section Full
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The records of the full formal state have nonempty bookings**, every clock (QULe's support invariant
along the admissible full run). -/
theorem book_neF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) : ∀ i, ((QULg.ZF T F γ L ω j k).st.ord.entry i).book.Nonempty := by
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have h1 := (QULe.suppF_run (QULg.admC_full (T := T) hL hϑ hτ hu L j) hS hP
    (GF.startM_fstartY hY 0 L (F.plus L)) (GF.startS_fstartY hY 0 L (F.plus L)) k).1
  exact fun i => (h1.s.ord i).2.1

end Full

/-! ## 4. The windows at `F3` -/

section F3
open QPConstEx QXFinal3

/-- `Km k ⊆ inner (resBox e) (dKg k + 1)` at `gdB` (`c_p ≥ 1`). -/
theorem KmT2_sub_inner {cp r0 : ℕ} (hcp1 : 1 ≤ cp) (g : ℕ → ℕ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (e : CD.Key) (c : T2Class) (k : ℕ) :
    KmT2 r0 (QULd.pF cp) g QULq.gdB L ω j e c k ⊆
      QULd.inner L (QPT1Def.resBox e) (QULk.dKg r0 (QULd.pF cp) g QULq.gdB k + 1) := by
  show QULd.inner L (QPT1Def.resBox e) (QULk.dKm r0 (QULd.pF cp) g QULq.gdB k) ⊆ _
  refine QULd.inner_anti ?_
  show QULk.dKg r0 (QULd.pF cp) g QULq.gdB k + 1 ≤ QULk.dKg r0 (QULd.pF cp) g QULq.gdB k + QULd.pF cp k
  have : 1 ≤ QULd.pF cp k := by
    show 1 ≤ cp * aT (k + 1)
    have := aT_pos (k + 1)
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- **The Type II windows at history clock `k + 1 ≥ 1`**, QULk's families at `gdB`, `F3`, any sample `ω'`
of the form `ext (QuC e) ω`, any mask, the class history the restriction `rHY … j |_{QIv e}`. -/
theorem rqAt_T2_succ (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp1 : 1 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k : ℕ) :
    QULi.RqAt (wpar (T3 P q) (F3 P q) γ ω).P (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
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
  have hd' := cells_cls hA (QIv e) (k + 1)
  have hne := book_neF (T := T3 P q) hL hϑ hτ hu L j (k + 1)
  have hH : FH.Hist.before (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1) =
      FH.Hist.before (FH.Hist.restrict (QIv e) (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)))
        (k + 1) := by
    rw [restrict_restrict]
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
      ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1) : ℕ) : ℝ) + 1 := by
    rw [hk1]
    exact QULq.depthKg_F3B P q γ hcp' hr0 k
  have hp := QULq.pcoh_fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ)
    (SB.mask ((F3 P q).n γ) ω) ω 0 ((F3 P q).plus L) (QULg.HF (F3 P q) γ L ω j) k hd
  have hp' := QULq.pcoh_fRun ((F3 P q).Pr γ (ext (QuC e) ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ)
    μ' (ext (QuC e) ω) 0 ((F3 P q).plus L) (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) k hd'
  have hKmi := KmT2_sub_inner (r0 := r0) hcp1 (QUGSep.gk (F3 P q).par) L ω j e c (k + 1)
  by_cases hclip : CD.lo e = -1
  · -- left-clipped key: the key itself, `Qiv e = QIv e` unless the residual box is empty
    by_cases hsm : CD.hi e < CD.lo e + 1
    · refine rqAt_empty ?_ hne
      exact Finset.subset_empty.1 (hKmi.trans (inner_empty' hsm).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv e) →
          (d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := F3 P q) (γ := γ) (e := e)
        (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3 P q) (F3 P q) γ L ω j (k + 1))
        (Y' := Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1))
        (hKmi.trans (QULd.inner_anti (Nat.le_succ _))) hdepth hne
      exact rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · by_cases hsm : CD.hi e < CD.lo e + 2
    · refine rqAt_empty ?_ hne
      exact Finset.subset_empty.1 (hKmi.trans (inner_empty hclip hsm (by omega)).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv (shiftKey e)) →
          (d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv, lo_shiftKey, hi_shiftKey] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := F3 P q) (γ := γ) (e := shiftKey e)
        (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3 P q) (F3 P q) γ L ω j (k + 1))
        (Y' := Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (QULg.HF (F3 P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB (k + 1))
        (hKmi.trans (inner_shift hclip)) hdepth hne
      exact rqAt_of_winBoxC ω hW (by rw [lo_shiftKey]; omega) le_rfl (Or.inl (by rw [lo_shiftKey]))

/-- **The Type II windows at clock `0`** (both starts have the single-site partition; `Km 0` lies
`dKm 0 ≥ 25161` sites deep). -/
theorem rqAt_T2_zero (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool}
    {H' : FH.Hist} :
    QULi.RqAt (wpar (T3 P q) (F3 P q) γ ω).P (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j 0)
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC e) ω) μ' H' 0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨hY, -, -, -⟩ := QUDRSupp.hyp_pr hL hu
  have hne : ∀ i, ((FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) (SB.mask ((F3 P q).n γ) ω) ω 0 L
      ((F3 P q).plus L)).st.ord.entry i).book.Nonempty :=
    fun i => ((GF.startS_fstartY hY 0 L ((F3 P q).plus L)).s.ord i).2.1
  have hd0 : 12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1) + 1 ≤
      QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0 := by
    have e0 : reach (bpT P.densityBound) (PT (epsOf γ)) 1 = 0 := by
      have := QULd.reach_bpT P.densityBound (epsOf γ) 0
      simpa using this
    have h25 : QULq.gdB 0 ≤ QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0 :=
      (QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0).trans
        (QULk.dKg_le_dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB 0)
    have h0 : QULq.gdB 0 = 25161 := rfl
    show 12 * (PT (epsOf γ)).a 1 + (reach (bpT P.densityBound) (PT (epsOf γ)) 1 + 1) + 1 ≤ _
    rw [e0]
    show 12 * 40 + (0 + 1) + 1 ≤ _
    omega
  by_cases hclip : CD.lo e = -1
  · have hW := QULi.winBoxAt_zero (F := F3 P q) (γ := γ) (μ := SB.mask ((F3 P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := e)
      (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (QULd.inner_anti (le_trans (Nat.le_succ _) hd0) hx) y h1 h2)
    exact rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · have hW := QULi.winBoxAt_zero (F := F3 P q) (γ := γ) (μ := SB.mask ((F3 P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := shiftKey e)
      (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (inner_shift hclip (QULd.inner_anti hd0 hx)) y h1 h2)
    exact rqAt_of_winBoxC ω hW (by rw [lo_shiftKey]; omega) le_rfl (Or.inl (by rw [lo_shiftKey]))

/-- **`RqT2B` at `F3`**: the windows of the two Type II formal runs at QULk's families with gate depth
`gdB`, every clock `k ≤ j`, every capped shell and class with the actual local data (`1 ≤ c_p ≤ 4000`,
`r0 ≤ 481`). No hypothesis. -/
theorem rqT2B_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp1 : 1 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) : RqT2B (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t _ hf c hc k _
  rcases k with _ | k
  · exact rqAt_T2_zero P q hγ hf.1 c
  · exact rqAt_T2_succ P q hγ hcp1 hcp' hr0 hf.1 c hc.1 k

/-- **The field `QXFinal3.Remaining3.t2_rl` from the class step alone**, at QULk's families with gate depth
`gdB` (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`): windows (`rqT2B_F3`), diameters, box fields, the full run and the
joint induction are proved. -/
theorem t2_rl_F3L (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hl : ∀ γ, (F3 P q).InRange γ → ClsStepB (T3 P q) (F3 P q) γ r0 cp) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  t2_rl_F3S P q hcp hcp' hr0 hl fun γ hγ => rqT2B_F3 P q hγ (by omega) hcp' hr0

end F3

end QULt

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH QPRun
open QPT2Cat QPT2Code QPRLT2
variable {L : ℕ}
open QPConstEx QXFinal3

theorem rqAt_T2_succg (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp1 : 1 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ}
    {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k : ℕ) :
    QULi.RqAt (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j (k + 1))
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' (k + 1)) := by
  subst hH'
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := (QPConstEx.T2ofg_ϑ_one Crec) P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hd := QUGSep.cells_disjoint_adm hG (k + 1)
  have hd' := cells_cls hA (QIv e) (k + 1)
  have hne := book_neF (T := (T3g Crec) P q) hL hϑ hτ hu L j (k + 1)
  have hH : FH.Hist.before (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1) =
      FH.Hist.before (FH.Hist.restrict (QIv e) (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)))
        (k + 1) := by
    rw [restrict_restrict]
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
      ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1) : ℕ) : ℝ) + 1 := by
    rw [hk1]
    exact (QULq.depthKg_F3Bg (Crec := Crec)) P q γ hcp' hr0 k
  have hp := QULq.pcoh_fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ)
    (SB.mask ((F3g Crec P q).n γ) ω) ω 0 ((F3g Crec P q).plus L) (QULg.HF (F3g Crec P q) γ L ω j) k hd
  have hp' := QULq.pcoh_fRun ((F3g Crec P q).Pr γ (ext (QuC e) ω)) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ)
    μ' (ext (QuC e) ω) 0 ((F3g Crec P q).plus L) (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) k hd'
  have hKmi := KmT2_sub_inner (r0 := r0) hcp1 (QUGSep.gk (F3g Crec P q).par) L ω j e c (k + 1)
  by_cases hclip : CD.lo e = -1
  · -- left-clipped key: the key itself, `Qiv e = QIv e` unless the residual box is empty
    by_cases hsm : CD.hi e < CD.lo e + 1
    · refine rqAt_empty ?_ hne
      exact Finset.subset_empty.1 (hKmi.trans (inner_empty' hsm).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv e) →
          (d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := (F3g Crec) P q) (γ := γ) (e := e)
        (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j (k + 1))
        (Y' := Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1))
        (hKmi.trans (QULd.inner_anti (Nat.le_succ _))) hdepth hne
      exact rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · by_cases hsm : CD.hi e < CD.lo e + 2
    · refine rqAt_empty ?_ hne
      exact Finset.subset_empty.1 (hKmi.trans (inner_empty hclip hsm (by omega)).le)
    · have hQ : ∀ d : PP.Iv, d.Meets (QPT1Price.Qiv (shiftKey e)) →
          (d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg.cells ↔
            d ∈ (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
              (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg.cells) := by
        intro d hdm
        refine hcm d ?_
        simp only [PP.Iv.Meets, QPT1Price.Qiv, QIv, lo_shiftKey, hi_shiftKey] at hdm ⊢
        omega
      have hW := QULq.winBoxAt_of (F := (F3g Crec) P q) (γ := γ) (e := shiftKey e)
        (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c (k + 1))
        (Y := QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j (k + 1))
        (Y' := Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ'
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1))
        (R := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (QULg.HF (F3g Crec P q) γ L ω j) (k + 1)).toReg)
        (R' := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty
          (FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k + 1)).toReg)
        hd hd' hp hp' hQ (QULq.formalU_cells hG (k + 1))
        (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB (k + 1))
        (hKmi.trans (inner_shift hclip)) hdepth hne
      exact rqAt_of_winBoxC ω hW (by rw [lo_shiftKey]; omega) le_rfl (Or.inl (by rw [lo_shiftKey]))

theorem rqAt_T2_zerog (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    {ω : Disorder} (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) {μ' : ℤ → Bool}
    {H' : FH.Hist} :
    QULi.RqAt (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j 0)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) μ' H' 0) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨hY, -, -, -⟩ := QUDRSupp.hyp_pr hL hu
  have hne : ∀ i, ((FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) (SB.mask ((F3g Crec P q).n γ) ω) ω 0 L
      ((F3g Crec P q).plus L)).st.ord.entry i).book.Nonempty :=
    fun i => ((GF.startS_fstartY hY 0 L ((F3g Crec P q).plus L)).s.ord i).2.1
  have hd0 : 12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1) + 1 ≤
      QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0 := by
    have e0 : reach (bpT P.densityBound) (PT (epsOf γ)) 1 = 0 := by
      have := QULd.reach_bpT P.densityBound (epsOf γ) 0
      simpa using this
    have h25 : QULq.gdB 0 ≤ QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0 :=
      (QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0).trans
        (QULk.dKg_le_dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB 0)
    have h0 : QULq.gdB 0 = 25161 := rfl
    show 12 * (PT (epsOf γ)).a 1 + (reach (bpT P.densityBound) (PT (epsOf γ)) 1 + 1) + 1 ≤ _
    rw [e0]
    show 12 * 40 + (0 + 1) + 1 ≤ _
    omega
  by_cases hclip : CD.lo e = -1
  · have hW := QULi.winBoxAt_zero (F := (F3g Crec) P q) (γ := γ) (μ := SB.mask ((F3g Crec P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := e)
      (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (QULd.inner_anti (le_trans (Nat.le_succ _) hd0) hx) y h1 h2)
    exact rqAt_of_winBoxC ω hW le_rfl le_rfl (Or.inr hclip)
  · have hW := QULi.winBoxAt_zero (F := (F3g Crec) P q) (γ := γ) (μ := SB.mask ((F3g Crec P q).n γ) ω)
      (μ' := μ') (ω := ω) (ω' := ext (QuC e) ω) (e := shiftKey e)
      (Km := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0)
      (K := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c 0) hne
      (fun x hx y h1 h2 => QULd.mem_inner.1 (inner_shift hclip (QULd.inner_anti hd0 hx)) y h1 h2)
    exact rqAt_of_winBoxC ω hW (by rw [lo_shiftKey]; omega) le_rfl (Or.inl (by rw [lo_shiftKey]))

theorem rqT2B_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (hcp1 : 1 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) : RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t _ hf c hc k _
  rcases k with _ | k
  · exact rqAt_T2_zerog P q hγ hf.1 c
  · exact rqAt_T2_succg P q hγ hcp1 hcp' hr0 hf.1 c hc.1 k

theorem t2_rl_F3Lg (P : DisorderLaw) (q : Par) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hl : ∀ γ, (F3g Crec P q).InRange γ → ClsStepB (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    ∀ γ, (F3g Crec P q).InRange γ → QPRLT2.RLT2Hyp (T3g Crec P q) (F3g Crec P q) γ :=
  t2_rl_F3Sg P q hcp hcp' hr0 hl fun γ hγ => rqT2B_F3g P q hγ (by omega) hcp' hr0

end QULt
