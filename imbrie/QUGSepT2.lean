import imbrie.QUGSepF3
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover

/-! # QUGSepT2 · `GuardSep`/`BoxOK` discharged in `QPLR.T2Runs` and `QPLR.TwoRuns` (worker QUGSep)

Round QA against upstream; log `QU_GSEP_log.md`.

The same reduction as `QUGSepT1` for the Type II runs: `QPLR.TwoRuns` between the full run (history
`rHY … j`, admissible: `QPBX.adm_rHY`) and the run of a class (history `c.hist = locHist`, the
restriction of `rHY … j` to `QIv e`, not assumed admissible; class sample `ext (QuC e) ω` since
upstream's `37b1481`). `TwoRunsG` is `TwoRuns` with both `CRun`s as `CRunCG` (the step's `GuardSep`
reduced to `StepRest`, `BoxOK` replaced by the margin, the history facts `hs`, `hA` proved).
`T2RunsG`, `T2LocG`, and the final `Remaining3LS` (both `T1LocW` and `T2LocG`),
`qaStatement_of_remaining3LS`.

* `cells_sub_up`, `cells_pairwise_up`: `QUGSepHist.cells_sub_restrict` for any sublist `l` of `H` that
  is closed upward under guard inclusion (the guard of a record of `H` containing the guard of a record
  of `l` is a guard of `l`): a restriction to `Q` is. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGSep

open ImbrieModel PX PX.PW PX.FH PX.RS QPT2Cat QPT2Cover

variable {L : ℕ}

/-! ## 1. Registers of an upward-closed sublist -/

theorem cells_sub_up (a : ℕ → ℕ) {H l : Hist} {t : ℕ}
    (hsH : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hH : SepList H)
    (hsl : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hl : SepList l) (hsub : ∀ β ∈ l, β ∈ H)
    (hup : ∀ r ∈ l, ∀ r' ∈ H, r'.k < t → r.S.Sub r'.S → r' ∈ l) {d : PP.Iv}
    (hd : d ∈ (fRegFrom a CC.empty l t).cells) : d ∈ (fRegFrom a CC.empty H t).cells := by
  unfold fRegFrom Hist.before at hd ⊢
  rw [mem_cells_sorted a (hsl.filter _) (hl.filter _)] at hd
  rw [mem_cells_sorted a (hsH.filter _) (hH.filter _)]
  obtain ⟨r, hr, h0, h2⟩ := hd
  have hr' := List.mem_filter.1 hr
  refine ⟨r, List.mem_filter.2 ⟨hsub r hr'.1, hr'.2⟩, h0, fun r' hr'' hlt hs => ?_⟩
  have hr3 := List.mem_filter.1 hr''
  have hkt : r'.k < t := by simpa using hr3.2
  have hs' : r.S.Sub r'.S := by rw [h0]; exact hs
  exact h2 r' (List.mem_filter.2 ⟨hup r hr'.1 r' hr3.1 hkt hs', hr3.2⟩) hlt hs

theorem cells_pairwise_up {par : PP.RegParams} {H l : Hist} {t : ℕ} (hA : I1Geom.Adm par H)
    (hsl : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hl : SepList l) (hsub : ∀ β ∈ l, β ∈ H)
    (hup : ∀ r ∈ l, ∀ r' ∈ H, r'.k < t → r.S.Sub r'.S → r' ∈ l) :
    (fRegFrom (FPar.ofReg par).a CC.empty l t).cells.Pairwise (fun c c' => ¬ c.Meets c') :=
  (cells_nodup _ _ CC.empty (by simp [CC.empty])).pairwise_of_forall_ne fun c hc c' hc' hne =>
    pairwise_mem (cells_disjoint_adm hA t)
      (cells_sub_up _ hA.1 (sepList_of_adm hA) hsl hl hsub hup hc)
      (cells_sub_up _ hA.1 (sepList_of_adm hA) hsl hl hsub hup hc') hne

/-- The restriction to `Q` of a list is closed upward under guard inclusion. -/
theorem restrict_up (Q : PP.Iv) (H : Hist) :
    ∀ r ∈ H.restrict Q, ∀ r' ∈ H, ∀ (t : ℕ), r'.k < t → r.S.Sub r'.S → r' ∈ H.restrict Q := by
  intro r hr r' hr' _ _ hs
  have hm := List.mem_filter.1 hr
  simp only [decide_eq_true_eq] at hm
  exact List.mem_filter.2 ⟨hr', by simpa using I1RLReg.meets_of_sub hs hm.2⟩

/-! ## 2. Two completed runs with the history fields discharged -/

/-- **`QPLR.TwoRuns` with both runs as `CRunCG`.** -/
structure TwoRunsG (par : I1FRun.Params) (W W' : I1WRun.WPar) (D : Diag L) (ω ω' : Disorder) (o : ℤ)
    (Y0 Y0' : GState L) (H H' : Hist) (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  c : CRunCG par W D ω o Y0 H K Km N
  c' : CRunCG par W' D ω' o Y0' H' K Km N
  iv : ∀ k ≤ N, QLRun.LocEq (K k) (QPLR.fZ W D Y0 I1Geom.reg0 H k) (QPLR.fZ W' D Y0' I1Geom.reg0 H' k)
  mid : ∀ k < N, QLRun.LocEq (Km k) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W'.P (QPLR.fZ W' D Y0' I1Geom.reg0 H' k))

/-- **`TwoRuns` from `TwoRunsG`**: the first history admissible (`FH.Adm` with any oracles), the second
an upward-closed sublist of it (sorted, no repetition), both starts at PX clock `1`, the margin. -/
theorem TwoRunsG.toTwoRuns {par : I1FRun.Params} {W W' : I1WRun.WPar} {D : Diag L}
    {ω ω' : Disorder} {o : ℤ} {Y0 Y0' : GState L} {H H' : Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : TwoRunsG par W W' D ω ω' o Y0 Y0' H H' K Km N) (hk : Y0.st.k = 1) (hk' : Y0'.st.k = 1)
    (hpar : W'.par = W.par) {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool}
    (hA : FH.Adm (FPar.ofReg W.par) g hard CC.empty H)
    (hs' : H'.Pairwise (fun β β' => β.k ≤ β'.k)) (hn' : H'.Nodup) (hsub : ∀ β ∈ H', β ∈ H)
    (hup : ∀ r ∈ H', ∀ r' ∈ H, ∀ (t : ℕ), r'.k < t → r.S.Sub r'.S → r' ∈ H')
    (hm : ∀ k < N, Margin (K (k + 1)) (Km k) (gk W.par k)) :
    QPLR.TwoRuns par W W' D ω ω' o Y0 Y0' H H' K Km N := by
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hl := sepList_of_adm hG
  have hl' : SepList H' := hl.sub hn' hsub
  have hAB : ∀ x ∈ H, x.C.Sub x.B ∧ x.B.Sub x.S := fun x hx => ⟨(hA.recs x hx).CB, (hA.recs x hx).BS⟩
  have hAB' : ∀ x ∈ H', x.C.Sub x.B ∧ x.B.Sub x.S := fun x hx => hAB x (hsub x hx)
  have hlen : ∀ β ∈ H, β.S.len ≤ gk W.par β.k := fun β hβ => (hA.recs β hβ).glen
  refine ⟨QPLR.CRun.of _ _ _ _ _ _ _ _ hk hG.1 hAB ?_, QPLR.CRun.of _ _ _ _ _ _ _ _ hk' hs' hAB' ?_,
    h.iv, h.mid⟩
  · exact h.c.toCRunC hl hG.1 (fun β hβ => (hAB β hβ).2) (fun k _ => cells_disjoint_adm hG (k + 1))
      (fun β hβ _ => hlen β hβ) hm
  · have hd' : ∀ k < N, (fRegFrom (FPar.ofReg W'.par).a CC.empty H' (k + 1)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      intro k _
      rw [hpar]
      exact cells_pairwise_up hG hs' hl' hsub (fun r hr r' hr' => hup r hr r' hr' (k + 1))
    have hlen' : ∀ β ∈ H', β.k < N → β.S.len ≤ gk W'.par β.k := by
      intro β hβ _
      rw [hpar]
      exact hlen β (hsub β hβ)
    have hm' : ∀ k < N, Margin (K (k + 1)) (Km k) (gk W'.par k) := by
      rw [hpar]
      exact hm
    exact h.c'.toCRunC hl' hs' (fun β hβ => (hAB' β hβ).2) hd' hlen' hm'

/-! ## 3. The Type II runs -/

/-- **`QPLR.T2Runs` with `TwoRunsG`** and the margin. -/
structure T2RunsG (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ)
    (K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop where
  two : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      QPRLT2.LocData F γ L ω j (key F γ ω L j i) c →
        TwoRunsG T.fp (wpar T F γ ω) (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L) ω
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) c.hist
          (K L ω j (key F γ ω L j i) c) (Km L ω j (key F γ ω L j i) c) (j + 1)
  margin : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      QPRLT2.LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        Margin (K L ω j (key F γ ω L j i) c (k + 1)) (Km L ω j (key F γ ω L j i) c k) (gk F.par k)

theorem T2RunsG.toT2Runs {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (h : T2RunsG T F γ K Km) : QPLR.T2Runs T F γ K Km := by
  refine ⟨fun L ω j i t hf c hc => ?_⟩
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hG := (I1HistAdm.adm_of_FH hA).1
  have he : c.hist = (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j).restrict
      (QPT2Code.QIv (key F γ ω L j i)) := hc.1
  refine (h.two L ω j i t hf c hc).toTwoRuns rfl rfl rfl hA ?_ ?_ ?_ ?_
    (h.margin L ω j i t hf c hc)
  · rw [he]
    exact hG.1.filter _
  · rw [he]
    exact hG.2.1.filter _
  · intro β hβ
    rw [he] at hβ
    exact List.mem_of_mem_filter hβ
  · rw [he]
    exact restrict_up _ _

/-- **`QPLR.T2Loc` with `T2RunsG`.** -/
def T2LocG (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L),
    T2RunsG T F γ K Km ∧ QPLR.RowRest T F γ K ∧ QPLR.TestRest T F γ Km

/-! ## 4. The remaining hypotheses with both reductions -/

/-- **`QPLR.Remaining3L` with `t1loc` replaced by `T1LocW` and `t2loc` by `T2LocG`.** -/
structure Remaining3LS (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2locG : ∀ γ, (QXFinal3.F3 P q).InRange γ → T2LocG (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locW : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocW (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3LS.toRemaining3LW {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3LS P q) :
    Remaining3LW P q := by
  refine ⟨h.S_pos, h.bx, fun γ hγ => ?_, h.iso, h.t1locW, h.meas, h.dr⟩
  obtain ⟨K, Km, hr, hw, ht⟩ := h.t2locG γ hγ
  exact ⟨K, Km, hr.toT2Runs (QXFinal.legal_X P.densityBound hγ), hw, ht⟩

/-- **`QAStatement P` from `Remaining3LS`.** -/
theorem qaStatement_of_remaining3LS (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3LS P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3LW P h.toRemaining3LW

end QUGSep
