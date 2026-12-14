import imbrie.QUZcTwo
import imbrie.PPDefs
import imbrie.QPRun
import imbrie.QUGSepHist
import imbrie.QUGSepT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUZcWit · the row-witness instances of the zone-form clock hypotheses

Block `QUZc`, round D2. Log: `imbrie/QU_ZC_log.md`. Twins of `QULbHist.crunCR_wit`, `crunCR_loc`,
`stepSt2R_two`, `stepSt2R_rlvT1`, `stepSt2R_rlvAdm`: the history facts of a Type I row witness are
discharged exactly as there (`QUGSep` lemmas), only the support-carrying structures change. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZ.C

open MBL ImbrieModel PP PX PX.PW PX.FH PX.RS PX.RP QPRun QUGSep

variable {L : ℕ}

section Wit
open QPT1Def QPT1Price QPRLT1
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`QULb.crunCR_wit`** in zone form: the witness's run as `CRunCZ`. -/
theorem crunCZ_wit {K Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)} (hW : RowWit F par' γ L e r ω H μ j)
    (h : CRunCGZ par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      K Km Zy Zf Zq Zq' (j + 1))
    (hm : ∀ k < j + 1, Margin (K (k + 1)) (Km k) (gk F.par k)) :
    CRunCZ par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H K Km Zy Zf Zq Zq' (j + 1) := by
  have hA := admG_wit hW
  exact h.toCRunCZ (sepList_of_adm hA) hA.1 (fun β hβ => (hA.2.2 β hβ).BS)
    (fun k _ => cells_disjoint_adm hA (k + 1)) (fun β hβ _ => glen_wit hW hβ) hm

/-- **`QULb.crunCR_loc`** in zone form: the local run as `CRunCZ`, no admissibility of the local history. -/
theorem crunCZ_loc {K Km Zy Zf Zq Zq' : ℕ → Finset (Fin L)} (hW : RowWit F par' γ L e r ω H μ j)
    (h : CRunCGZ par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km Zy Zf Zq Zq' (j + 1))
    (hm : ∀ k < j + 1, Margin (K (k + 1)) (Km k) (gk F.par k)) :
    CRunCZ par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L))
      I1Geom.reg0 (decH r.1) K Km Zy Zf Zq Zq' (j + 1) := by
  have hA := admG_wit hW
  have hl := sep_loc hW
  have hs := decH_sorted r.1
  exact h.toCRunCZ hl hs (fun β hβ => (hA.2.2 β ((mem_loc hW).1 hβ).1).BS)
    (fun k hk => cells_pairwise_restrict (Q := Qiv e) (T := j + 1) (by omega) hA
      (sepList_of_adm hA) hs hl (fun β => mem_loc hW))
    (fun β hβ _ => glen_wit hW ((mem_loc hW).1 hβ).1) hm

end Wit

/-! ## RLV's step between the two formal runs, with `StepSt2Z` -/

/-- **`QULb.stepSt2R_two`** in zone form: `StepSt2Z` between two histories from the history facts of both
sides, the margin, and the zone invariants and booking clauses of both states. -/
theorem stepSt2Z_two {P P' : Params} {Z Z' : GState L} {l l' : Hist} {k : ℕ} {x x' : CC}
    {K Kv Zn Zn' : Finset (Fin L)} {g : ℕ}
    (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S) (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells)
    (hl' : SepList l') (hBS' : ∀ β ∈ l', β.B.Sub β.S)
    (hd' : x'.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hS' : ∀ β ∈ l', β.k = k → β.S ∈ x'.cells)
    (hlen : ∀ β ∈ l, β.k = k → β.S.len ≤ g) (hm : Margin K Kv g)
    (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hV : Kv ⊆ Zn) (hV' : Kv ⊆ Zn')
    (st : AsgStZ P Z (l.trips k) Kv) (st' : AsgStZ P' Z' (l'.trips k) Kv) :
    StepSt2Z P P' Z Z' (l.trips k) (l'.trips k) x x' K Kv Zn Zn' := by
  refine ⟨z, z', hV, hV', guardSepZ_of hl hBS st, guardSepZ_of hl' hBS' st',
    cellInj_of_hist hl hBS hd hS, cellInj_of_hist hl' hBS' hd' hS', ⟨nbhd K g, boxOK_of_margin ?_ hm⟩⟩
  intro c hc
  obtain ⟨β, hβ, hk, rfl⟩ := mem_trips hc
  exact hlen β hβ hk

section RLV
open QPT1Def QPT1Price QPRLT1

/-- **`QULb.stepSt2R_rlvT1`** in zone form: RLV's `StepSt2Z` at a Type I row witness (witness's history
against the local history, clock `k ≤ j`). -/
theorem stepSt2Z_rlvT1 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {k : ℕ} (hk : k < j + 1) {P P' : Params} {Z Z' : GState L} {K Kv Zn Zn' : Finset (Fin L)}
    (hm : Margin K Kv (gk F.par k))
    (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hV : Kv ⊆ Zn) (hV' : Kv ⊆ Zn')
    (st : AsgStZ P Z (H.trips k) Kv) (st' : AsgStZ P' Z' ((decH r.1).trips k) Kv) :
    StepSt2Z P P' Z Z' (H.trips k) ((decH r.1).trips k)
      (fRegFrom (FPar.ofReg F.par).a CC.empty H (k + 1))
      (fRegFrom (FPar.ofReg F.par).a CC.empty (decH r.1) (k + 1)) K Kv Zn Zn' := by
  have hA := admG_wit hW
  have hl := sepList_of_adm hA
  have hl' := sep_loc hW
  have hs' := decH_sorted r.1
  exact stepSt2Z_two hl (fun β hβ => (hA.2.2 β hβ).BS) (cells_disjoint_adm hA (k + 1))
    (fun β hβ hβk => guard_mem_cells _ hA.1 hl hβ (by omega)) hl'
    (fun β hβ => (hA.2.2 β ((mem_loc hW).1 hβ).1).BS)
    (cells_pairwise_restrict (Q := Qiv e) (T := j + 1) (by omega) hA hl hs' hl' (fun β => mem_loc hW))
    (fun β hβ hβk => guard_mem_cells _ hs' hl' hβ (by omega))
    (fun β hβ hβk => hβk ▸ glen_wit hW hβ) hm z z' hV hV' st st'

end RLV

/-- **`QULb.stepSt2R_rlvAdm`** in zone form: RLV's `StepSt2Z` for an admissible history and an
upward-closed sublist (the Type II pair), every clock. -/
theorem stepSt2Z_rlvAdm {par : RegParams} {g0 : ℕ → Iv → Iv} {hard : ℕ → Iv → Bool} {H H' : Hist}
    (hA : FH.Adm (FPar.ofReg par) g0 hard CC.empty H)
    (hs' : H'.Pairwise (fun β β' => β.k ≤ β'.k)) (hn' : H'.Nodup) (hsub : ∀ β ∈ H', β ∈ H)
    (hup : ∀ r ∈ H', ∀ r' ∈ H, ∀ (t : ℕ), r'.k < t → r.S.Sub r'.S → r' ∈ H') (k : ℕ)
    {P P' : Params} {Z Z' : GState L} {K Kv Zn Zn' : Finset (Fin L)} (hm : Margin K Kv (gk par k))
    (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hV : Kv ⊆ Zn) (hV' : Kv ⊆ Zn')
    (st : AsgStZ P Z (H.trips k) Kv) (st' : AsgStZ P' Z' (H'.trips k) Kv) :
    StepSt2Z P P' Z Z' (H.trips k) (H'.trips k)
      (fRegFrom (FPar.ofReg par).a CC.empty H (k + 1))
      (fRegFrom (FPar.ofReg par).a CC.empty H' (k + 1)) K Kv Zn Zn' := by
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hl := sepList_of_adm hG
  have hl' : SepList H' := hl.sub hn' hsub
  exact stepSt2Z_two hl (fun β hβ => (hG.2.2 β hβ).BS) (cells_disjoint_adm hG (k + 1))
    (fun β hβ hβk => guard_mem_cells _ hG.1 hl hβ (by omega)) hl'
    (fun β hβ => (hG.2.2 β (hsub β hβ)).BS)
    (cells_pairwise_up hG hs' hl' hsub (fun r hr r' hr' => hup r hr r' hr' (k + 1)))
    (fun β hβ hβk => guard_mem_cells _ hs' hl' hβ (by omega))
    (fun β hβ hβk => hβk ▸ (hA.recs β hβ).glen) hm z z' hV hV' st st'

end QUZ.C
