import imbrie.QULhFam
import imbrie.I1RPPass
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULhInd · the local step in the exact premise shape of QULi's joint induction (worker QULh)

Round of 2026-12-07 20:00, item 3, row `QULh`; log `QU_LH_log.md`.

QULi's `QULi.ivmid_row` (file `QULiRun`, built 20:13; NOT imported here, the shapes are written out with
the same abbreviations) closes `iv`, `mid` and the local clocks by one strong induction, given its input
`hl : ∀ k < j + 1, (local clocks below k) → (iv at the clocks ≤ k) → (mid below k) → (local clock k)`.
`hl_of` produces exactly that input. By LH1/LH3 (log §0) the local clock `k` needs the value agreement
AFTER the pass of clock `k`, on a box `A k` with a margin around `Km k`; it is obtained inside `hl_of` from
`iv k` and the formal-side pass data of clock `k` at the WIDE pair `(A k, K k)` (`WidePass`: `NearOK` on both
formal states and RLV's `ValSt` between them, as QULi's `mid_row` does at `(Km k, K k)`), with
`agree_of_wide` (= QULi's `midStep` at the wide pair). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULh

open ImbrieModel PX PX.PW QPRun QLRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

open I1RPPass in
/-- **The value agreement after a pass from the agreement before it** (RLV's last step, `QULi.midStep`),
at any pair of boxes `A ⊆ K`. -/
theorem agree_of_wide {P P' : Params} {K A : Finset (Fin L)} {Z Z' : GState L}
    (hm : I1QNat.SameMeta P P') (hAK : A ⊆ K) (hn : NearOK P A K Z) (hn' : NearOK P' A K Z')
    (hval : ValSt P P' A K Z Z') (h : LocEq K Z Z') :
    LocEq A (I1JPass.gpassF P Z) (I1JPass.gpassF P' Z') := by
  obtain ⟨e, hv⟩ := h
  exact ⟨_, QLWords.passVal_near hm hAK hn hn' e (hval.valIn e hv)⟩

/-- `withRq` changes `rq` only (as `QULi.sameMeta_Pr`). -/
theorem sameMeta_Pr' (F : RuleFam) (γ : ℝ) (ω ω' : Disorder) : I1QNat.SameMeta (F.Pr γ ω) (F.Pr γ ω') :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open I1RPPass in
/-- **The formal-side pass data of clock `k` at the wide pair `(A k, K k)`**: `NearOK` on the witness's and
on the local formal state, RLV's `ValSt` between them (its window clause `rq` at `A k`). These are reach
conditions with margin `dA − dK` (QULi's `mid_row` uses the same at `(Km k, K k)`). -/
structure WidePass (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder)
    (H : I1Hist.Hist) (μ : ℤ → Bool) (K A : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  nW : NearOK (F.Pr γ ω) (A k) (K k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
  nL : NearOK (F.Pr γ (QPLR.wL e ω)) (A k) (K k)
    (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
      (decH r.1) k)
  val : ValSt (F.Pr γ ω) (F.Pr γ (QPLR.wL e ω)) (A k) (K k)
    (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
    (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
      (decH r.1) k)

section Ind
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The input `hl` of QULi's joint induction (`QULi.ivmid_row`)**, at a row witness, any families with
the nesting and the guard margin, and an agreement family `A` with `A k ⊆ K k`: from, at every clock
`k ≤ j`, the local pass (the field `pass`, QULf's shape), the wide pass data `WidePass`, the reach of
`Km k` in `A k` and the outer supports. The premise `mid` below `k` is not used; `iv` is used at `k`. -/
theorem hl_of {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km A : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) (hAK : ∀ k, A k ⊆ K k)
    (hpass : ∀ k < j + 1, QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k)
      (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))
    (hwide : ∀ k < j + 1, WidePass F γ L e r ω H μ K A k)
    (hreach : ∀ k < j + 1, Reach (Km k) (A k)
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (houtF : ∀ k < j + 1, SuppOut (A k)
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (houtC : ∀ k < j + 1, SuppOut (Km k)
      (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k))) :
    ∀ k < j + 1,
      (∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
        K Km k') →
      (∀ k' ≤ k, LocEq (K k') (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k')
        (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
          (decH r.1) k')) →
      (∀ k' < k, LocEq (Km k')
        (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k'))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
          (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k'))) →
      QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
        K Km k := by
  intro k hk hbelow hiv _
  have hag := agree_of_wide (sameMeta_Pr' F γ ω (QPLR.wL e ω)) (hAK k) (hwide k hk).nW (hwide k hk).nL
    (hwide k hk).val (hiv k le_rfl)
  exact cClockGR_loc' hL hW hmK hKm1 hm hk hbelow
    ⟨hpass k hk, hag, hreach k hk, houtF k hk, houtC k hk⟩

end Ind

end QULh
