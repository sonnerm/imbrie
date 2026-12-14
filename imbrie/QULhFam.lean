import imbrie.QULhL
import imbrie.QPRun
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QULdBox
import imbrie.QULdT1

/-! # QULhFam · the local clock inside QULi's joint induction, and the agreement box at QULd's families
(worker QULh; log `QU_LH_log.md`)

* `LocIn'` (= `LocIn` without `midL`), **`cClockGR_loc'`**: the local clock at `k` from the local clocks
  below `k` (QULi's premise), the pass of `k`, the value agreement after the pass of `k` on `A k`, the reach,
  the outer supports, and the family conditions (nesting, guard margin).
* The agreement box with a margin at QULd's families: `KaT r0 p g D L e j k = inner (resBox e) (dKm k − D k)`
  (`D k` the diameter of the items after the pass), **`reach_inner`**, **`reach_KaT`** (the field `reach`
  from a diameter bound). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULh

open ImbrieModel PX PX.PW QPRun I1RLDefs QLRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Inside the joint induction -/

section Loc
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`LocIn` without `midL`** (which `midL_of` derives from the local clocks below `k`). -/
structure LocIn' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (K Km A : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par' (WT F par' γ (QPLR.wL e ω)) (K k) (Km k)
    (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
    (QPLR.fZ (WT F par' γ (QPLR.wL e ω)) (F.D L)
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) k)
  agree : LocEq (A k)
    (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  reach : Reach (Km k) (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outF : SuppOut (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  outC : SuppOut (Km k)
    (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
      (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) k))

/-- **The local clock `k` inside the joint induction**: from the local clocks below `k`, `LocIn'` at `k`, the
nesting of the families and the guard margin. -/
theorem cClockGR_loc' {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    {K Km A : ℕ → Finset (Fin L)} (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k : ℕ} (hk : k < j + 1)
    (hbelow : ∀ k' < k, QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k')
    (h : LocIn' F par' γ L e r ω H μ K Km A k) :
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      K Km k :=
  cClockGR_loc hL hW hk ⟨h.pass, h.agree, h.reach, midL_of hW hmK hKm1 hm hk hbelow h.pass, h.outF,
    h.outC⟩

end Loc

/-! ## 2. The agreement box with a margin at QULd's families -/

section Fam
open QULd

/-- **The reach from a diameter bound at inner boxes**: if every item has its support within `D` sites, the
items meeting `inner Q (d + D)` lie in `inner Q d`. -/
theorem reach_inner (Q : Finset ℤ) (d D : ℕ) {Z : GState L}
    (ha : ∀ j, ∀ x ∈ aSupp Z j, ∀ y ∈ aSupp Z j, y.val ≤ x.val + D)
    (hp : ∀ q, ∀ x ∈ pSupp Z q, ∀ y ∈ pSupp Z q, y.val ≤ x.val + D) :
    Reach (inner L Q (d + D)) (inner L Q d) Z :=
  Reach.of_diam (pass_inner Q d D) ha hp

/-- **The agreement box with a margin** `D k` inside QULd's `KmT`: the inner box of depth `dKm k − D k`. -/
def KaT (r0 : ℕ) (p g D : ℕ → ℕ) (L : ℕ) (e : CD.Key) (_j : ℕ) (k : ℕ) : Finset (Fin L) :=
  inner L (resBox e) (dKm r0 p g k - D k)

/-- **The field `reach` at QULd's families from a diameter bound `D k ≤ dKm k`.** -/
theorem reach_KaT (r0 : ℕ) (p g D : ℕ → ℕ) (L : ℕ) (e : CD.Key) (j k : ℕ) (hD : D k ≤ dKm r0 p g k)
    {Z : GState L} (ha : ∀ i, ∀ x ∈ aSupp Z i, ∀ y ∈ aSupp Z i, y.val ≤ x.val + D k)
    (hp : ∀ q, ∀ x ∈ pSupp Z q, ∀ y ∈ pSupp Z q, y.val ≤ x.val + D k) :
    Reach (KmT r0 p g L e j k) (KaT r0 p g D L e j k) Z := by
  have h := reach_inner (L := L) (resBox e) (dKm r0 p g k - D k) (D k) ha hp
  have e1 : dKm r0 p g k - D k + D k = dKm r0 p g k := by omega
  rw [e1] at h
  exact h

end Fam

end QULh
