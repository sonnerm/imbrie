import imbrie.QRS5SProv
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.QUGCfStep
import imbrie.QRS5PRow
import imbrie.QUZfDefs
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone

/-! # QRS5SAsm · `ProvIn` of D8's pair with `step` discharged

Round of 2026-12-09, item S5S, prefix `QRS5S`. Log: `imbrie/QR_S5S_log.md`.

D8's core row (`QRRT.coreRowRad_F3'`) asks `QRS5Z.ProvIn` of two providers at every point `y = dil S u x`
of `D`: the own provider `Rx y` and the intermediate provider `ringFrz T Rx cn x y`. Here `Rx = ownAt`
(the local run: `FeR_own`) and `cn = false` (the run's tables). The seven fields of `ProvIn` split as:

* `step` (`ZCStepP`): **discharged** for both providers (`QRS5S.zcStepP_own`, `zcStepP_ringFrz`) from
  `asg` and `rot`;
* `asg`, `span0`: provider INDEPENDENT (the formal pass state; the rule's local run): one copy for the
  pair, `PairIn`;
* `reg`, `pass`, `hg`, `rot`: per provider, `ProvRest`.

* `provIn_own`, `provIn_ringFrz`: `ProvIn` of each provider from `PairIn` and `ProvRest`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open ImbrieModel PX

namespace QRS5S

open PX.FC I1OpRun QUO2aRun QUGCfStep QRS5P QUZ
open QPRun QPT1Def QPT1Price QPRLT1 QUGCbStmt QUGCeRun QUGCeZone

variable {L : ℕ}

section Asm
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **The provider-independent fields of `ProvIn`** at a point `y`: `AsgMR` of the FORMAL pass state at
`Kz (k+1)` and `AtomSpan` of the rule's local run. -/
structure PairIn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop where
  asg : ∀ k < jOf F.par e, QULh.AsgMR (WT F par' γ (ofBox e y)).P
    (I1JPass.gpassF (WT F par' γ (ofBox e y)).P (QPLR.fZ (WT F par' γ (ofBox e y)) (F.D L)
      (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) k)) (birthsAt (decH r.1) k)
    (Kz F par' γ L e r y (k + 1))
  span0 : ∀ j ≤ jOf F.par e,
    AtomSpan (partF F par' γ L e r y) (runLD F par' γ L e r (F.D L) y j).Y (3 * aR F γ e y (j + 1))

/-- **The per-provider fields of `ProvIn` that stay open** (tables mode `false`): register facts, the
reach of one pass, gate one at the record closures, `RotSupp`. -/
structure ProvRest (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) : Prop where
  reg : ∀ k < jOf F.par e, RegF (runR F par' γ L e r R (fun _ _ => false) y k)
  pass : ∀ k < jOf F.par e, Kz F par' γ L e r y (k + 1) ⊆
    zonePassR (WT F par' γ (ofBox e y)).P
      (cellInt (Kz F par' γ L e r y k) (runR F par' γ L e r R (fun _ _ => false) y k).Y.st)
      (runR F par' γ L e r R (fun _ _ => false) y k).Y
  hg : ∀ k < jOf F.par e, ∀ i, (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.part.phys
      ((runR F par' γ L e r R (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
        Kz F par' γ L e r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R (fun _ _ => false) y k).F
        (runR F par' γ L e r R (fun _ _ => false) y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R (fun _ _ => false) y k).Y i).Nonempty → c.2 = 1
  rot : ∀ k < jOf F.par e, RotSupp
    (fun c => R k c (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R (fun _ _ => false) y k)))
    ((decH r.1).trips k) (Kz F par' γ L e r y (k + 1))

/-- **`ProvIn` of the own provider**, `step` discharged. -/
theorem provIn_own {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (S : PairIn F par' γ L e r y)
    (P : ProvRest F par' γ L e r y (ownAt F γ L e y)) :
    QRS5Z.ProvIn F par' γ L e r y (ownAt F γ L e y) (fun _ _ => false) where
  step := fun k hk => zcStepP_own hL hW RR hk (S.asg k hk) (P.rot k hk)
  reg := P.reg
  pass := P.pass
  hg := P.hg
  asg := S.asg
  rot := P.rot
  span0 := S.span0

/-- **`ProvIn` of the intermediate provider `ringFrz T ownAt false x y`**, `step` discharged. -/
theorem provIn_ringFrz {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j)
    {x y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (T : Bix → Prop)
    (hTT : ∀ j q, Tested F γ L e r y j q → T (j, q)) (S : PairIn F par' γ L e r y)
    (P : ProvRest F par' γ L e r y (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)) :
    QRS5Z.ProvIn F par' γ L e r y (QPD8b.ringFrz F par' γ L e r T (ownAt F γ L e) (fun _ _ => false) x y)
      (fun _ _ => false) where
  step := fun k hk => zcStepP_ringFrz hL hW RR T hTT hk (S.asg k hk) (P.rot k hk)
  reg := P.reg
  pass := P.pass
  hg := P.hg
  asg := S.asg
  rot := P.rot
  span0 := S.span0

end Asm

end QRS5S
