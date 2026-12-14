import imbrie.QPRun
import imbrie.QPRaise
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QCInv
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QCRem
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QCIso

/-! # QCWit · the pending ledger of the own run at a WITNESS; a core inside the principal's context is tested

**1. The own run at a witness.** `QCIso.pendIso_provider` compares the provider run at the input `x` with the
canonical run at the sample `ofBox e x`. A witness of a row is a full sample `ω` (with its own canonical
history); its box coordinates are `x`, and the canonical run to compare with is the one AT `ω`.
* `isoAt_param`: `QCIso.IsoAt` reads the parameters only through the floor `P.b`.
* **`pendIso_witness`**: for any sample `ω` (`UnitBox ω`), any input `x`, any provider and table modes: from
  `LegalRunHyp`, `G + C_org ≤ A`, `hsub` (the births of the local history at clock `k` are births of
  `F.logAt γ ω L (j+1)`), `hk` (same PX clock), `hag : PendAgree … (passZ F γ ω L j) (zR … x k) …`, (J2).pend
  (`hsup`) and guard locality of the rotations (`hrot`): `Tall` of the provider step fixes every `LowStay`
  record. At a witness `ω` of the row with `x = sample (coords e) ω`, `hsub`, `hk` and `hag` are what the
  Type I agreement of the local run with the canonical run (at witnesses) has to supply.
* `pendOffNz_witness`: the same data give `QCIso.PendOffNz` at the guards for `zR … x k`: the pointwise
  condition that defines the domain on which the own run has `PendIso` (see the report).

**2. Ring cores.** Upstream `QPDRO1`: a birth of an earlier clock whose guard lies in the context `I_g = ctxG`
of a principal has its box inside the principal's box (`boxS_sub_boxG`, from `pad_le_reach`); births in the
collar `Q ∖ I_g` are ring births. So:
* **`tst_of_ctx`**: a birth `(k, q)` of the local history with `k < jOf` whose guard lies in the context of
  a principal of the row at the input `x` is TESTED (`QUO2a.Tst`), given the clock facts `ClockStmt`.
  A core row's core contains a changed site of the principal's booking `Σ_g`; if its guard lies in one cell
  of `Σ_g` (the guard of a birth is a cell of every later partition, hypothesis `hlo`/`hhi` here), it lies in
  `I(Σ_g) ⊆ ctxG`, hence the core is tested: a core row never has a ring core.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators NNReal
open Matrix MBL
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRaise

namespace QCWit
open I1OpStep I1OpRun I1WRun QCInv QUO2aRun QUO2a QCRem QCIso QPT1Price QPRLT1 QPRLK

variable {L : ℕ}

/-! ## 1. The own run at a witness -/

/-- `IsoAt` reads the parameters only through the floor `b`. -/
theorem isoAt_param {P P' : PX.Params} {Z : GState L} {bs : List Trip} (hb : P'.b = P.b)
    (h : IsoAt P Z bs) : IsoAt P' Z bs := by
  intro b hbm q hg h0 hm
  rw [hb] at hg
  exact h b hbm q hg h0 hm

section Wit
variable {F : RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts} (par' : I1FRun.Params) (e : CD.Key)
  (r : RowKey)

/-- **Isolation for the provider run at the input `x`, through an agreement with the canonical run at a
sample `ω`.** -/
theorem isoAt_witness (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    {ω : Disorder} (hω : AJGood.UnitBox ω) (k j : ℕ)
    (hsub : ∀ b ∈ birthsAt (decH r.1) k, b ∈ births (F.logAt γ ω L (j + 1)))
    (hk : (zR F par' γ L e r R cn x k).st.k = (passZ F γ ω L j).st.k)
    (hag : PendAgree (F.Pr γ (ofBox e x)) (passZ F γ ω L j) (zR F par' γ L e r R cn x k)
      (birthsAt (decH r.1) k)) :
    IsoAt (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) (birthsAt (decH r.1) k) :=
  isoAt_of_agree hk (liveAll_zR F par' γ L e r R cn x k)
    (isoAt_param (P := F.Pr γ ω) rfl ((isoAt_canon h hA hω L j).mono hsub)) hag

/-- **`PendOffNz` at the guards for the provider run at `x`**, from the agreement with the canonical run
at `ω`. -/
theorem pendOffNz_witness (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    {ω : Disorder} (hω : AJGood.UnitBox ω) (k j : ℕ)
    (hsub : ∀ b ∈ birthsAt (decH r.1) k, b ∈ births (F.logAt γ ω L (j + 1)))
    (hk : (zR F par' γ L e r R cn x k).st.k = (passZ F γ ω L j).st.k)
    (hag : PendAgree (F.Pr γ (ofBox e x)) (passZ F γ ω L j) (zR F par' γ L e r R cn x k)
      (birthsAt (decH r.1) k)) :
    PendOffNz (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) (birthsAt (decH r.1) k)
      (fun τ => clip L ((birthsAt (decH r.1) k).get τ.1).2.2) :=
  off_of_iso (isoAt_witness par' e r h hA R cn x hω k j hsub hk hag)

/-- **`PendIso` at a step of the provider run at the input `x`, from the canonical run at a sample `ω`**
(for a witness `ω` of the row: `x = sample (coords e) ω`). -/
theorem pendIso_witness (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    {ω : Disorder} (hω : AJGood.UnitBox ω) (k j : ℕ) (R' : PP.Reg)
    (hsub : ∀ b ∈ birthsAt (decH r.1) k, b ∈ births (F.logAt γ ω L (j + 1)))
    (hk : (zR F par' γ L e r R cn x k).st.k = (passZ F γ ω L j).st.k)
    (hag : PendAgree (F.Pr γ (ofBox e x)) (passZ F γ ω L j) (zR F par' γ L e r R cn x k)
      (birthsAt (decH r.1) k))
    (hsup : ∀ q, MFI.SupportedOn
      ((zR F par' γ L e r R cn x k).st.part.phys ((zR F par' γ L e r R cn x k).st.pend.entry q).base)
      ((zR F par' γ L e r R cn x k).st.pend.entry q).op)
    (hrot : ∀ τ : TIx L (birthsAt (decH r.1) k),
      MFI.SupportedOn (clip L ((birthsAt (decH r.1) k).get τ.1).2.2)
        (R k ((birthsAt (decH r.1) k).get τ.1) (zR F par' γ L e r R cn x k) : Op L))
    (q : (zR F par' γ L e r R cn x k).st.pend.idx)
    (hq : LowStay (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) (birthsAt (decH r.1) k) q) :
    ((stepDataT (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) R' (birthsAt (decH r.1) k)
          (fun i => R k ((birthsAt (decH r.1) k).get i) (zR F par' γ L e r R cn x k))).Tall : Op L) *
        ((zR F par' γ L e r R cn x k).st.pend.entry q).op *
        star ((stepDataT (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) R'
          (birthsAt (decH r.1) k)
          (fun i => R k ((birthsAt (decH r.1) k).get i) (zR F par' γ L e r R cn x k))).Tall : Op L) =
      ((zR F par' γ L e r R cn x k).st.pend.entry q).op :=
  pendIsoT_of_iso _ _ R' _ _ hsup hrot
    (isoAt_witness par' e r h hA R cn x hω k j hsub hk hag) q hq

end Wit

/-! ## 2. A birth whose guard lies in the principal's context is tested -/

section Tested
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **A birth of the local history at a clock `k < jOf` whose guard lies in the context `I_g` of a
principal of the row (at the input `x`) is tested** (`QUO2a.Tst`): its box lies in `Q` (upstream
`QPDRO1.boxS_sub_boxG`). -/
theorem tst_of_ctx (hc : QPDRO1.ClockStmt F γ) (e : CD.Key) (n : ℕ) (r : RowKey'')
    (x : coords e → ℝ) {k : ℕ} {q : Trip} (hq : q ∈ birthsAt (decH r.1.1) k)
    (hkj : k < jOf F.par e)
    {i : (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.ord.idx}
    (hi : IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
      (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i)
    (hlo : (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
      (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).lo ≤ q.2.2.lo)
    (hhi : q.2.2.hi ≤ (ctxG (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
      (runL F par' γ L e r.1 x (jOf F.par e)).Y.st i).hi)
    (hL : 0 < L) (hS1 : q.2.2.lo ≤ (L : ℤ) - 1) (hS2 : 0 ≤ q.2.2.hi) :
    Tst F γ L e r.1 (k, q) := by
  refine ⟨hq, hkj, ?_⟩
  rw [← QPDRO1.boxG_sites_eq F γ hi.1]
  have hk2 : (runL F par' γ L e r.1 x (jOf F.par e)).Y.st.k = jOf F.par e + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) (jOf F.par e)
  exact QPDRO1.boxS_sub_boxG F.bp (F.Pr γ (ofBox e x)) _ _ i q.2.2 (by omega)
    (by have := hc.1; omega) (hc.2 _ _) hlo hhi hL hS1 hS2

end Tested

end QCWit
