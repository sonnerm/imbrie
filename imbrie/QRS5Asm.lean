import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRS5OW4
import imbrie.QRS5VPass
import imbrie.QRS5VPassL
import imbrie.QRS5W5Span
import imbrie.QRS5W5Zone
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.QUO2aRun

/-! # QRS5Asm · assembly of the S5 results at `F3g`

New file; no frozen statement is changed. Items: `PostSpanStmt` (from `ps_postSpan`, `s = 3` by `rfl`);
`PairIn` from `AsgTstStmt` and `span0`; W5 with `zoneN_proved`; the A3 consumers without `RecSpanL`
(discharged by `QRS5R.recSpanL2_F3g`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QRS5Asm

open QUO2aRun QPRun QPT1Price QPRLK
open QUGCbStmt QUGCeZone ImbrieModel.SLPolar

variable {L : ℕ}

/-! ## 1. `PostSpanStmt` -/

theorem postSpan_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    QRS5W5.PostSpanStmt (QXFinal3.F3g Crec P q) par' γ L e :=
  QRS5W5.ps_postSpan fun _ => le_of_eq rfl

/-! ## 2. `PairIn` from `AsgTstStmt` and `span0` -/

theorem pairIn_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (h3 : QRS5W5.AsgTstStmt (QXFinal3.F3g Crec P q) par' γ L e) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r)
    (hspan : ∀ j ≤ jOf (QXFinal3.F3g Crec P q).par e,
      AtomSpan (partF (QXFinal3.F3g Crec P q) par' γ L e r.1 y)
        (runLD (QXFinal3.F3g Crec P q) par' γ L e r.1 ((QXFinal3.F3g Crec P q).D L) y j).Y
        (3 * aR (QXFinal3.F3g Crec P q) γ e y (j + 1))) :
    QRS5S.PairIn (QXFinal3.F3g Crec P q) par' γ L e r.1 y :=
  QRS5W5.pairIn_of_leaves (QUDRFin.legal_F3g P q hγ) (postSpan_F3g P q par' γ L e) QRS5W5.ps_pendIn h3
    hne hy hspan

/-! ## 3. W5 with `zoneN_proved` -/

theorem hgFrzR_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    QRS5O.HgFrzStmtR (QXFinal3.F3g Crec P q) par' γ L e :=
  QRS5W5.hgFrzR_F3g P q par' γ L e QRS5W5.zoneN_proved

/-! ## 4. A3: the consumers without `RecSpanL` -/

/-- `HgOwnStmt` with the family's `LegalRunHyp` (as `HgOwnStmtR`; the former frozen `QRS5V.HgOwnStmt`, removed as
unused and now in the attic, has none) and no
`RecSpanL` hypothesis. -/
def HgOwnStmtK (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) : Prop :=
  ∀ {Cc θ0 β' : ℝ} {Kc : Count.Consts}, FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc →
  ∀ (n : ℕ) (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → ∀ y ∈ Dr'' F par' γ L e n r,
    QRS5S.PairIn F par' γ L e r.1 y →
    ∀ k < jOf F.par e, ∀ i,
      (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).Y.st.part.phys
        ((runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
          Kz F par' γ L e r.1 y (k + 1) →
      ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).F
          (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).gt,
        (c.1 ∩ QULocShell.recClos (runR F par' γ L e r.1 (ownAt F γ L e y) (fun _ _ => false) y k).Y i).Nonempty →
          c.2 = 1

theorem hgOwnK_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) :
    HgOwnStmtK (QXFinal3.F3g Crec P q) par' γ L e := by
  intro Cc θ0 β' Kc hL n r hne y hy hPair k hk i hi c hc hmeet
  have hmono : ∀ k, aR (QXFinal3.F3g Crec P q) γ e y k ≤ aR (QXFinal3.F3g Crec P q) γ e y (k + 1) := fun k => by
    show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
    have h := (QPConstEx.aT_ratio_nat k).1
    omega
  refine QRS5O.hgOwnR_F3g P q par' γ L e hL n r hne y hy hPair ?_ k hk i ?_ c hc hmeet
  · exact QRS5R.recSpanL2_row hL (fun ω => le_of_eq (rfl : ((QXFinal3.F3g Crec P q).Pr γ ω).s = 3)) hne hy
  · rw [← QRS5R.Kz_eq_KzO_ovRec (QXFinal3.F3g Crec P q) γ e par' L r.1 y hmono]
    exact hi

theorem hres_D8_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (T : Bix → Prop)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hpair : ∀ y ∈ D, QRS5S.PairIn (QXFinal3.F3g Crec P q) par' γ L e r.1 y)
    (hown : ∀ y ∈ D, QRS5V.ProvRG (QXFinal3.F3g Crec P q) par' γ L e r.1 y
      (ownAt (QXFinal3.F3g Crec P q) γ L e y))
    (hfrz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5V.ProvRG (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T (ownAt (QXFinal3.F3g Crec P q) γ L e)
          (fun _ _ => false) x (dil S u x))) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
          (ownAt (QXFinal3.F3g Crec P q) γ L e (dil S u x)) (fun _ _ => false) ∧
        QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
          (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T (ownAt (QXFinal3.F3g Crec P q) γ L e)
            (fun _ _ => false) x (dil S u x)) (fun _ _ => false) :=
  QRS5V.hres_D8_root_F3g P q hγ hne hD S T hTT hpair
    (fun y hy => QRS5V.passL_F3g P q hγ hne (hD hy) (hpair y hy)) hown hfrz

end QRS5Asm
