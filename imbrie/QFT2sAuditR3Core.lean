import imbrie.QFT2sZIdB
import imbrie.QFT2sZIdC

/-! # QFT2sAuditR3Core · lead's audit of round 3, the core leaf: one point core leaf at the zone constant 4000
serves geo, Type I and the completed half of the class core

Log: `QF_T2S_log_r3F.md` §10 (Fable lead, round 3 audit). New file; nothing existing is edited.

Worker ZId (Part C) showed `KmC … 0 4000 ⊆ KmBg … 833 0`: the class zone box is the SMALLER one, so the
completed half of `QFT2sClsBk.ClsCoreB` does not follow from the point core leaf `QFT2sAuditR2.CoreSK` (zone
constant 833). Here the point core leaf is restated with the zone constant as a parameter (`CoreSKc K cp`;
`CoreSKc K 833 = CoreSK K`, `Iff.rfl`). It is antitone in the constant (`coreSKc_mono`), so

* `coreSK_of_c4000`: the leaf at 4000 gives the leaf of record of geo and Type I (833);
* `clsCoreC_of_pt`: the leaf at 4000 (at `par' = (T3g …).fp`, keys `KQ`) and the gap tests `ClsTestsStmt` give the
  completed half `ClsCoreC` of the class core leaf (the state identity `QFT2sZId.clsStateId`; the hypothesis
  `¬ boxS ⊆ resBox e` of the point leaf from `¬ clip S ⊆ KmC` by `QUFinP.hSm_Bg` at `cp = 4000`).

So with **`CoreSKc KQ 4000`** as the point core leaf, the completed halves of all three class leaves are
instances of the point leaves. Whether the point core leaf is TRUE at 4000 is not decided here (nor at 833);
this file only shows that the stronger constant costs nothing downstream and removes one leaf.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sAuditR3Core

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QLRun QUZ QPConstEx QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2
open QRD3B (OpInAt ZoneAt ZCg flId)

/-! ## 1. The class core leaf per class state -/

/-- **The completed half of `QFT2sClsBk.ClsCoreB`** (the first conjunct, state `ZCg … flId`). -/
def ClsCoreC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), ¬ QRCSD.padBeyond .L (key F γ ω L j i) (tB τ) →
        ¬ QRCSD.padBeyond .R (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ flId L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ flId L ω j i c k) (key F γ ω L j i))
          ((ZCg T F γ flId L ω j i c k).st.atom a).op

/-- **The formal half of `QFT2sClsBk.ClsCoreB`** (the second conjunct, state `QRCov.ZF`). -/
def ClsCoreF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), ¬ QRCSD.padBeyond .L (key F γ ω L j i) (tB τ) →
        ¬ QRCSD.padBeyond .R (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op

/-- The two halves are `QFT2sClsBk.ClsCoreB` (the split loses nothing). -/
theorem clsCoreB_iff {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} :
    QFT2sClsBk.ClsCoreB T F γ r0 cp ↔ ClsCoreC T F γ r0 cp ∧ ClsCoreF T F γ r0 cp :=
  ⟨fun h => ⟨fun L ω j i t hj hf c hc k hk hk1 hop hz => (h L ω j i t hj hf c hc k hk hk1 hop hz).1,
      fun L ω j i t hj hf c hc k hk hk1 hop hz => (h L ω j i t hj hf c hc k hk hk1 hop hz).2⟩,
    fun h L ω j i t hj hf c hc k hk hk1 hop hz =>
      ⟨h.1 L ω j i t hj hf c hc k hk hk1 hop hz, h.2 L ω j i t hj hf c hc k hk hk1 hop hz⟩⟩

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-! ## 2. The point core leaf with the zone constant as a parameter -/

/-- **The point core leaf at the zone constant `cp`**: `QFT2sAuditR2.CoreSK K` with `KmBg … cp 0` in place of
`KmBg … 833 0`. -/
def CoreSKc (K : ℕ → CD.Key → Prop) (cp : ℕ) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) :
    Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → K L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → QFT2sStepF.OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        ¬ QRCSD.padBeyond .L e (tB τ) → ¬ QRCSD.padBeyond .R e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q cp 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- The point zone box is antitone in the zone constant. -/
theorem kmBg_anti (P : DisorderLaw) (q : Par) {cp cp' : ℕ} (h : cp ≤ cp') (L : ℕ) (e : CD.Key) (j k : ℕ) :
    QUFinP.KmBg Crec P q cp' 0 L e j k ⊆ QUFinP.KmBg Crec P q cp 0 L e j k :=
  QULd.inner_anti (QFT2sZIdC.dKm_mono 0 _ _ _ _ (QFT2sZIdC.pF_mono h) k)

/-- **The point core leaf is antitone in the zone constant**: the leaf at the larger constant (smaller box) is
the stronger statement. -/
theorem coreSKc_mono {K : ℕ → CD.Key → Prop} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    {cp cp' : ℕ} (h : cp ≤ cp') (H : CoreSKc Crec K cp' P q par' γ) : CoreSKc Crec K cp P q par' γ :=
  fun L e r ω Hh μ j hW hK y t ht ht1 hy hop τ i h1 h2 hb ha hnt =>
    QRCSD.supp_mono (H L e r ω Hh μ j hW hK y t ht ht1 hy hop τ i h1 h2 hb ha hnt)
      (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
        (kmBg_anti Crec P q h L e j t)) (Finset.Subset.refl _))

/-- **The point core leaf at 4000 gives the core leaf of record of geo and Type I** (833). -/
theorem coreSK_of_c4000 {K : ℕ → CD.Key → Prop} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (H : CoreSKc Crec K 4000 P q par' γ) : QFT2sAuditR2.CoreSK Crec K P q par' γ :=
  coreSKc_mono Crec (by norm_num) H

/-! ## 3. The completed half of the class core leaf from the point core leaf at 4000 -/

/-- **The completed class core leaf is an instance of the point core leaf at the zone constant 4000**, at the
class point `clsPt e ω`, canonical row key and canonical witness, given the gap tests below the clock. -/
theorem clsCoreC_of_pt (P : DisorderLaw) (q : Par) (γ : ℝ) (hγ : (F3g Crec P q).InRange γ)
    (hpt : CoreSKc Crec QFT2sAuditR2.KQ 4000 P q (T3g Crec P q).fp γ)
    (htests : QFT2sR3Frz.ClsTestsStmt Crec P q γ) :
    ClsCoreC (T3g Crec P q) (F3g Crec P q) γ 0 4000 := by
  intro L ω j i t hj hf c hc k hk hk1 hop hz τ hnL hnR hnotsub a ha hnt
  have hu : AJGood.UnitBox ω := hf.1
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW : RowWit (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ω
      (QPD4.hR (F3g Crec P q) γ ω L j) (SB.mask ((F3g Crec P q).n γ) ω) j :=
    QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
      (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hx := QRCC0.ofBox_sample_ext (key (F3g Crec P q) γ ω L j i) ω
  have hkj : k ≤ j := by omega
  have hid := QFT2sZId.clsStateId (Crec := Crec) P q γ hγ L ω hu j i c hc
  have hbs : ∀ m ≤ j, birthsAt c.hist m =
      birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) m :=
    fun m hm => QFT2sZIdB.births_cls_le (par' := (T3g Crec P q).fp) hc hQ hW hm
  -- the point condition PtDLt at the class point, clock k
  have hpt1 : ∀ z ∈ CD.box (key (F3g Crec P q) γ ω L j i), 0 ≤ z →
      QPCyl.BlockUnit (ofBox (key (F3g Crec P q) γ ω L j i)
        (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω)) z := by
    intro z _ _
    have h1 : ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) =
        ext (QuC (key (F3g Crec P q) γ ω L j i)) ω := hx
    rw [h1]
    exact QPCyl.unitBox_blockUnit (QUDelRun.unitBox_ext _ hu) z
  have hpt2 : ∀ z ∈ resBox (key (F3g Crec P q) γ ω L j i),
      z ∈ (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).2.1 →
      ((F3g Crec P q).n γ).τ0 ≤ |transverse (ofBox (key (F3g Crec P q) γ ω L j i)
        (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω)) z| := by
    intro z hzr hzm
    have h1 : ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) =
        ext (QuC (key (F3g Crec P q) γ ω L j i)) ω := hx
    rw [h1]
    have hzq : z ∈ QuC (key (F3g Crec P q) γ ω L j i) :=
      Qu_subset_QuC _ (show z ∈ Qu (key (F3g Crec P q) γ ω L j i) from hzr)
    have e2 := (blockEq_ext (QuC (key (F3g Crec P q) γ ω L j i)) ω z hzq).2.1
    rw [← e2]
    have hzm' : z ∈ maskQ (key (F3g Crec P q) γ ω L j i) (SB.mask ((F3g Crec P q).n γ) ω) := hzm
    have hh := by simpa [maskQ, Finset.mem_filter, PX.SB.mask, Birth.Stage.hardMask, decide_eq_true_eq] using hzm'
    exact hh.2
  have hpt3 : QFTyIPC.TestsLt (F3g Crec P q) (T3g Crec P q).fp γ L
      (ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω))
      (maskL (key (F3g Crec P q) γ ω L j i)
        (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)))
      (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1)
      (key (F3g Crec P q) γ ω L j i) k := by
    have h1 : ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) =
        ext (QuC (key (F3g Crec P q) γ ω L j i)) ω := hx
    rw [h1]
    exact htests L ω j i t hj hf c hc k hk hk1 hop
  -- the operator clause of the local run below k
  have hbelow : QFT2sStepF.OpBelow Crec P q (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i))
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k := by
    intro m hmk
    have hopm := (hop m hmk).1
    exact QFT2sZIdB.xfer_op (hbs m (by omega)) (hid m (by omega)) hopm
  have key_aux : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv))
      (hbk : bs = birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) k)
      (τ : TIx L bs) (Z : GState L)
      (hZ : Z = QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
        (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
        (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k) (a : Z.st.aIdx),
      ¬ QRCSD.padBeyond .L (key (F3g Crec P q) γ ω L j i) (tB τ) →
      ¬ QRCSD.padBeyond .R (key (F3g Crec P q) γ ω L j i) (tB τ) →
      ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC (F3g Crec P q) γ 0 4000 L ω j i c k →
      AsgAtom Z (tB τ) a → ¬ (Z.st.atom a).IsTable →
      MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC (F3g Crec P q) γ 0 4000 L ω j i c k) ∪
          QRCov.freeDec Z (key (F3g Crec P q) γ ω L j i)) (Z.st.atom a).op := by
    intro bs hbk
    subst hbk
    intro τ Z hZ
    subst hZ
    intro a h1 h2 h3 ha' hnt'
    have hbox : ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (k + 1) (I1VCompose.tS τ)).sites ⊆
        resBox (key (F3g Crec P q) γ ω L j i) := fun hb =>
      h3 (QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 4000) (r0 := 0) (le_refl 4000) (by norm_num) L
        (key (F3g Crec P q) γ ω L j i) j
        (ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω)) k
        (I1VCompose.tS τ) hb)
    exact hpt L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ω
      (QPD4.hR (F3g Crec P q) γ ω L j) (SB.mask ((F3g Crec P q).n γ) ω) j hW hQ
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k
      (by have hJ : jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) = j := QUSur.jOf_wit hleg hW
          omega) hk1
      ⟨hpt1, hpt2, hpt3⟩ hbelow τ a h1 h2 hbox ha' hnt'
  exact key_aux _ (hbs k hkj) τ _ (hid k hkj) a hnL hnR hnotsub ha hnt

end F3g

end QFT2sAuditR3Core
