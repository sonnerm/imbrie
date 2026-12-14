import imbrie.QFT2sZId
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRLT1
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRD3B
import imbrie.QXFinal3

/-! # QFT2sZIdB · Part B: the completed class comparison from the point comparison of record

Log: `QF_T2S_ZID_log.md`. Worker `t2s-r3-zid` (QA workflow round 3). New file; nothing existing is edited.

`QFT2sR3Frz.ClsPadCmpOfPtStmt s`: `QFT2sAuditR2.PadBookSK KQ s` (at `par' = (T3g …).fp`) and `ClsTestsStmt` give
`ClsPadCmpC s` at `F3g`, `(r0, cp) = (0, 4000)`. The point is the class point `clsPt e ω`, the canonical row key
`rKey`, the canonical witness `rowWit_canon` (actual run); the state is moved from `ZCg … flId` to `passD` by
`QFT2sZId.clsStateId` (premise `UnitBox ω`, which `CapFail.1` supplies).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sZIdB

open ImbrieModel PX PX.PW PX.RS I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price QPRLT1 QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2
open QRD3B (OpInAt ZoneAt ZCg flId)

/-! ## 1. Transport lemmas -/

/-- The operator clause of a state `Z'` against a list `bs'` moves along equalities of the state and the list. -/
theorem xfer_op {L : ℕ} {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} (hb : bs' = bs) {Z Z' : GState L} (hZ : Z' = Z)
    (h : ∀ (τ : TIx L bs') (i : Z'.st.aIdx), AsgAtom Z' (tB τ) i → ¬ (Z'.st.atom i).IsTable →
      MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z'.st.atom i).op) :
    ∀ (τ : TIx L bs) (i : Z.st.aIdx), AsgAtom Z (tB τ) i → ¬ (Z.st.atom i).IsTable →
      MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z.st.atom i).op := by
  subst hb
  subst hZ
  exact h

/-- **The pad birth's box leaves the residual window**: a birth of the local history with a nonempty clip, strictly
beyond the collar of side `s`, has a site of `boxS` outside `resBox e` (`B ⊆ S`, `A5`; the site is in `B`). -/
theorem not_boxS_sub {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) {s : QRCSD.Side} {t : ℕ}
    (τ : TIx L (birthsAt (decH r.1) t)) (hpb : QRCSD.padBeyond s e (tB τ)) :
    ¬ (boxS F.bp (F.P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e := by
  intro hsub
  have hm := QUGCdReg.births_decH hW (List.get_mem (birthsAt (decH r.1) t) τ.1)
  obtain ⟨β, hβ, hk, hq⟩ := I1TAdm.mem_birthsAt.1 hm
  have hBS := (hW.2.1.recs β hβ).BS
  obtain ⟨z, hz⟩ := τ.2
  have hz' : (((birthsAt (decH r.1) t).get τ.1).2.1).lo ≤ (z.val : ℤ) ∧
      (z.val : ℤ) ≤ (((birthsAt (decH r.1) t).get τ.1).2.1).hi := mem_clip.1 hz
  have hq1 : ((birthsAt (decH r.1) t).get τ.1).2.1 = β.B := by rw [hq]
  have hq2 : ((birthsAt (decH r.1) t).get τ.1).2.2 = β.S := by rw [hq]
  rw [hq1] at hz'
  have hSz : (I1VCompose.tS τ).lo ≤ (z.val : ℤ) ∧ (z.val : ℤ) ≤ (I1VCompose.tS τ).hi := by
    have : I1VCompose.tS τ = β.S := hq2
    rw [this]
    obtain ⟨h1, h2⟩ := hBS
    omega
  have hmem : (z.val : ℤ) ∈ (boxS F.bp (F.P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites :=
    QULa.mem_boxOf_sites hSz.1 hSz.2 (by omega) (by have := z.isLt; omega)
  have hres := hsub hmem
  simp only [resBox, Finset.mem_Icc] at hres
  have hB : tB τ = β.B := hq1
  rw [hB] at hpb
  cases s <;> simp only [QRCSD.padBeyond] at hpb <;> omega

/-! ## 2. The births of the class history and of the canonical local history, every clock `≤ j` -/

theorem births_cls_le {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hcd : LocData F γ L ω j e c) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hW : RowWit F par' γ L e (QRM12ZL.rKey F γ ω L j e) ω (QPD4.hR F γ ω L j) (SB.mask (F.n γ) ω) j)
    {m : ℕ} (hm : m ≤ j) :
    birthsAt c.hist m = birthsAt (decH (QRM12ZL.rKey F γ ω L j e).1) m := by
  have h3 := decH_of_rowWit hW
  rw [hcd.1, h3]
  unfold locHist
  exact QRM12ZL.birthsAt_restrict_le hQ _ hm

/-! ## 3. The headline -/

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem clsPadCmpC_of_pt (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (γ : ℝ) :
    QFT2sR3Frz.ClsPadCmpOfPtStmt Crec s P q γ := by
  intro hγ hpt htests
  unfold QFT2sR3Frz.ClsPadCmpC
  intro L ω j i t hj hf c hc k hk hk1 hop hz τ hpb hnotsub a ha hnt hop0 hpadin
  have hu : AJGood.UnitBox ω := hf.1
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW : RowWit (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ω
      (QPD4.hR (F3g Crec P q) γ ω L j) (SB.mask ((F3g Crec P q).n γ) ω) j :=
    QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
      (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hJ : jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) = j := QUSur.jOf_wit hleg hW
  have hx := QRCC0.ofBox_sample_ext (key (F3g Crec P q) γ ω L j i) ω
  have hkj : k ≤ j := by omega
  have hid := QFT2sZId.clsStateId (Crec := Crec) P q γ hγ L ω hu j i c hc
  have hbs : ∀ m ≤ j, birthsAt c.hist m =
      birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) m :=
    fun m hm => births_cls_le (par' := (T3g Crec P q).fp) hc hQ hW hm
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
    exact xfer_op (hbs m (by omega)) (hid m (by omega)) hopm
  -- the pad hypothesis
  have key_aux : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv))
      (hbk : bs = birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) k)
      (τ : TIx L bs) (Z : GState L)
      (hZ : Z = QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
        (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
        (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k) (a : Z.st.aIdx),
      QRCSD.padBeyond s (key (F3g Crec P q) γ ω L j i) (tB τ) →
      AsgAtom Z (tB τ) a → ¬ (Z.st.atom a).IsTable → (Z.st.atom a).op ≠ 0 →
      QRCSD.PadIn s (key (F3g Crec P q) γ ω L j i) Z (Z.st.atom a).book →
      Z.st.part.phys (Z.st.atom a).book ⊆
        QRCSD.DomSet s (key (F3g Crec P q) γ ω L j i)
          (QFT2sR3Frz.clsW (T3g Crec P q) (F3g Crec P q) γ L ω j k (tB τ)) ∪
        QRCSD.ExtSet s (key (F3g Crec P q) γ ω L j i) := by
    intro bs hbk
    subst hbk
    intro τ Z hZ
    subst hZ
    intro a hpb' ha' hnt' hop0' hpadin'
    exact hpt L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ω
      (QPD4.hR (F3g Crec P q) γ ω L j) (SB.mask ((F3g Crec P q).n γ) ω) j hW hQ
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k (by omega) hk1
      ⟨hpt1, hpt2, hpt3⟩ hbelow τ a hpb' (not_boxS_sub hW τ hpb') ha' hnt' hop0' hpadin'
  exact key_aux _ (hbs k hkj) τ _ (hid k hkj) a hpb ha hnt hop0 hpadin

end Main

end QFT2sZIdB
