import imbrie.QRLEStart
import imbrie.QRGLHom
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QUO2aRun
import imbrie.QPFRow
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QRM11L

/-! # QRLECons · the consumers of the locality engine: `BirthLocHomR`, `BirthLocOwnR`, the bridge, the row sides

Log: `imbrie/QR_LE_log.md` §6. New file; no existing file edited.

* **The bridge** (`piv_sub_hist_recC`): at every record class the pivots are births of the history
  (`QUBxRowsRef.recSt_piv`: `piv = hist.filter τ.piv`). Hence **`birthLocOwnR_of_homR`**: M11L's `BirthLocOwnR` is
  the case `b = bv` of `QRGLHom.BirthLocHomR` (given `bv ∈ c.hist`), and `allRec_birthLocOwnR_of_homR` at
  `AllRec` (no hypothesis left).
* **The engine gives `BirthLocHomR`** (`birthLocHomR_of_engine`) from `LocOps` and the frozen fact leaf
  `HomLocFacts` (per birth and pair of disorders agreeing on its read set: boxes, zones and the clock facts of the two
  M11L sides up to a clock past `b.k`, and the assigned items of `b` inside the last pass box on both sides). The
  start of the run facts is supplied by START (`start_mSide`).
* **The row sides** (`rSide`, `run_rSide`): the provider run of a formal row (`QPFRow.runG`, any provider and table
  modes: the gauge copy and the own run of (a)) is the engine's run with the identity filter.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QUO2aRun

namespace QRLE
open QPFRow QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC QPBXTCStop QRM11L

/-! ## 1. The bridge `c.piv ⊆ c.hist` -/

section Bridge
variable {F : RuleFam} {γ : ℝ}

/-- **At a record class, every pivot is a birth of the history.** -/
theorem piv_sub_hist_recC {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {pv : PX.FH.BirthRec → Bool} {keep : SInfo L → Bool} {τ : CLEx L} {b : PX.FH.BirthRec}
    (hb : b ∈ (recC F γ L ω j i pv keep τ).piv) : b ∈ (recC F γ L ω j i pv keep τ).hist := by
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  have eP : (recC F γ L ω j i pv keep τ).piv =
      (locHist F γ L ω j (key F γ ω L j i)).filter (codeOfC F γ L ω j i pv keep τ).piv :=
    QUBxRowsRef.recSt_piv F γ L ω j i _
  rw [eP] at hb
  rw [eH]
  exact (List.mem_filter.1 hb).1

variable {T : T2Par} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **`BirthLocOwnR` is the case `b = bv` of `BirthLocHomR`**, given that the pivots are births of the history. -/
theorem birthLocOwnR_of_homR {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    (hL : QRGLHom.BirthLocHomR T F γ G C dstar L e n c) (hpiv : ∀ b ∈ c.piv, b ∈ c.hist) :
    BirthLocOwnR T F γ G C dstar L e n c :=
  fun P hP v b hb ω ω' hω => hL P hP v b hb b (hpiv b hb.1) hb.2.1 (subset_refl _) ω ω' hω

/-- **At every record class** (the bridge discharged). -/
theorem allRec_birthLocOwnR_of_homR {cut : CutFam F γ}
    (hL : AllRec F γ cut fun L e n c => QRGLHom.BirthLocHomR T F γ G C dstar L e n c) :
    AllRec F γ cut fun L e n c => BirthLocOwnR T F γ G C dstar L e n c :=
  fun L ω j i t hcap pv τ hτ hne keep =>
    birthLocOwnR_of_homR (hL L ω j i t hcap pv τ hτ hne keep) fun _ hb => piv_sub_hist_recC hb

end Bridge

/-! ## 2. The engine gives `BirthLocHomR` -/

section Hom
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **The fact leaf of `BirthLocHomR` (FROZEN, not proved)**: at an admissible plan, an own core `bv` of `v`, a birth
`b` of the history nested in `bbox_bv` below the row's clock, and two disorders agreeing on `b`'s read set, there are
boxes `K ⊇ Km ⊇ K(·+1)`, zones and a horizon `N > b.k` with the clock facts of the two M11L sides (`LocRun`: the
difference sources, the zone supports, `NearOK`, `PrimSide`, `GuardSepZ`, `BoxOK`, `RotSupp`, the radii), and the
items assigned to `b` inside the last pass box `Km b.k` on both sides. (The geometry: Lemma R's shrinking boxes from
`clip (bbox b)`; the margin `bbox b ⊆ bbox bv` is not needed by the engine itself.) -/
def HomLocFacts (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (bv : PX.FH.BirthRec),
    CoreOwnAtP G P v bv → ∀ b ∈ c.hist, b.k < (c.rows.get v).t →
      QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S →
      ∀ ω ω' : Disorder, AgreeRd F γ L b ω ω' →
        ∃ (K Km Zr Zr' Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ), b.k < N ∧
          LocRun T.fp 0 c.hist (mSide T F γ L e c ω) (mSide T F γ L e c ω') K Km Zr Zr' Zq Zq' N ∧
          QPGLoc.AsgIn (WT F T.fp γ ω).P (Km b.k) (zD T F γ L e c ω b.k) b.C b.B ∧
          QPGLoc.AsgIn (WT F T.fp γ ω').P (Km b.k) (zD T F γ L e c ω' b.k) b.C b.B

variable {T F γ}

/-- **`BirthLocHomR` from the engine** (`LocOps` at the split parameters `T.fp`) and the fact leaf. -/
theorem birthLocHomR_of_engine {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hO : LocOps T.fp) (hF : HomLocFacts T F γ G C dstar L e n c) :
    QRGLHom.BirthLocHomR T F γ G C dstar L e n c := by
  intro P hP v bv hbv b hb hbt hbb ω ω' hω
  obtain ⟨K, Km, Zr, Zr', Zq, Zq', N, hN, hR, ha, ha'⟩ := hF P hP v bv hbv b hb hbt hbb ω ω' hω
  have hY := locZ_of_ops hO hR hN
  rw [zst_mSide, zst_mSide] at hY
  obtain ⟨el, hv⟩ := hY.1
  exact ⟨Km b.k, el, hv, ha, ha'⟩

/-- **`BirthLocOwnR` from the engine** (the bridge `bv ∈ c.hist`). -/
theorem birthLocOwnR_of_engine {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hO : LocOps T.fp) (hF : HomLocFacts T F γ G C dstar L e n c)
    (hpiv : ∀ b ∈ c.piv, b ∈ c.hist) : BirthLocOwnR T F γ G C dstar L e n c :=
  birthLocOwnR_of_homR (birthLocHomR_of_engine hO hF) hpiv

/-- **The start of the run facts** of two M11L sides, from START: two disorders agreeing on the blocks of `K0`. -/
theorem start_mSide {L : ℕ} (e : CD.Key) (c : T2Class) {ω ω' : Disorder} {K0 : Finset (Fin L)}
    (hs : QULcIso.SampAgree K0 0 ω ω') :
    LocInv K0 (run T.fp 0 c.hist (mSide T F γ L e c ω) 0) (run T.fp 0 c.hist (mSide T F γ L e c ω') 0) :=
  locStart L (WT F T.fp γ ω).P (WT F T.fp γ ω').P (F.n γ) (maskFn (Qu e) c) ω ω' 0 (F.plus L) K0 rfl hs

end Hom

/-! ## 3. The row sides (for (a): the gauge copy and the own run of a formal row) -/

section Row
variable (ρ : FormalRow)

/-- **The side of a formal row** with any provider and table modes, identity filter. -/
def rSide (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : Side ρ.L :=
  ⟨W ρ y, R, cn, ρ.emb y, fun _ => id, start ρ y⟩

theorem run_rSide (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (k : ℕ) :
    run ρ.par' 0 ρ.hist (rSide ρ R cn y) k = runG ρ R cn y k := by
  unfold run rSide runG
  exact QPFRowRing.wRunF_id _ _ _ _ _ _ _ _ _ _

end Row

end QRLE
