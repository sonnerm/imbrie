import imbrie.QRCSP
import imbrie.QRD3B
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRLT1
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QXFinal3

/-! # QRCSDShape · the side-parametric shape of the collar strip (CD_s^Rel freeze, item 1)

Log: `QR_CSD_log.md` §1. Shape from `QR_CSM_log.md` §4 (Job M), amended per `QR_ADVISOR.md` §9 and `QR_CSR_log.md`
(Job R: PadRel folded into CD_s^Rel, so the pad leaf has no separate `PadRel` conjunct).

* `Side`, `colS` (`lo e` / `hi e + 1`), `padS` (`lo e − 1` / `hi e + 2`), the inward distance `dS`, the window
  `InWin` (`0 ≤ dS ≤ wid e`, i.e. `[lo e, hi e + 1]`), `padBeyond` (H5: `B_τ` strictly beyond the pad side's collar).
* `StripAt Z e B S`: the strip's conclusion at ONE state (every non-table atom of `Z` assigned to `B` acts inside
  `S ∪ freeDec Z e`). Every strip of the project is a `∀ … , StripAt` at some run state.
* **Type I / M12 point strip**: the pad leaf `CollarStripPad s`.
* **Class strip, any filter family `fl`** (`QRD3B.ClsStripG`): the pad leaf `ClsStripPadG s fl`.

The core leaves (`CollarStripCore`, `ClsStripCoreG`), their combination lemmas and instances, `Side.opp` and
`dS_colOpp` were removed as unused (now in the attic).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun QPRun QPT1Def QPT1Price QPRLT1 QXFinal3 QPT2Cat QPT2Cover
  QPRLT2

/-! ## 1. Sides, collar and pad sites, inward distance, window -/

/-- The collar side: `L` = the collar `c = lo e`, `R` = the mirror collar `hi e + 1`. -/
inductive Side | L | R
  deriving DecidableEq

/-- The collar site of side `s`: `lo e` (L), `hi e + 1` (R). -/
def colS : Side → CD.Key → ℤ
  | .L, e => CD.lo e
  | .R, e => CD.hi e + 1

/-- The pad site of side `s`: one step outward of the collar, `lo e − 1` (L), `hi e + 2` (R). -/
def padS : Side → CD.Key → ℤ
  | .L, e => CD.lo e - 1
  | .R, e => CD.hi e + 2

/-- The inward distance from the collar of side `s` (`z − lo e` on L, `hi e + 1 − z` on R). Outward = negative. -/
def dS : Side → CD.Key → ℤ → ℤ
  | .L, e, z => z - CD.lo e
  | .R, e, z => CD.hi e + 1 - z

/-- The width of the window `[lo e, hi e + 1]`: the inward distance of the opposite collar. -/
def wid (e : CD.Key) : ℤ := CD.hi e + 1 - CD.lo e

/-- The window of the comparison (H8): sites between the two collars, `0 ≤ dS ≤ wid`. Side-free as a set. -/
def InWin (s : Side) (e : CD.Key) (z : ℤ) : Prop := 0 ≤ dS s e z ∧ dS s e z ≤ wid e

theorem dS_col (s : Side) (e : CD.Key) : dS s e (colS s e) = 0 := by
  cases s <;> simp [dS, colS]

theorem dS_pad (s : Side) (e : CD.Key) : dS s e (padS s e) = -1 := by
  cases s <;> simp [dS, padS]

theorem inWin_iff (s : Side) (e : CD.Key) (z : ℤ) : InWin s e z ↔ CD.lo e ≤ z ∧ z ≤ CD.hi e + 1 := by
  cases s <;> simp only [InWin, dS, wid] <;> constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **H5, the pad setting**: the birth interval `B` lies strictly beyond the collar of side `s`
(`B.hi < lo e` on L, `hi e + 1 < B.lo` on R), i.e. every site of `B` has negative inward distance. -/
def padBeyond : Side → CD.Key → PP.Iv → Prop
  | .L, e, B => B.hi < CD.lo e
  | .R, e, B => CD.hi e + 1 < B.lo

theorem dS_neg_of_padBeyond {s : Side} {e : CD.Key} {B : PP.Iv} (h : padBeyond s e B) {z : ℤ}
    (hz : B.lo ≤ z ∧ z ≤ B.hi) : dS s e z < 0 := by
  cases s <;> simp only [padBeyond] at h <;> simp only [dS] <;> omega

/-! ## 2. The strip at one state -/

/-- **The strip's conclusion at one state** `Z`: every non-table atom of `Z` assigned (G5) to `B` acts inside
`S ∪ freeDec Z e`. -/
def StripAt {L : ℕ} (Z : GState L) (e : CD.Key) (B : PP.Iv) (S : Finset (Fin L)) : Prop :=
  ∀ a : Z.st.aIdx, AsgAtom Z B a → ¬ (Z.st.atom a).IsTable →
    MFI.SupportedOn (S ∪ QRCov.freeDec Z e) (Z.st.atom a).op

/-- The three-way split of a birth interval: pad on L, pad on R, or neither (the core). Pure case analysis. -/
theorem split3 (e : CD.Key) (B : PP.Iv) {P : Prop} (hL : padBeyond .L e B → P) (hR : padBeyond .R e B → P)
    (hC : ¬ padBeyond .L e B → ¬ padBeyond .R e B → P) : P := by
  by_cases h1 : padBeyond .L e B
  · exact hL h1
  by_cases h2 : padBeyond .R e B
  · exact hR h2
  exact hC h1 h2

/-! ## 3. The Type I / M12 point strip (`QRCSP.CollarStripPtD`) -/

section Pt
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The pad leaf of side `s`** (`CollarStripPtD` at births with `padBeyond s e (tB τ)`). PadRel is folded in
(Job R): the local side of its comparison lemma `CD_s^Rel` includes released and pending-derived records. -/
def CollarStripPad (s : Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j →
    ∀ y : coords e → ℝ, QRCSP.PtD (F3g Crec P q) par' γ L e r y →
    ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

end Pt

/-! ## 4. The class strip, any filter family (`QRD3B.ClsStripG`) -/

section Cls
open QRD3B

/-- **The class pad leaf of side `s`, filter family `fl`** (both class states: the filtered completed class state
`ZCg … fl` and the formal class state `QRCov.ZF`), at births with `padBeyond s`. -/
def ClsStripPadG (s : Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (fl : FlFam) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k →
      (∀ τ : TIx L (birthsAt c.hist k), padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        StripAt (ZCg T F γ fl L ω j i c k) (key F γ ω L j i) (tB τ)
          (clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k)) ∧
      (∀ τ : TIx L (birthsAt c.hist k), padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        StripAt (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i) (tB τ)
          (clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k))

end Cls

end QRCSD
