import imbrie.QRCSDBundle
import imbrie.QRCC0
import imbrie.QULnMeet
import imbrie.QULeftMech

/-! # QRCSDKey · the key bounds the collar strip's consumers can supply (part B of `QR_CSDHISTKEY_log.md`)

`CollarStripPad` / `CDRelAtomPt` quantify over every `e : CD.Key = ℕ × ℤ × ℤ`. Its consumers instantiate only
keys of two shapes, both `(boxG … i)`-keys of a principal `i`: the Type II key `key F γ ω L j i`
(`QRCSP.locRunHypG_recC_F3gD`, the class strip) and the Type I row key `e` of `rowBase`/`rowBase''`
(`PrincipalK`/`PrincipalK''`: `boxG.lo = lo e + 1`, `boxG.hi = hi e`).

**FINDING (the former `KeyBdStmt`, removed as unused and now in the attic, is not provable as stated).** `Bundle.KeyBd` asks `0 ≤ lo e`. A key clipped at the left end
has `lo e = −1` (`QULeftMech.key_lo_eq_neg_one_iff`), so `0 ≤ lo` fails for such keys on side `R`. What holds is
`KeyBdK`: `−1 ≤ lo e ∧ lo e + 1 ≤ hi e ∧ hi e < L` (with `0 < L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX PX.RS PX.RP QPRun QPT2Cover

namespace KeyB

variable {L : ℕ}

/-- The key bounds the consumers can supply: `Q` nonempty inside `Λ`, left end possibly clipped (`lo = −1`). -/
def KeyBdK (L : ℕ) (e : CD.Key) : Prop := -1 ≤ CD.lo e ∧ CD.lo e + 1 ≤ CD.hi e ∧ CD.hi e < L

/-- The context of any principal of a positive volume starts inside `Λ` (generic in the register and state). -/
theorem ctx_lo_le_gen (hL : 0 < L) (P : Params) (R : PP.Reg) (X : State L) (i : X.ord.idx) :
    (ctxG P R X i).lo ≤ (L : ℤ) - 1 := by
  obtain ⟨hp1, -⟩ := QULj.preimage_le R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
  obtain ⟨hs1, -⟩ := QULj.snap_le R.cells (ivOf (X.part.phys (X.ord.entry i).book))
  have h3 := QULj.ivOf_lo_le hL (X.part.phys (X.ord.entry i).book)
  exact hp1.trans (hs1.trans h3)

/-- **Key bounds from the box.** A key whose `[lo e + 1, hi e]` is the box `boxG` of a principal of a positive
volume satisfies `KeyBdK`. -/
theorem keyBdK_of_boxG (hL : 0 < L) (bp : BoxPar) (P : Params) (R : PP.Reg) (X : State L) (i : X.ord.idx)
    {e : CD.Key} (hlo : (boxG bp P 0 R X i).lo = CD.lo e + 1) (hhi : (boxG bp P 0 R X i).hi = CD.hi e) :
    KeyBdK L e := by
  have hctx := ctx_lo_le_gen hL P R X i
  have h1 := QULj.boxOf_lo_eq L (ctxG P R X i) (reach bp P X.k + 1)
  have h2 := QULj.boxOf_hi_eq L (ctxG P R X i) (reach bp P X.k + 1)
  have e1 : (boxG bp P 0 R X i).lo = max ((ctxG P R X i).lo - ((reach bp P X.k + 1 : ℕ) : ℤ)) 0 := h1
  have e2 : (boxG bp P 0 R X i).hi = max (max ((ctxG P R X i).lo - ((reach bp P X.k + 1 : ℕ) : ℤ)) 0)
      (min ((ctxG P R X i).hi + ((reach bp P X.k + 1 : ℕ) : ℤ)) ((L : ℤ) - 1)) := h2
  have hr : (0 : ℤ) ≤ ((reach bp P X.k + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **The Type II key `key F γ ω L j i` satisfies `KeyBdK`** (no hypothesis: `L > 0` from the principal). -/
theorem keyBdK_key (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (i : (St F γ ω L j).ord.idx) :
    KeyBdK L (key F γ ω L j i) :=
  keyBdK_of_boxG (QULn.pos_L i) F.bp (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i
    (by show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo =
          (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1
        omega)
    rfl

end KeyB

end QRCSD
