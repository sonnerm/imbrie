import imbrie.QFTyITop
import imbrie.QFTyIOpZ
import imbrie.QRCC0
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QXFinal3

/-! # QFTyIOpF · the leaf `OpInFLeaf` (formal-run clause at row-witness samples) reduced to a formal collar clause

QA workflow, Type I input, worker W6-op, Task B3.  Log: `imbrie/QF_TYI_Op_log.md`.  New file; nothing existing is
edited.

`QFTyITop.OpInFLeaf Crec P` (= the field `opInF` of `QRSM.RowsSrcg`): the plain FORMAL-run clause `QUSur.OpInForm` at
the sample of every row witness, every clock `t < j`, at `F3g Crec P qStar`.

What the tree proves (checked by grep, see the log): clock 0 (`QRCC0.opInForm0_F3g_of_chain`, needs
`lo e + 1 ≤ hi e`); the ZONE form at clocks `k < j + 1` (`QUZi.opInF_zone_F3B`, ported here as
`QFTyIOpZ.opInF_zone_F3Bg`): support in `clip S ∪ KmBg^c` at every birth and plain support in `clip S` at the births
whose guard clips into `KmBg`.  Births whose box lies in `Q` (tested) have `clip S ⊆ KmBg` (`QUFinP.hSm_Bg`), so the
zone form is the plain clause there.  Nothing in the tree gives the plain clause at the COLLAR births (box leaves `Q`)
of the formal run at clocks `1 ≤ t`.  That is the named Prop

* **`CollarOpInFg`**: `QRD7.CollarOpIng` for the formal run (at the sample of a row witness, clocks `1 ≤ t < j`, collar
  births, atoms assigned to the birth in `QUSur.formD`, not tables);
* `Clock0DegFg`: clock 0 of the formal run at the degenerate keys `¬ (lo e + 1 ≤ hi e)` (the proved clock-0 lemma needs
  `lo e + 1 ≤ hi e`; a bare `RowWit` does not give it).

**`opInFLeaf_of_collar`** : `CollarOpInFg`, `Clock0DegFg` ⟹ `OpInFLeaf`.  Tested births go through the zone form
(`QFTyIOpZ.opInF_zone_F3Bg`) and `QUFinP.hSm_Bg`; collar births through `CollarOpInFg`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFTyIOpF

open ImbrieModel PX.RS I1OpRun I1OpStep I1WRun QPT1Def QPT1Price QPRLT1 QXFinal3

section Defs
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **OPEN. `CollarOpInFg`: the plain formal clause at the collar births.**  At the sample of every row witness, every
clock `1 ≤ t < j` and every birth `τ` of the clock whose box leaves `Q` (not tested), every non-table atom assigned to
`τ` in the local formal state after the formal pass acts inside `clip S_τ`.  (The zone form gives only support in
`clip S_τ ∪ KmBg^c` there.) -/
def CollarOpInFg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t).st.aIdx),
        ¬ (boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ) 0 L (t + 1)
          (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t) (tB τ) i →
        ¬ ((QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
          ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ))
          ((QUSur.formD (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
            ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) t).st.atom i).op

/-- **`Clock0DegFg`: clock 0 of the formal run at a degenerate key** (`¬ lo e + 1 ≤ hi e`, `0 < j`). -/
def Clock0DegFg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → 0 < j →
      ¬ (CD.lo e + 1 ≤ CD.hi e) →
      QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) 0

end Defs

section Red
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`OpInFLeaf` from the formal collar clause** (tested births by the zone form, collar births by `CollarOpInFg`,
clock 0 by `QRCC0.opInForm0_F3g_of_chain` or `Clock0DegFg`). -/
theorem opInFLeaf_of_collar {P : DisorderLaw} (hc : CollarOpInFg Crec P) (h0 : Clock0DegFg Crec P) :
    QFTyITop.OpInFLeaf Crec P := by
  intro γ hγ L e r ω H μ j hW hL0 t ht
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · by_cases hQ : CD.lo e + 1 ≤ CD.hi e
    · have hC : QUSw.Chain0 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e ω μ H :=
        QRCol0.chain0_of _ QUConst.qStar.par1 γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
          (QRCC0.a12_F3g P QUConst.qStar γ ω)
      exact QRCC0.opInForm0_F3g_of_chain P QUConst.qStar hγ hW hQ hC ((F3g Crec P QUConst.qStar).D L) _
    · exact h0 γ hγ L e r ω H μ j hW hL0 ht hQ
  intro τ i hi hnt
  by_cases hb : (boxS (F3g Crec P QUConst.qStar).bp ((F3g Crec P QUConst.qStar).P γ) 0 L (t + 1)
      (I1VCompose.tS τ)).sites ⊆ resBox e
  · have hS := QUFinP.hSm_Bg (Crec := Crec) P QUConst.qStar γ (cp := 833) (r0 := 0) (by norm_num)
      (by norm_num) L e j (QPLR.wL e ω) t (I1VCompose.tS τ) hb
    exact (QFTyIOpZ.opInF_zone_F3Bg P QUConst.qStar hγ hW hL0 (cp := 833) (r0 := 0) le_rfl
      (by norm_num) (by norm_num) (k := t) (by omega)).2.2 τ hS i hi
  · exact hc γ hγ L e r ω H μ j hW hL0 t ht ht1 τ i hb hi hnt

end Red

end QFTyIOpF
