import imbrie.QFTyIOp
import imbrie.QFTyIOpF
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRCC0
import imbrie.QXFinal3

/-! # QFTyIDeg · clock 0 at degenerate keys: the case `hi e < lo e` closed, the case `hi e = lo e` isolated

QA workflow, Type I input, round 2, worker W-E.  Log: `imbrie/QF_TYI_Deg_log.md`.  New file; nothing existing is
edited.

A degenerate key is `¬ (lo e + 1 ≤ hi e)`, i.e. `hi e < lo e` or `hi e = lo e`.

* **`hi e < lo e`** (`CD.box e = Icc (lo e) (hi e) = ∅`): EVERY site of the local sample is decoupled
  (`QUSup.dec_ofBox`), so `offBuf (ofBox e x) 0 V = ∅` and `QUSup.Cover0` is trivial.  Hence the clock-0 clauses of
  the completed and the formal local run (`QUSup.opInLoc0_of_cover`, `opInForm0_of_cover`) hold at such keys with no
  hypothesis on the witness: `opInLoc0_of_hi_lt`, `opInForm0_of_hi_lt` [Lean].
* **`hi e = lo e`**: `CD.box e = {lo e}`, `Qiv e = [lo e, lo e]`, the coupled sites are `{lo e, lo e + 1}`.  The
  barrier step of `QUSwCover0.cover0_of` (`barL`) needs `lo e + 1 ≤ (S_τ).hi`, which came from `S_τ` meeting
  `Q = [lo e + 1, hi e]`; here `S_τ` meets only `{lo e}` and the barrier gives `S_τ.hi ≤ lo e`: no contradiction.
  The case is isolated as the named Props `Clock0DegEqg`, `Clock0DegEqFg`, and
  `clock0Degg_of_eq : Clock0DegEqg ⟹ Clock0Degg`, `clock0DegFg_of_eq` are proved [Lean]. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFTyIDeg

open ImbrieModel PX.RS QPRun QPT1Price QPRLT1 QXFinal3

section Gen
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`QUSup.Cover0` at a key with `hi e < lo e`**: the local sample has no coupled site, so `offBuf` is empty. -/
theorem cover0_of_hi_lt (hlt : CD.hi e < CD.lo e) (x : coords e → ℝ) : QUSup.Cover0 F γ L e r x := by
  intro τ V _ _ _ _ z hz
  exfalso
  simp only [QUSup.offBuf, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  apply hz.2
  refine QUSup.dec_ofBox x z ?_ ?_ <;> simp only [CD.box, Finset.mem_Icc] <;> omega

end Gen

section F3gSec
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- Clock 0 of the local completed run at a key with `hi e < lo e`, any row witness. -/
theorem opInLoc0_of_hi_lt (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hlt : CD.hi e < CD.lo e) (D : Diag L)
    (x : coords e → ℝ) : QUSur.OpInLoc (F3g Crec P q) par' γ L e r D x 0 :=
  QUSup.opInLoc0_of_cover hW D x (cover0_of_hi_lt hlt x) (QRCC0.a12_F3g P q γ (ofBox e x)).le

/-- The formal twin. -/
theorem opInForm0_of_hi_lt (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (hlt : CD.hi e < CD.lo e) (D : Diag L)
    (x : coords e → ℝ) : QUSur.OpInForm (F3g Crec P q) par' γ L e r D x 0 :=
  QUSup.opInForm0_of_cover hW D x (cover0_of_hi_lt hlt x) (QRCC0.a12_F3g P q γ (ofBox e x)).le

end F3gSec

section Defs
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **OPEN: `Clock0DegEqg`**, the clause `Clock0Degg` at the keys with `hi e = lo e`. -/
def Clock0DegEqg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      CD.hi e = CD.lo e →
      QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) 0

/-- **OPEN: `Clock0DegEqFg`**, the clause `Clock0DegFg` at the keys with `hi e = lo e`. -/
def Clock0DegEqFg (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → 0 < j →
      CD.hi e = CD.lo e →
      QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r
        ((F3g Crec P QUConst.qStar).D L) (QPT2Moment.sample (coords e) ω) 0

end Defs

section Red
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`Clock0Degg` from its `hi e = lo e` case** (the case `hi e < lo e` is proved above). -/
theorem clock0Degg_of_eq {P : DisorderLaw} (h : Clock0DegEqg Crec P) : QFTyIOp.Clock0Degg Crec P := by
  intro γ hγ L e r ω H μ j hW hL0 hn
  rcases lt_or_eq_of_le (show CD.hi e ≤ CD.lo e by omega) with hlt | heq
  · exact opInLoc0_of_hi_lt P QUConst.qStar hW hlt _ _
  · exact h γ hγ L e r ω H μ j hW hL0 heq

/-- **`Clock0DegFg` from its `hi e = lo e` case.** -/
theorem clock0DegFg_of_eq {P : DisorderLaw} (h : Clock0DegEqFg Crec P) : QFTyIOpF.Clock0DegFg Crec P := by
  intro γ hγ L e r ω H μ j hW hL0 hj hn
  rcases lt_or_eq_of_le (show CD.hi e ≤ CD.lo e by omega) with hlt | heq
  · exact opInForm0_of_hi_lt P QUConst.qStar hW hlt _ _
  · exact h γ hγ L e r ω H μ j hW hL0 hj heq

end Red

end QFTyIDeg
