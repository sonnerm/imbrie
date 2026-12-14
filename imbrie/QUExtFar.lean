import imbrie.QUConst
import imbrie.QPDRL
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUDRFin
import imbrie.QUDRExt

/-! # QUExtFar · `QPDRL.ExtLateStmt` from what `Fr'' = Fe` actually reads (worker QUExt)

Round of 2026-12-07 20:00, item 2, row `QUExt`. Log: `QU_EXT_log.md`.

`QPDRL.ExtLateStmt` (M3 at the later clocks) asks `Fr'' = Fe` at every point of `Dr''`. With `i` a
principal of the local state `X` with booking `B = r.2`, `Fr'' − Fe = −Σ_j (d_j(u) − d_j(v))` over the
atoms `j` whose booking misses `i`'s (the FAR atoms), `u, v` the two labels, which differ only on `B`
(`QUT1Ref.labDiff_sub_book`). So `Fr'' = Fe` reads only: **no far atom acts on a site of `B`**
(`FarOff X B`). The routes named in `QPDRL.lean` (`QUDRExt.ext_of_localAdm`, `QUT1Ref.Fr''_eq_Fe`) ask
much more: `AtomSupp` of the whole local state (every atom on its own booking), which the local run
need not satisfy (log §0: QULa's collar atom is assigned on the local run to a birth whose guard does
not contain its booking, `QUExtAdm.not_admC_local`).

* `FarOff X B`; `eref_sub_eq_enear_sub_far` (`QUT1Ref.eref_sub_eq_enear_sub` under `FarOff` only);
  **`Fr''_eq_Fe_far`**.
* `FarOffStmt F par' γ` (the one support statement ext needs) and **`extLate_of_farOff`** (every rule
  family, every `par'`, every `γ`); `FarOffRest` (the same, asked ONLY at the points of `Dr''` where
  `QUDRExt.LocalAdm` fails) and **`extLate_of_farOffRest`** (needs `LegalRunHyp`).
* At `F3`: **`ext_F3`**, **`ext_F3_rest`** (every `q`), **`ext_qStar`**, **`ext_qStar_rest`** (the field
  `ext` of `QUFin.RemainingNow`, in its exact type).
* The new statement is weaker than every earlier one: `farOff_of_atomSupp`, `farOff_of_localAdm`;
  and a sufficient form that tolerates defects in the
  collar: `CtxSupp` (every atom acts on its booking up to sites outside the principal's context `ctxG`),
  `farOff_of_ctxSupp`, `CtxSuppStmt`, `farOffStmt_of_ctxSupp`, `ext_F3_of_ctxSupp`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS PX.RP QPRun

namespace QUExt
open QPT1Price QPRLT1 QPRLK

/-! ## 1. What `Fr'' = Fe` reads -/

section PXLevel
variable {L : ℕ}

/-- The sites of `Λ` that are not in `B` (a set of integers). -/
def offSites (L : ℕ) (B : Finset ℤ) : Finset (Fin L) :=
  Finset.univ.filter fun y : Fin L => ((y : ℕ) : ℤ) ∉ B

theorem mem_offSites {B : Finset ℤ} {y : Fin L} : y ∈ offSites L B ↔ ((y : ℕ) : ℤ) ∉ B := by
  simp [offSites]

/-- **Far atoms act off `B`**: every atom of `X` whose physical booking has no site in `B` is
supported on the sites outside `B`. (With `B` the principal's physical booking this is all that
`Fr'' = Fe` reads; `QUT1Ref.AtomSupp` asks every atom to act on its own booking.) -/
def FarOff (X : State L) (B : Finset ℤ) : Prop :=
  ∀ j, (∀ y ∈ X.part.phys (X.atom j).book, ((y : ℕ) : ℤ) ∉ B) →
    MFI.SupportedOn (offSites L B) (X.atom j).op

/-- **`AtomSupp` gives `FarOff`** for every site set. -/
theorem farOff_of_atomSupp {X : State L} (h : QUT1Ref.AtomSupp X) (B : Finset ℤ) : FarOff X B :=
  fun j hj => (h j).mono fun y hy => mem_offSites.2 (hj y hy)

/-- An atom whose booking misses the booking of `i` has no site in `bookZ X i`. -/
theorem off_bookZ {X : State L} (i : X.ord.idx) {j : X.aIdx}
    (hj : ¬ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty) :
    ∀ y ∈ X.part.phys (X.atom j).book, ((y : ℕ) : ℤ) ∉ bookZ X i := by
  have hdis : Disjoint (X.atom j).book (X.ord.entry i).book := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.1 hj
  have hdp := ShellA.disjoint_phys (X := X) hdis
  intro y hy hyB
  obtain ⟨y', hy', heq⟩ := Finset.mem_image.mp hyB
  have : y' = y := QPRLK.cast_inj L heq
  subst this
  exact Finset.disjoint_left.1 hdp hy hy'

/-- **CC D5 (3) under `FarOff` only**: if the far atoms act off the principal's physical booking `B`
and the labels agree off `B`, the reference-energy difference is the near-energy difference. -/
theorem eref_sub_eq_enear_sub_far {X : State L} (i : X.ord.idx) {B : Finset ℤ}
    (hB : bookZ X i = B) (hf : FarOff X B) {u v : Config L}
    (h : ∀ y : Fin L, ((y : ℕ) : ℤ) ∉ B → u y = v y) :
    Weak.eref X u - Weak.eref X v = PN.enear X i u - PN.enear X i v := by
  rw [PN.eref_eq_sum, PN.eref_eq_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty)]
  have hfar : ∀ j ∈ Finset.univ.filter
      (fun j => ¬ ((X.atom j).book ∩ (X.ord.entry i).book).Nonempty),
      ((X.atom j).op u u).re = ((X.atom j).op v v).re := by
    intro j hj
    have hoff : ∀ y ∈ X.part.phys (X.atom j).book, ((y : ℕ) : ℤ) ∉ B := by
      rw [← hB]
      exact off_bookZ i (Finset.mem_filter.1 hj).2
    rw [CrowdedRun.diagonal_reads (hf j hoff) u v fun y hy => h y (mem_offSites.1 hy)]
  rw [Finset.sum_congr rfl hfar]
  unfold PN.enear PN.near
  ring

end PXLevel

/-! ## 2. `Fr'' = Fe` on `Dr''` from `FarOff` -/

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : RowKey''}

/-- **On `Dr''`, `Fr'' = Fe` as soon as no far atom of the local state acts on the key's booking
`r.2`** (`QUT1Ref.Fr''_eq_Fe` with `AtomSupp` replaced by `FarOff`). -/
theorem Fr''_eq_Fe_far (hne : (rowBase'' F par' γ L e n r).Nonempty) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r) (hf : FarOff (QUT1Ref.stL F par' γ L e r.1 x) r.2) :
    Fr'' F par' γ L e n r x = QUT1Ref.Fe F par' γ L e r.1 x := by
  obtain ⟨-, i, hi⟩ := hx
  rw [Fr''_eq_dL hi]
  unfold dL QUT1Ref.Fe
  rw [eref_sub_eq_enear_sub_far i hi.2 hf]
  intro y hy
  by_contra hne'
  exact hy (QUT1Ref.labDiff_sub_book hne y hne')

end Row

/-! ## 3. The statements, and `ExtLateStmt` -/

section Stmts
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **The support statement `ext` needs**: at every witnessed new row of a later clock, at every point
of `Dr''`, no atom of the local state whose booking misses the key's booking `r.2` acts on a site of
`r.2`. -/
def FarOffStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, FarOff (QUT1Ref.stL F par' γ L e r.1 x) r.2

/-- **`FarOffStmt` asked only where the admissibility route does not apply**: at the points of `Dr''`
where `QUDRExt.LocalAdm` fails. -/
def FarOffRest : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, ¬ QUDRExt.LocalAdm F par' γ L e r.1 x →
      FarOff (QUT1Ref.stL F par' γ L e r.1 x) r.2

end Stmts

section Ext
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`ExtLateStmt` from `FarOffStmt`**, for every rule family (no hypothesis on `F`, `par'`, `γ`). -/
theorem extLate_of_farOff (h : FarOffStmt F par' γ) : QPDRL.ExtLateStmt F par' γ :=
  fun L e n r hne h0 x hx => Fr''_eq_Fe_far hne hx (h L e n r hne h0 x hx)

/-- **`AtomSupp` of the local state wherever the local run is admissible** (`QUDRExt`), hence
`FarOff` there. -/
theorem farOff_of_localAdm {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {L : ℕ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r) (ha : QUDRExt.LocalAdm F par' γ L e r x)
    (B : Finset ℤ) : FarOff (QUT1Ref.stL F par' γ L e r x) B :=
  farOff_of_atomSupp (QUDRExt.atomSupp_runL_adm hL hx ha _) B

/-- **`ExtLateStmt` from `FarOffRest`**: at a point of `Dr''` where `LocalAdm` holds, `AtomSupp` of the
local state (`QUDRExt.atomSupp_runL_adm`); elsewhere `FarOffRest`. -/
theorem extLate_of_farOffRest {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : FarOffRest F par' γ) :
    QPDRL.ExtLateStmt F par' γ := by
  intro L e n r hne h0 x hx
  by_cases ha : QUDRExt.LocalAdm F par' γ L e r.1 x
  · exact Fr''_eq_Fe_far hne hx (farOff_of_localAdm hL hx.1 ha r.2)
  · exact Fr''_eq_Fe_far hne hx (h L e n r hne h0 x hx ha)

end Ext

/-! ## 4. A sufficient form that tolerates defects outside the principal's context -/

section Ctx
variable {L : ℕ}

/-- **Every atom acts on its booking, up to sites outside the principal's context** `ctxG` (the
preimage of the `12 a`-collar of the principal's booking; `ctxG ⊆ Q`, at distance `reach + 1` from
`∂Q`). Defects of the local run at the collar of `Q` (QULa's collar atom, `QUExtAdm`) are allowed. -/
def CtxSupp (P : Params) (R : PP.Reg) (X : State L) (i : X.ord.idx) : Prop :=
  ∀ j, MFI.SupportedOn (X.part.phys (X.atom j).book ∪
    Finset.univ.filter (fun y : Fin L => ¬ ((ctxG P R X i).lo ≤ ((y : ℕ) : ℤ) ∧
      ((y : ℕ) : ℤ) ≤ (ctxG P R X i).hi))) (X.atom j).op

/-- The principal's physical booking lies in its context. -/
theorem bookZ_sub_ctx (P : Params) (R : PP.Reg) {X : State L} (i : X.ord.idx) {z : ℤ}
    (hz : z ∈ bookZ X i) : (ctxG P R X i).lo ≤ z ∧ z ≤ (ctxG P R X i).hi := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  have h1 := QPKeys.ivOf_mem hy
  have h2 := PX.RT.preimage_lo_le R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
  have h3 := PX.RT.le_preimage_hi R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k)
  have e1 : ctxG P R X i =
      PP.preimage R.cells (ivOf (X.part.phys (X.ord.entry i).book)) (12 * P.a X.k) := rfl
  rw [e1]
  constructor <;> omega

/-- **`CtxSupp` gives `FarOff` at the principal's booking.** -/
theorem farOff_of_ctxSupp {P : Params} {R : PP.Reg} {X : State L} {i : X.ord.idx}
    (h : CtxSupp P R X i) : FarOff X (bookZ X i) := by
  intro j hj
  refine (h j).mono fun y hy => mem_offSites.2 ?_
  rcases Finset.mem_union.1 hy with hy | hy
  · exact hj y hy
  · intro hyB
    exact (Finset.mem_filter.1 hy).2 (bookZ_sub_ctx P R i hyB)

end Ctx

section CtxStmt
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **`CtxSupp` of the local state at every point of `Dr''`**, for every principal with the key's
booking. -/
def CtxSuppStmt : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ i,
      IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
        (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i →
      CtxSupp (F.Pr γ (ofBox e x)) (runL F par' γ L e r.1 x (jOf F.par e)).F
        (QUT1Ref.stL F par' γ L e r.1 x) i

variable {F par' γ}

theorem farOffStmt_of_ctxSupp (h : CtxSuppStmt F par' γ) : FarOffStmt F par' γ := by
  intro L e n r hne h0 x hx
  obtain ⟨i, hi⟩ := hx.2
  have hf := farOff_of_ctxSupp (h L e n r hne h0 x hx i hi)
  rw [hi.2] at hf
  exact hf

end CtxStmt

/-! ## 5. At `F3` (every `q`) and at `QUConst.qStar` (the field `ext` of `QUFin.RemainingNow`) -/

section F3
variable {P : DisorderLaw}

/-- **`ext` at `F3 P q`** (every `q`, every `γ`) from `FarOffStmt`. -/
theorem ext_F3 {q : QXFinal3.Par} {γ : ℝ}
    (h : FarOffStmt (QXFinal3.F3 P q) q.par1 γ) : QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ :=
  extLate_of_farOff h

/-- **`ext` at `F3 P q`** (every `q`, every `γ` in range) from `FarOffRest` (asked only where
`LocalAdm` fails). -/
theorem ext_F3_rest {q : QXFinal3.Par} {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (h : FarOffRest (QXFinal3.F3 P q) q.par1 γ) : QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ :=
  extLate_of_farOffRest (QUDRFin.legal_F3 P q hγ) h

/-- `ext` at `F3 P q` from `CtxSuppStmt` (defects allowed outside the principal's context). -/
theorem ext_F3_of_ctxSupp {q : QXFinal3.Par} {γ : ℝ}
    (h : CtxSuppStmt (QXFinal3.F3 P q) q.par1 γ) : QPDRL.ExtLateStmt (QXFinal3.F3 P q) q.par1 γ :=
  extLate_of_farOff (farOffStmt_of_ctxSupp h)

/-- **The field `ext` of `QUFin.RemainingNow`, in its exact type**, from `FarOffStmt` at `qStar`. -/
theorem ext_qStar
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      FarOffStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPDRL.ExtLateStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  fun γ hγ => ext_F3 (h γ hγ)

/-- The field `ext` of `QUFin.RemainingNow` from `FarOffRest` at `qStar`. -/
theorem ext_qStar_rest
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      FarOffRest (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPDRL.ExtLateStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  fun γ hγ => ext_F3_rest hγ (h γ hγ)

end F3

end QUExt
