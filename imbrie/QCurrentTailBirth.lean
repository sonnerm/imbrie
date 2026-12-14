import imbrie.QCurrentTailAlgebra
import imbrie.QRL6

/-!
# Actual birth gates preserve a tail excluded by the projected prebirth test

This proves the source-side content of W9G B4(ii). The local history is the
existing `histF`, the birth list is the existing actual `bsG`, and the gate
is the existing `ruleDataG.Tall`. No independent history or auxiliary
rotation is substituted. A tail is restricted to the root booking, as
required in the original W9B diagnosis.

The remaining path-level task is to show that the passive sets produced
by the tail construction lie in this booking and projected footprint hull,
and that each surrounding conjugation has a clock between the node and
the root. These conclusions are not asserted here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel BoundedMBL PX PX.PW PX.RS PX.RP QPRun QUBxTree
  QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC QPBXTCStop
  QPBXTCCls I1OpStep

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- The definition of projected prebirth excludes every later birth core
from a set whose projected coordinates lie in the node's footprint hull. -/
theorem no_prebirth_disjoint_core {ρ : ℕ → ℕ} {O : Finset ℕ} {Hc : ℕ}
    {H : List PX.FH.BirthRec} {σ : SInfo L}
    (no : ¬ PrebProjN ρ O Hc H σ) {b : PX.FH.BirthRec} (mem : b ∈ H)
    (clock : σ.clock ≤ b.k) {K : Finset (Fin L)}
    (hull : ∀ x ∈ K, QRL6.ProjHull ρ O σ (piS ρ O (x.val : ℤ))) :
    Disjoint K (clip L b.B) := by
  apply Finset.disjoint_left.mpr
  intro x hx hxb
  obtain ⟨x₁, x₂, hx₁, hx₂, hleft, hright⟩ := hull x hx
  have hb := mem_clip.mp hxb
  apply no
  refine ⟨b, mem, clock, x₁, x₂, (x.val : ℤ), hx₁, hx₂, Or.inr hb, ?_, ?_⟩
  · exact hleft.trans (Nat.le_add_right _ _)
  · exact hright.trans (Nat.le_add_right _ _)

/-- The actual controlled birth rotations preserve every label outside
their quantum cores. This uses `I1VCompose.commute_Tall` for the actual
product, rather than assuming that a gate is supported on its core. -/
theorem Tall_fixed_of_cores_disjoint (P : PX.Params) (D : Diag L)
    (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (K : Finset (Fin L)) (disjoint : ∀ τ : TIx L bs, Disjoint K (clip L (tB τ))) :
    dephase K ((stepData P D Z R' bs).Tall : Op L) =
      ((stepData P D Z R' bs).Tall : Op L) := by
  apply dephase_fixed_of_entries
  intro s t nz x hx
  by_contra diff
  have single : ∀ τ : TIx L bs, Disjoint ({x} : Finset (Fin L)) (clip L (tB τ)) := by
    intro τ
    apply Finset.disjoint_left.mpr
    intro y hy hyb
    have eq : y = x := Finset.mem_singleton.mp hy
    subst y
    exact Finset.disjoint_left.mp (disjoint τ) hx hyb
  have comm := I1VCompose.commute_Tall P D Z R' bs
    (I1VFrame.Zs_isDiag x) (I1FTens.loc_Zs x) single
  exact nz (HeavyTail.apply_eq_zero_of_commute_z _ x comm s t diff)

/-- A later controlled birth product transports the existing zero-pinching
invariant exactly. -/
theorem Tall_zero_dephase_of_cores_disjoint (P : PX.Params) (D : Diag L)
    (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (K : Finset (Fin L)) (disjoint : ∀ τ : TIx L bs, Disjoint K (clip L (tB τ)))
    {A : Op L} (zero : dephase K A = 0) :
    dephase K (((stepData P D Z R' bs).Tall : Op L) * A *
      star ((stepData P D Z R' bs).Tall : Op L)) = 0 := by
  rw [dephase_conj (Tall_fixed_of_cores_disjoint P D Z R' bs K disjoint), zero]
  simp

section Actual
variable {F : RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts}

/-- A physical site in the actual root booking belongs to its actual QIv.
The volume clipping is retained in the existing box construction. -/
theorem booking_mem_QIv {ω : ImbrieModel.Disorder} {j : ℕ}
    (i : (St F γ ω L j).ord.idx) {x : Fin L}
    (book : x.val ∈ sitesN (St F γ ω L j) ((St F γ ω L j).ord.entry i).book) :
    InIv (QIv (key F γ ω L j i)) (x.val : ℤ) := by
  have ctx := QUBxRowsSrc.mem_ctxG_of_book (F.Pr γ ω)
    (F.runAt γ ω L j).2 (St F γ ω L j) i book
  have hx0 : (0 : ℤ) ≤ (x.val : ℤ) := Nat.cast_nonneg _
  have hxL : (x.val : ℤ) ≤ (L : ℤ) - 1 := by have := x.isLt; omega
  have box := QPKeys.mem_boxOf
    (r := reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1) ctx.1 ctx.2 hx0 hxL
  change (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1 ≤
      (x.val : ℤ) ∧ (x.val : ℤ) ≤
      max ((boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1)
        (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).hi
  change (boxOf 0 L _ _).lo ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ (boxOf 0 L _ _).hi at box
  rw [sub_add_cancel]
  exact And.intro box.1 (box.2.trans (le_max_right _ _))

/-- A full-history birth whose quantum core meets the root booking is
recorded in the actual local history. Its guard is not assumed to be
contained in Q; meeting Q is exactly the source restriction criterion. -/
theorem histF_of_core_meets_booking
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) {j : ℕ}
    (i : (St F γ ω L j).ord.idx) {b : PX.FH.BirthRec}
    (birth : b ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j)
    {x : Fin L}
    (book : x.val ∈ sitesN (St F γ ω L j) ((St F γ ω L j).ord.entry i).book)
    (core : x ∈ clip L b.B) : b ∈ histF F γ L ω j i := by
  obtain ⟨g, admissible⟩ := QPBX.adm_rHY legal unit L j
  have bs : b.B.Sub b.S := (admissible.recs b birth).BS
  have bx := mem_clip.mp core
  have qx := booking_mem_QIv i book
  have meet : b.S.Meets (QIv (key F γ ω L j i)) := by
    constructor <;> dsimp [PP.Iv.Sub, InIv] at bs qx <;> omega
  change b ∈ (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j).filter _
  exact List.mem_filter.mpr ⟨birth, by simpa using meet⟩

/-- Converse of `QRM7.bc_mem_hist`: an actual step birth is recorded in
every later actual full history. -/
theorem step_birth_mem_hist {ω : ImbrieModel.Disorder} :
    ∀ j s, s < j → ∀ q ∈ bsG (F.Pr γ ω) F.par (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1 (F.runAt γ ω L s).2,
      (⟨s, q.1, q.2.1, q.2.2⟩ : PX.FH.BirthRec) ∈
        FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j := by
  intro j
  induction j with
  | zero => intro s hs; omega
  | succ j ih =>
    intro s hs q hq
    change (⟨s, q.1, q.2.1, q.2.2⟩ : PX.FH.BirthRec) ∈
      I1OpRun.runHist (F.Pr γ ω) F.par (gpassZ (F.Pr γ ω)) (F.gate γ ω L)
        (F.runAt γ ω L) (j + 1)
    apply List.mem_append.mpr
    by_cases earlier : s < j
    · exact Or.inl (ih s earlier q hq)
    · right
      have eq : s = j := by omega
      subst s
      exact List.mem_map.mpr ⟨q, hq, rfl⟩

/-- No projected prebirth forces disjointness from every core in the
actual later birth list. The local-history inclusion is discharged from
the actual run and root booking, not supplied as a new hypothesis. -/
theorem actual_cores_disjoint_of_not_prebirth
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) {j s : ℕ}
    (i : (St F γ ω L j).ord.idx) {σ : SInfo L} {K : Finset (Fin L)}
    (earlier : s < j) (clock : σ.clock ≤ s)
    (no : ¬ PrebProjN (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i)
      (F.P γ).s (histF F γ L ω j i) σ)
    (book : ∀ x ∈ K, x.val ∈ sitesN (St F γ ω L j) ((St F γ ω L j).ord.entry i).book)
    (hull : ∀ x ∈ K, QRL6.ProjHull (QUY1Tree.rootCell (St F γ ω L j))
      (repF F γ L ω j i) σ
      (piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) (x.val : ℤ))) :
    ∀ τ : TIx L (bsG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L s).1 (F.runAt γ ω L s).2), Disjoint K (clip L (tB τ)) := by
  intro τ
  apply Finset.disjoint_left.mpr
  intro x hx hxb
  let q := (bsG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
    (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).get τ.1
  let b : PX.FH.BirthRec := ⟨s, q.1, q.2.1, q.2.2⟩
  have qb : q ∈ bsG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L s).1 (F.runAt γ ω L s).2 := List.get_mem _ τ.1
  have birth := step_birth_mem_hist (F := F) (γ := γ) j s earlier q qb
  have localBirth : b ∈ histF F γ L ω j i :=
    histF_of_core_meets_booking legal unit i birth (book x hx) hxb
  exact Finset.disjoint_left.mp
    (no_prebirth_disjoint_core no localBirth clock hull) hx hxb

/-- **W9 B4 at the actual gate.** Every actual birth product between the
node and the root preserves the labels of a root-booking set in its
projected footprint hull, provided the source's `psProj` test is false. -/
theorem actual_Tall_fixed_of_not_prebirth
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    {ω : ImbrieModel.Disorder} (unit : AJGood.UnitBox ω) {j s : ℕ}
    (i : (St F γ ω L j).ord.idx) {σ : SInfo L} {K : Finset (Fin L)}
    (earlier : s < j) (clock : σ.clock ≤ s)
    (no : ¬ PrebProjN (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i)
      (F.P γ).s (histF F γ L ω j i) σ)
    (book : ∀ x ∈ K, x.val ∈ sitesN (St F γ ω L j) ((St F γ ω L j).ord.entry i).book)
    (hull : ∀ x ∈ K, QRL6.ProjHull (QUY1Tree.rootCell (St F γ ω L j))
      (repF F γ L ω j i) σ
      (piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) (x.val : ℤ))) :
    dephase K ((ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).Tall : Op L) =
      ((ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
        (gpassZ (F.Pr γ ω)) (F.runAt γ ω L s).1 (F.runAt γ ω L s).2).Tall : Op L) := by
  rw [ruleDataG_eq_stepData]
  exact Tall_fixed_of_cores_disjoint _ _ _ _ _ K
    (actual_cores_disjoint_of_not_prebirth legal unit i earlier clock no book hull)

end Actual

#print axioms no_prebirth_disjoint_core
#print axioms Tall_fixed_of_cores_disjoint
#print axioms histF_of_core_meets_booking
#print axioms step_birth_mem_hist
#print axioms actual_Tall_fixed_of_not_prebirth

end QRM7.QCurrentTail
