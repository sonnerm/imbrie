import imbrie.QRRARoute
import imbrie.QRD8S2
import imbrie.QPS2KAssembly
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QUNearDef
import imbrie.QUNvStep
import imbrie.QPS2JRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.I1WRun
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QRRAS2 · S2 on the repaired route: the `QPS2K.StepWitness` fields supplied, and P5 at `ledSp`

Log: `imbrie/QR_RA_log.md`.

**Tables cost nothing on the repaired route.** Every table is either canonical (`cn τ = true`: the frozen births
on `routeAC`) or a run-mode table whose run value IS the canonical table of its assigned sum at both copies
(`InRunCanon`: (TC) at the in-run births of the two frozen copies). In the second case the localized
conjugation holds with majorant `0` (`locConjB_zero_of_canon`: Weyl, `QUNv.canonTab_sub_le`), so the
endpoint-coefficient term `2 M_t Σ ρ` that the S2 agent feared (`‖A_τ‖ √N / g_B`) never enters. So
`data.Mt := 0`, `data.Bt := ∅` for every table and:

* `tableLocal` (`locConjB_zero_of_canon`), `hermitian`, `hermitian'` (`atab_herm`, from Hermitian states),
  `assignment` (`asgSet`, from finiteness of the pending ledger), `reach.table` and `nonneg` of `Mt` are
  **supplied** (`stepWitness_of_prim`);
* `rotation` at the frozen births is supplied by `rotation_frz` (`QPS2.rot_mix_cols`), with the in-run endpoint
  columns as input;
* the rest is the named primitive structure **`StepPrim`** (records' majorants and supports, reach of records,
  floors, transfer, response, rates and the loss).

Run level: `hermSt_stZF` (Hermitian frozen filtered copies, for a filter that keeps Hermiticity), and
**`sens_AC`**: P5 at `ledSp`'s weights on `routeAC` (the generic form of `QRRA.sens_F3`), from `OKF`, `PassRes`,
`InRunCanonZF`, finiteness of the pending ledgers and `StepPrim` at every clock. `sens_F3` is its instance at
`rowI (F3 P q) …`.

D8 (frame route, every birth frozen): `itemInv_stZF_frames_zero` is QRD8's clock induction with the repaired
step interface `StepResZero`; with every birth frozen the repair forces `cn ≡ true`, and then `tableLocal` is
vacuous.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRRA

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1RLDefs I1OpStep
  QUNear QUNv QPS2 QUO2a QPFRow I1WRun QPS2K

variable {L : ℕ}

/-! ## 1. The table fields -/

section Tables
variable (P : Params) (Z Z' : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- The assigned sum of a new table is Hermitian when the state is. -/
theorem atab_herm (hH : I1WHerm.HermSt Z.st) (τ : TIx L bs) :
    ((QUO2aRun.stepDataT P Z R' bs t).Atab τ).IsHermitian := by
  show ((QUO2aRun.stepDataT P Z R' bs t).Atab τ)ᴴ = _
  rw [← Matrix.star_eq_conjTranspose]
  unfold StrongData.Atab
  rw [star_add, star_sum, tsum_star]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => hH.atom j
  · refine tsum_congr fun q => ?_
    split_ifs
    · exact hH.pend q
    · exact star_zero _

/-- Its slices on the table's core are Hermitian. -/
theorem atab_slice_herm (hH : I1WHerm.HermSt Z.st) (τ : TIx L bs) (c) :
    (BHFibers.slice ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian :=
  (atab_herm P Z R' bs t hH τ).submatrix _

/-- **(TC) at one table of one step**: the run value of the table is the canonical table of its assigned sum. -/
def TabIsCanon (τ : TIx L bs) : Prop :=
  (QUO2aRun.stepDataT P Z R' bs t).Ftab τ =
    QUO2aRun.canonTab (clip L (I1OpStep.tB τ)) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ)

/-- **A run-mode table that is canonical at both copies moves by its assigned sum only**: the localized
conjugation holds with majorant `0` (Weyl). This is what removes the endpoint coefficient `2 M_t Σ ρ`. -/
theorem locConjB_zero_of_canon (τ : TIx L bs) (hF : TabIsCanon P Z R' bs t τ)
    (hF' : TabIsCanon P Z' R' bs t' τ) (hH : I1WHerm.HermSt Z.st) (hH' : I1WHerm.HermSt Z'.st)
    (B : Finset (Fin bs.length)) :
    LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) ((QUO2aRun.stepDataT P Z' R' bs t').Atab τ) 0 B := by
  unfold LocConjB
  have e1 : ((QUO2aRun.stepDataT P Z' R' bs t').Tall : Op L) * (QUO2aRun.stepDataT P Z' R' bs t').Atab τ *
      star ((QUO2aRun.stepDataT P Z' R' bs t').Tall : Op L) = (QUO2aRun.stepDataT P Z' R' bs t').Ftab τ := rfl
  have e2 : ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (QUO2aRun.stepDataT P Z R' bs t).Atab τ *
      star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) = (QUO2aRun.stepDataT P Z R' bs t).Ftab τ := rfl
  rw [e1, e2, hF, hF', mul_zero, zero_mul, add_zero]
  exact QUNv.canonTab_sub_le (atab_slice_herm P Z R' bs t hH τ) (atab_slice_herm P Z' R' bs t' hH' τ)

/-- **QRS2's obstruction is void on the repaired route.** At equal states (the first frozen clock,
`QRS2.zF_eq_first`) a table that is canonical at both rotation tuples does not move at all, whatever the
rotations: `QRS2.witness_tab_nec` / `stepRes_tab_nec'` then constrain nothing. On `routeAC` the frozen birth's own
table is canonical by construction, and the in-run tables are canonical under (TC). -/
theorem tab_motion_zero (τ : TIx L bs) (hF : TabIsCanon P Z R' bs t τ) (hF' : TabIsCanon P Z R' bs t' τ) :
    (QUO2aRun.stepDataT P Z R' bs t').Ftab τ = (QUO2aRun.stepDataT P Z R' bs t).Ftab τ := by
  rw [hF, hF']
  rfl

/-- **The assigned sets**: all pending records assigned to the table (finite ledger). -/
def asgSet [hf : Finite Z.st.pend.idx] (τ : TIx L bs) : Finset Z.st.pend.idx :=
  @Set.Finite.toFinset _ {q : Z.st.pend.idx | (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ}
    (@Set.toFinite _ _ (@Subtype.finite _ hf _))

theorem mem_asgSet [Finite Z.st.pend.idx] {τ : TIx L bs} {q : Z.st.pend.idx}
    (h : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ) : q ∈ asgSet P Z R' bs t τ :=
  (Set.Finite.mem_toFinset _).2 h

/-- **The data of the repaired route**: no table injection (`Mt = 0`, `Bt = ∅`), the assigned sets `asgSet`. -/
def dataAC [Finite Z.st.pend.idx] (Mo : Z.st.ord.idx → ℝ) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (Mp : Z.st.pend.idx → ℝ) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (rho : QUO2aRun.Bix → Fin bs.length → ℝ) : Data Z bs :=
  ⟨Mo, Bo, Mp, Bp, fun _ => 0, fun _ => ∅, asgSet P Z R' bs t, rho⟩

end Tables

/-! ## 2. The reduced witness -/

section Step
variable (P : Params) (Z Z' : GState L) (hne : ∀ q, (Z.ori q).I.Nonempty)
  (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
  (W W' ε u Γ : ℝ) (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin L → ℝ)
  (old cols : Finset QUO2aRun.Bix) (d : QUO2aRun.Bix → ℝ) (e : LocIso (UL L) Z Z')

/-- **The primitive inputs left on the repaired route** (`QPS2K.StepWitness` without the table fields,
`hermitian`, `hermitian'`, `assignment`, the table reach and the table majorants). -/
structure StepPrim [Finite Z.st.pend.idx] where
  Mo : Z.st.ord.idx → ℝ
  Bo : Z.st.ord.idx → Finset (Fin bs.length)
  Mp : Z.st.pend.idx → ℝ
  Bp : Z.st.pend.idx → Finset (Fin bs.length)
  rho : QUO2aRun.Bix → Fin bs.length → ℝ
  weights : Fin bs.length → ℝ
  rate : QUO2aRun.Bix → ℝ
  R : ℝ
  Rt : ℝ
  Ro : ℝ
  Rp : ℝ
  η : ℝ
  θ : ℝ
  θA : ℝ
  θO : ℝ
  rates : Rates W R Rt Ro Rp η θ θA θO
  loss : W * (1 + θ + 2 * R * η) ≤ W'
  moNonneg : ∀ i, 0 ≤ Mo i
  mpNonneg : ∀ q, 0 ≤ Mp q
  rhoNonneg : ∀ b i, 0 ≤ rho b i
  rotation : ∀ i, ‖(t' i : Op L) - (t i : Op L)‖ ≤ ∑ b ∈ cols, rho b i * d b
  ordLocal : ∀ i, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
    (Z.st.ord.entry i).op (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i)
  pendLocal : ∀ q, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
    (Z.st.pend.entry q).op (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q)
  floor : ∀ b ∈ cols, Floors (P := P) R' t (dataAC P Z R' bs t Mo Bo Mp Bp rho) Γ Pf φ old b
  reachT : ∀ i, 0 ≤ Rt * weights i
  reachOrd : ∀ (s : Finset Z.st.ord.idx) i,
    ∑ q ∈ s.filter (fun q => i ∈ Bo q), Mo q ≤ Ro * weights i
  reachPend : ∀ (s : Finset Z.st.pend.idx),
    (∀ q ∈ s, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none) → ∀ i,
    ∑ q ∈ s.filter (fun q => i ∈ Bp q), Mp q ≤ Rp * weights i
  transfer : ∀ b ∈ cols, b ∈ old →
    Transfer (P := P) R' t (dataAC P Z R' bs t Mo Bo Mp Bp rho) ε u Pf φ b θA θO
  response : ∀ b ∈ cols, (dataAC P Z R' bs t Mo Bo Mp Bp rho).Response old ε u Pf b weights (rate b)
  oldRate : ∀ b ∈ cols, b ∈ old → rate b ≤ η * W
  freshRate : ∀ b ∈ cols, b ∉ old → rate b ≤ 1

/-- **`QPS2K.StepWitness` from the reduced witness** on a step whose run-mode tables are canonical at both
copies (`hTab`) and whose two states are Hermitian. Supplied here: `tableLocal`, `hermitian`, `hermitian'`,
`assignment`, `reach.table`, the table majorants. -/
def stepWitness_of_prim [Finite Z.st.pend.idx] (hH : I1WHerm.HermSt Z.st) (hH' : I1WHerm.HermSt Z'.st)
    (hTab : ∀ τ, cn τ = false → TabIsCanon P Z R' bs t τ ∧ TabIsCanon P Z' R' bs t' τ)
    (s : StepPrim P Z Z' hne hne' R' bs t t' W W' ε u Γ Pf φ old cols d e) :
    StepWitness P Z Z' hne hne' R' bs t t' cn W W' ε u Γ Pf φ old cols d e where
  data := dataAC P Z R' bs t s.Mo s.Bo s.Mp s.Bp s.rho
  weights := s.weights
  rate := s.rate
  R := s.R
  Rt := s.Rt
  Ro := s.Ro
  Rp := s.Rp
  η := s.η
  θ := s.θ
  θA := s.θA
  θO := s.θO
  rates := s.rates
  loss := s.loss
  nonneg := ⟨s.moNonneg, s.mpNonneg, fun _ => le_rfl, s.rhoNonneg⟩
  rotation := s.rotation
  ordLocal := s.ordLocal
  pendLocal := s.pendLocal
  tableLocal := fun τ hc =>
    locConjB_zero_of_canon P Z Z' R' bs t t' τ (hTab τ hc).1 (hTab τ hc).2 hH hH' _
  hermitian := fun τ _ c => atab_slice_herm P Z R' bs t hH τ c
  hermitian' := fun τ _ c => (atab_herm P Z' R' bs t' hH' τ).submatrix _
  assignment := fun _ _ h => mem_asgSet P Z R' bs t h
  floor := s.floor
  reach := ⟨fun i => by
      have : (univ.filter fun τ : TIx L bs => i ∈ (∅ : Finset (Fin bs.length))) = ∅ := by
        ext τ; simp
      show ∑ τ ∈ univ.filter (fun τ : TIx L bs => i ∈ (∅ : Finset (Fin bs.length))),
        (dataAC P Z R' bs t s.Mo s.Bo s.Mp s.Bp s.rho).runMt cn τ ≤ s.Rt * s.weights i
      rw [this, Finset.sum_empty]
      exact s.reachT i, s.reachOrd, s.reachPend⟩
  transfer := s.transfer
  response := s.response
  oldRate := s.oldRate
  freshRate := s.freshRate

end Step

/-- **The rotation field at the frozen births** (`QPS2.rot_mix_cols`): only the in-run endpoint columns are an
input. -/
theorem rotation_frz {ρ : FormalRow} (rt : RouteG ρ) (y : ρ.κ → ℝ) {k : ℕ} (hk : k < ρ.clock)
    (p p' : QUO2aRun.Bix → Frm ρ.L) (Z Z' : GState ρ.L)
    (ρin : QUO2aRun.Bix → Fin (I1OpRun.birthsAt ρ.hist k).length → ℝ)
    (hin : ∀ i, ¬ rt.T (k, (I1OpRun.birthsAt ρ.hist k).get i) →
      ‖(ownG ρ y k ((I1OpRun.birthsAt ρ.hist k).get i) Z' : Op ρ.L) -
        (ownG ρ y k ((I1OpRun.birthsAt ρ.hist k).get i) Z : Op ρ.L)‖ ≤
        ∑ b ∈ colsAt (IxG rt) (k + 1), ρin b i * dist (p' b) (p b)) (i) :
    ‖(tMix rt.T p' (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k) Z' i : Op ρ.L) -
        (tMix rt.T p (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k) Z i : Op ρ.L)‖ ≤
      ∑ b ∈ colsAt (IxG rt) (k + 1),
        rhoMix rt.T k (I1OpRun.birthsAt ρ.hist k) ρin b i * dist (p' b) (p b) :=
  rot_mix_cols rt.T p p' (ownG ρ y) k _ Z Z' _ (fun b => dist (p' b) (p b)) (fun _ _ => rfl)
    (fun i hT => frz_mem_colsAt ρ rt hk i hT) ρin hin i

/-! ## 3. Hermiticity of the frozen filtered copies -/

/-- **The frozen filtered copies are Hermitian** at every clock, for a filter that keeps Hermiticity (the
identity and the isolation filter `zeroBad` are such: they zero records). -/
theorem hermSt_stZF (ρ : FormalRow) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (T : QUO2aRun.Bix → Prop)
    (cn : QUO2aRun.TabMode) (y : ρ.κ → ℝ) (p : QUO2aRun.Bix → Frm ρ.L)
    (hfl : ∀ j Z, I1WHerm.HermSt Z.st → I1WHerm.HermSt (fl y j Z).st) :
    ∀ k, I1WHerm.HermSt (stZF ρ fl T cn y p k).Y.st ∧ I1WHerm.HermSt (zF ρ fl T cn y p k).st := by
  intro k
  induction k with
  | zero =>
    have h : I1WHerm.HermSt (stZF ρ fl T cn y p 0).Y.st := QPS3.herm_start ρ y
    exact ⟨h, hfl 0 _ (PX.GF.SP2.herm_cpassC (W ρ y).P _ _ _ h
      (fun i => PX.GF.SP2.splitT_herm_ord ρ.par' _ h i))⟩
  | succ k ih =>
    have h1 : I1WHerm.HermSt (stZF ρ fl T cn y p (k + 1)).Y.st := by
      rw [stZF_succ_Y]
      exact herm_outStR _ _ ih.2
    exact ⟨h1, hfl (k + 1) _ (PX.GF.SP2.herm_cpassC (W ρ y).P _ _ _ h1
      (fun i => PX.GF.SP2.splitT_herm_ord ρ.par' _ h1 i))⟩

/-! ## 4. P5 at `ledSp` on the repaired route -/

section Sens
variable {ρ : FormalRow}

/-- **Named residual: (TC) at the in-run births of the two frozen copies** (the run's table of an untested
birth is the canonical table of its assigned sum). On `routeAC` the run-mode tables are exactly those of the
in-run births. Paper: from (BL), (BS) at the copy and frames supported on their cells, as `ftab_canon`. -/
def InRunCanonZF (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (rt : RouteG ρ) (x y : ρ.κ → ℝ) : Prop :=
  ∀ k < ρ.clock, ∀ τ : TIx ρ.L (I1OpRun.birthsAt ρ.hist k),
    rt.cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1) = false →
      TabIsCanon (W ρ y).P (zF ρ fl rt.T rt.cn y (piR rt x x) k) (rgF ρ fl rt.T rt.cn y (piR rt x x) k)
          (I1OpRun.birthsAt ρ.hist k)
          (tMix rt.T (piR rt x x) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
            (zF ρ fl rt.T rt.cn y (piR rt x x) k)) τ ∧
        TabIsCanon (W ρ y).P (zF ρ fl rt.T rt.cn y (piR rt x y) k)
          (rgF ρ fl rt.T rt.cn y (piR rt x x) k) (I1OpRun.birthsAt ρ.hist k)
          (tMix rt.T (piR rt x y) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
            (zF ρ fl rt.T rt.cn y (piR rt x y) k)) τ

/-- **P5 at `ledSp`'s weights on any route, with the repaired step interface**: `QPS2.sens_stZF_ledSp` with
`StepRes` replaced by the reduced witness `StepPrim` (through `QPS2K.itemInv_stZF_from_primitives`), plus
`InRunCanonZF`, Hermiticity of the filter and finite pending ledgers at the base copy. -/
theorem sens_ledSp_prim (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    (x y : ρ.κ → ℝ) (hfl : MetaZF (fl y)) (hflH : ∀ j Z, I1WHerm.HermSt Z.st → I1WHerm.HermSt (fl y j Z).st)
    {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k)
    (hθS : ∀ k, 0 ≤ θS k) (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (ok : OKF ρ fl rt.T rt.cn y (piR rt x x) (piR rt x y) ρ.clock)
    (hpass : ∀ k (hk : k < ρ.clock), PassRes (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y
      (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x x) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y.st)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x y) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x y) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y.st)
      (Wrun (3983 * (1 + C)) (thetaPS θP θS) k) (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k))
      ε 160 Pf φ (colsAt (IxG rt) k) (fun b => dist (piR rt x y b) (piR rt x x b)))
    (hcan : InRunCanonZF fl rt x y)
    (hfin : ∀ k < ρ.clock, Finite (zF ρ fl rt.T rt.cn y (piR rt x x) k).st.pend.idx)
    (hprim : ∀ k (hk : k < ρ.clock), ∀ (e : LocIso (UL ρ.L) (zF ρ fl rt.T rt.cn y (piR rt x x) k)
        (zF ρ fl rt.T rt.cn y (piR rt x y) k)) ua uo up,
      ItemInvB (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k)) ε 160 Pf φ (colsAt (IxG rt) k)
        (fun b => dist (piR rt x y b) (piR rt x x b)) e ua uo up →
      Nonempty (@StepPrim ρ.L (W ρ y).P (zF ρ fl rt.T rt.cn y (piR rt x x) k)
        (zF ρ fl rt.T rt.cn y (piR rt x y) k) (ok.nfA k hk) (ok.nfB k hk)
        (rgF ρ fl rt.T rt.cn y (piR rt x x) k) (I1OpRun.birthsAt ρ.hist k)
        (tMix rt.T (piR rt x x) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
          (zF ρ fl rt.T rt.cn y (piR rt x x) k))
        (tMix rt.T (piR rt x y) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
          (zF ρ fl rt.T rt.cn y (piR rt x y) k))
        (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k))
        (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε 160 Γ Pf φ
        (colsAt (IxG rt) k) (colsAt (IxG rt) (k + 1)) (fun b => dist (piR rt x y b) (piR rt x x b)) e
        (hfin k hk))) :
    |readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x y) ρ.clock) -
        readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x x) ρ.clock)| ≤
      ∑ b ∈ IxG rt, 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ)) *
        dist (piR rt x y b) (piR rt x x b) := by
  have hstep : ∀ k (hk : k < ρ.clock), StepResZero (W ρ y).P
      (zF ρ fl rt.T rt.cn y (piR rt x x) k) (zF ρ fl rt.T rt.cn y (piR rt x y) k)
      (ok.nfA k hk) (ok.nfB k hk) (rgF ρ fl rt.T rt.cn y (piR rt x x) k)
      (I1OpRun.birthsAt ρ.hist k)
      (tMix rt.T (piR rt x x) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x x) k))
      (tMix rt.T (piR rt x y) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x y) k))
      (fun τ => rt.cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1))
      (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k))
      (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε 160 Γ Pf φ
      (colsAt (IxG rt) k) (colsAt (IxG rt) (k + 1)) (fun b => dist (piR rt x y b) (piR rt x x b)) := by
    intro k hk e ua uo up hB
    obtain ⟨s⟩ := hprim k hk e ua uo up hB
    have := hfin k hk
    exact ⟨stepWitness_of_prim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hermSt_stZF ρ fl rt.T rt.cn y (piR rt x x) hflH k).2
      (hermSt_stZF ρ fl rt.T rt.cn y (piR rt x y) hflH k).2 (fun τ hc => hcan k hk τ hc) s⟩
  have hI := itemInv_stZF_from_primitives rt fl x y hfl hε hε1 (by norm_num : (0 : ℝ) ≤ 160) hΓ0 hΓ Pf φ
    (3983 * (1 + C)) (by positivity) θP θS hθP hθS ρ.clock le_rfl ok hpass hstep ρ.clock le_rfl
  rw [colsAt_IxG] at hI
  have h := sens_of_itemInv_ZF (rt := rt) fl (Pr := fun a b => a = x ∧ b = y)
    (u := 160) (W := Wrun (3983 * (1 + C)) (thetaPS θP θS) ρ.clock) (Pf := Pf) (φ := φ)
    (by rintro a b ⟨rfl, rfl⟩; exact hI) x y ⟨rfl, rfl⟩
  refine h.trans (Finset.sum_le_sum fun b _ => ?_)
  have hfit := run_fits_ledSp hC hε.le (thetaPS θP θS) (thetaPS_nonneg hθP hθS) ρ.clock hsum (Pf b)
  exact mul_le_mul_of_nonneg_right hfit dist_nonneg

/-- **The named per-pair residual of S2 on a route** (the inputs of `sens_ledSp_prim` other than scalars):
`OKF`, `PassRes`, `InRunCanonZF`, finite pending ledgers at the base copy, and the reduced witness `StepPrim`
at every clock. -/
structure S2Res (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (x y : ρ.κ → ℝ)
    (C ε Γ : ℝ) (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ) : Prop where
  ok : OKF ρ fl rt.T rt.cn y (piR rt x x) (piR rt x y) ρ.clock
  pass : ∀ k (hk : k < ρ.clock), PassRes (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y
    (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
    (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).F
      (stZF ρ fl rt.T rt.cn y (piR rt x x) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y.st)
    (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x y) k).F
      (stZF ρ fl rt.T rt.cn y (piR rt x y) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y.st)
    (Wrun (3983 * (1 + C)) (thetaPS θP θS) k) (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k))
    ε 160 Pf φ (colsAt (IxG rt) k) (fun b => dist (piR rt x y b) (piR rt x x b))
  canon : InRunCanonZF fl rt x y
  fin : ∀ k < ρ.clock, Finite (zF ρ fl rt.T rt.cn y (piR rt x x) k).st.pend.idx
  prim : ∀ k (hk : k < ρ.clock), ∀ (e : LocIso (UL ρ.L) (zF ρ fl rt.T rt.cn y (piR rt x x) k)
      (zF ρ fl rt.T rt.cn y (piR rt x y) k)) ua uo up,
    ItemInvB (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k)) ε 160 Pf φ (colsAt (IxG rt) k)
      (fun b => dist (piR rt x y b) (piR rt x x b)) e ua uo up →
    Nonempty (@StepPrim ρ.L (W ρ y).P (zF ρ fl rt.T rt.cn y (piR rt x x) k)
      (zF ρ fl rt.T rt.cn y (piR rt x y) k) (ok.nfA k hk) (ok.nfB k hk)
      (rgF ρ fl rt.T rt.cn y (piR rt x x) k) (I1OpRun.birthsAt ρ.hist k)
      (tMix rt.T (piR rt x x) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x x) k))
      (tMix rt.T (piR rt x y) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x y) k))
      (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k))
      (Wrun (3983 * (1 + C)) (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε 160 Γ Pf φ
      (colsAt (IxG rt) k) (colsAt (IxG rt) (k + 1)) (fun b => dist (piR rt x y b) (piR rt x x b)) e
      (fin k hk))

/-- **P5 at `ledSp` on the repaired route `routeAC`** (generic row). -/
theorem sens_AC (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (x y : ρ.κ → ℝ) (hfl : MetaZF (fl y))
    (hflH : ∀ j Z, I1WHerm.HermSt Z.st → I1WHerm.HermSt (fl y j Z).st)
    {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k)
    (hθS : ∀ k, 0 ≤ θS k) (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (h : S2Res (routeAC ρ) fl x y C ε Γ Pf φ θP θS) :
    |readG ρ (stZF ρ fl (routeAC ρ).T (routeAC ρ).cn y (piR (routeAC ρ) x y) ρ.clock) -
        readG ρ (stZF ρ fl (routeAC ρ).T (routeAC ρ).cn y (piR (routeAC ρ) x x) ρ.clock)| ≤
      ∑ b ∈ IxG (routeAC ρ), 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ)) *
        dist (piR (routeAC ρ) x y b) (piR (routeAC ρ) x x b) :=
  sens_ledSp_prim (routeAC ρ) fl x y hfl hflH hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum h.ok h.pass h.canon
    h.fin h.prim

/-- **The identity filter keeps Hermiticity** (the real frozen run). -/
theorem hermFl_id (y : ρ.κ → ℝ) :
    ∀ j (Z : GState ρ.L), I1WHerm.HermSt Z.st →
      I1WHerm.HermSt (((fun _ _ => id) : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) y j Z).st :=
  fun _ _ h => h

end Sens

section F3
open QPRLK QXFinal3

/-- **`QRRA.sens_F3`: P5 at `ledSp` on the repaired route at the Type I row of `F3 P q`**, on the real frozen run
(identity filter), from the named residual `S2Res` (`OKF`, `PassRes`, `InRunCanonZF`, finite ledgers,
`StepPrim` at every clock) and the scalar schedule. -/
theorem sens_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') (x y : (rowI (F3 P q) par' γ L e n r).κ → ℝ) {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ)) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin (rowI (F3 P q) par' γ L e n r).L → ℝ) (θP θS : ℕ → ℝ)
    (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    (hsum : ∑ k ∈ range (rowI (F3 P q) par' γ L e n r).clock, thetaPS θP θS k ≤ 1 / 2)
    (h : S2Res (routeAC (rowI (F3 P q) par' γ L e n r)) (fun _ _ => id) x y C ε Γ Pf φ θP θS) :
    |readG (rowI (F3 P q) par' γ L e n r)
        (stZF (rowI (F3 P q) par' γ L e n r) (fun _ _ => id) (routeAC (rowI (F3 P q) par' γ L e n r)).T
          (routeAC (rowI (F3 P q) par' γ L e n r)).cn y
          (piR (routeAC (rowI (F3 P q) par' γ L e n r)) x y) (rowI (F3 P q) par' γ L e n r).clock) -
      readG (rowI (F3 P q) par' γ L e n r)
        (stZF (rowI (F3 P q) par' γ L e n r) (fun _ _ => id) (routeAC (rowI (F3 P q) par' γ L e n r)).T
          (routeAC (rowI (F3 P q) par' γ L e n r)).cn y
          (piR (routeAC (rowI (F3 P q) par' γ L e n r)) x x) (rowI (F3 P q) par' γ L e n r).clock)| ≤
      ∑ b ∈ IxG (routeAC (rowI (F3 P q) par' γ L e n r)), 16 * (1813 * (1 + C)) *
        ε ^ ((160 : ℝ) * (Pf b : ℝ)) * dist (piR (routeAC (rowI (F3 P q) par' γ L e n r)) x y b)
          (piR (routeAC (rowI (F3 P q) par' γ L e n r)) x x b) :=
  sens_AC (fun _ _ => id) x y metaZF_id (hermFl_id y) hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum h

end F3

/-! ## 5. D8: the frame route with the repaired step interface -/

section D8
variable (ρ : FormalRow)

/-- **QRD8's clock induction (`QRD8.itemInv_stZF_frames`) with the repaired step interface `StepResZero`**
(any two frame tuples, columns `colsAt (IxG (rtF T cn)) j`). With every birth frozen (`T = True`, D8's choice)
repair (a) means `cn ≡ true`, and `StepResZero` then needs no `tableLocal`. -/
theorem itemInv_stZF_frames_zero (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (T : QUO2aRun.Bix → Prop)
    (cn : QUO2aRun.TabMode) (y : ρ.κ → ℝ) (p p' : QUO2aRun.Bix → Frm ρ.L) (hfl : MetaZF (fl y)) {ε u Γ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (θP θS : ℕ → ℝ)
    (N : ℕ) (ok : OKF ρ fl T cn y p p' N)
    (hpass : ∀ k (hk : k < N), PassRes (W ρ y).P (stZF ρ fl T cn y p k).Y
      (stZF ρ fl T cn y p' k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl T cn y p k).F
        (stZF ρ fl T cn y p k).gt (stZF ρ fl T cn y p k).Y.st)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl T cn y p' k).F
        (stZF ρ fl T cn y p' k).gt (stZF ρ fl T cn y p' k).Y.st)
      (Wrun W₀ (thetaPS θP θS) k) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) ε u Pf φ
      (colsAt (IxG (QRD8.rtF ρ T cn)) k) (fun b => dist (p' b) (p b)))
    (hstep : ∀ k (hk : k < N), StepResZero (W ρ y).P (zF ρ fl T cn y p k) (zF ρ fl T cn y p' k)
      (ok.nfA k hk) (ok.nfB k hk) (rgF ρ fl T cn y p k) (I1OpRun.birthsAt ρ.hist k)
      (tMix T p (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k) (zF ρ fl T cn y p k))
      (tMix T p' (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k) (zF ρ fl T cn y p' k))
      (fun τ => cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1))
      (Wrun W₀ (thetaPS θP θS) k * (1 + θP k))
      (Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε u Γ Pf φ
      (colsAt (IxG (QRD8.rtF ρ T cn)) k) (colsAt (IxG (QRD8.rtF ρ T cn)) (k + 1))
      (fun b => dist (p' b) (p b))) :
    ∀ j ≤ N, ItemInv (Wrun W₀ (thetaPS θP θS) j) ε u Pf φ (colsAt (IxG (QRD8.rtF ρ T cn)) j)
      (fun b => dist (p' b) (p b)) (stZF ρ fl T cn y p j).Y (stZF ρ fl T cn y p' j).Y := by
  refine itemInv_run_cols _ _ W₀ (thetaPS θP θS) N ?_ fun k hk h => ?_
  · rw [colsAt_zero]
    exact itemInv_start_ZF ρ fl T cn (W := W₀) hW₀ hε.le Pf φ ∅ _ y p p'
  · have hW2 : Wrun W₀ (thetaPS θP θS) k * (1 + thetaPS θP θS k) =
        Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k) := by unfold thetaPS; ring
    rw [hW2]
    have h1 := itemInv_passRes (hpass k hk) h
    have h2 := itemInv_metaZF hfl k h1
    have h4 := itemInv_stepResZero hε hε1 hu hΓ0 hΓ
      (colsAt_mono (IxG (QRD8.rtF ρ T cn)) (Nat.le_succ k)) (hstep k hk) h2
    obtain ⟨hkk, hFF⟩ := stZF_kF ρ fl T cn y (metaZF_k hfl) p p' k
    have hR : rgF ρ fl T cn y p' k = rgF ρ fl T cn y p k := by
      unfold rgF; rw [hkk, hFF]
    rw [stZF_succ_Y, stZF_succ_Y, hR]
    exact h4

end D8

end QRRA
