import imbrie.QPS2JStep
import imbrie.QPS2JCols
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1OpStep
import imbrie.QUNearDef
import imbrie.QUNvItem
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.QULocNF
import imbrie.I1RPPass

/-! # QPS2JRun · the assembled clock induction on the frozen filtered copies (S2, milestone 1)

`QA_ROADMAP.md` item S2; log `QP_S2J_log.md` §1–2.

**The assembled theorem `itemInv_stZF`.** For every metadata filter `fl y` (`MetaZF`: the identity, `zeroBad`,
`isoFl`), along the two frozen filtered copies `stZF ρ fl rt.T rt.cn y (π x x)` and `… (π x y)` of a row:
`ItemInv (W₀ ∏_{k<j}(1+θP_k)(1+θS_k))` over the columns read so far (`colsAt (IxG rt) j`) at every clock
`j ≤ N ≤ ρ.clock`, from exactly these per-clock statements about the run:

* `OKF`: the state invariants the correspondences read (`NearOK` before the pass; nonempty origin intervals
  of the pending records before the pass and of the filtered state before the step), the filtered analogue
  of `QUNvRun.TwoRun.OK`;
* `PassRes` (clock `k`): for every correspondence and coefficients satisfying the invariant before the pass,
  new columns for the split, shell and residual moduli (`cd`, `cr`, `cR`) and sizes `S` with the
  non-old fields of `QUNv.Hyp` (`PassMod`: `ordN pendN split splitN shell maj maj' res resN`) and the
  envelope and sector inequalities of the explicit outputs `outA/outO/outP` at `W(1+θP_k)`;
* `StepRes` (clock `k`): for every correspondence and coefficients satisfying the invariant before the step
  (over `colsAt (k+1)`), in-run rotation columns `ρin` with the endpoint bounds of the own provider, the
  localized-conjugation data of records and run-mode tables (`LocConjB`), the Hermitian slices of canonical
  tables, and the envelope and sector inequalities of the explicit outputs `stA/stO/stP` at `W(1+θP)(1+θS)`.

Built from: `itemInv_pass` (via `itemInv_passRes`), `itemInv_metaZF` (the filter, no loss),
`itemInv_cols_mono` (the new columns of the clock), `itemInv_step` with `rot_mix_cols` (via
`itemInv_stepRes`: the frozen births' rotation columns are PROVED, `frz_mem_colsAt`), and the register lemma
`stZF_kF` (the two runs commit the same register; the step's `R′` is the same on both sides).

**Readouts.** `itemInv_stZF_clock`: at `N = ρ.clock` the column set is `IxG rt` (`colsAt_IxG`);
`sens_stZF`: P5 on every pair of `Pr` with `J_b = 2 W_N ε^{u P_b}`, for the real run (`fl = id`) and the
ghost-free copy (`fl = isoFl ρ`) alike. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPS2

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1RLDefs I1QNat I1OpStep QUNear QUNv
  QUO2a QPFRow QULocNF I1RPPass

variable {L : ℕ}

/-! ## 0. The invariant's body -/

/-- The body of `ItemInv` at a given correspondence and coefficients. -/
def ItemInvB (W ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin L → ℝ)
    (cols : Finset QUO2aRun.Bix) (d : QUO2aRun.Bix → ℝ) {Y Y' : GState L} (e : LocIso (UL L) Y Y')
    (ua : QUO2aRun.Bix → Y.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Y.st.ord.idx → ℝ)
    (up : QUO2aRun.Bix → PSub (UL L) Y → ℝ) : Prop :=
    (∀ b j, 0 ≤ ua b j) ∧ (∀ b i, 0 ≤ uo b i) ∧ (∀ b q, 0 ≤ up b q) ∧
    (∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b) ∧
    (∀ i, ‖(Y'.st.ord.entry (eoU e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b) ∧
    (∀ q, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤ ∑ b ∈ cols, up b q * d b) ∧
    (∀ b ∈ cols, ∀ j, ua b j ≤
      env W ε u (Y.st.atom j).weight (Y.st.atom j).grade (Pf b) (aPhi φ b (Y.st.atom j))) ∧
    (∀ b ∈ cols, ∀ i, uo b i ≤ env W ε u (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade (Pf b)
      (φ b (Y.st.ord.entry i).anchor)) ∧
    (∀ b ∈ cols, ∀ q, up b q ≤ env W ε u (Y.st.pend.entry q.1).weight (Y.st.pend.entry q.1).grade (Pf b)
      (φ b (Y.st.pend.entry q.1).anchor)) ∧
    (∀ b ∈ cols, ∑ j, ua b j ≤ W * ε ^ (u * (Pf b : ℝ))) ∧
    (∀ b ∈ cols, ∀ s : Finset Y.st.ord.idx, ∑ i ∈ s, uo b i ≤ W * ε ^ (u * (Pf b : ℝ))) ∧
    (∀ b ∈ cols, ∀ s : Finset (PSub (UL L) Y), ∑ q ∈ s, up b q ≤ W * ε ^ (u * (Pf b : ℝ)))

theorem itemInv_iff {W ε u : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {cols : Finset QUO2aRun.Bix} {d : QUO2aRun.Bix → ℝ} {Y Y' : GState L} :
    ItemInv W ε u Pf φ cols d Y Y' ↔ ∃ e ua uo up, ItemInvB W ε u Pf φ cols d (Y := Y) (Y' := Y') e ua uo up :=
  Iff.rfl

/-! ## 1. The pass residual -/

section Pass
variable {Y Y' : GState L} {P P' : Params}

/-- **The non-old fields of `QUNv.Hyp`**: partner sizes, the split, shell and residual moduli. -/
structure PassMod (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (B : Bds P Y) :
    Prop where
  ordN : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op‖ ≤ B.No i
  pendN : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op‖ ≤ B.Np q
  split : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - π.gd i‖ ≤ B.ηd i
  splitN : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i)‖ ≤ B.Nd i
  shell : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ B.rs x * B.Ms x
  maj : ∀ x, ‖ah π x‖ ≤ B.Ms x
  maj' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ B.Ms x
  res : ∀ i, i ∈ Weak.sel P Y.st →
    ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i) - RN P Y.st (lF P Y) π i‖ ≤ B.ηR i
  resN : ∀ i, i ∈ Weak.sel P Y.st → ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i)‖ ≤ B.NR i

/-- The columns of a pass: the invariant's old coefficients and new split, shell and residual columns. -/
def passU (ua : QUO2aRun.Bix → Y.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Y.st.ord.idx → ℝ)
    (upU : QUO2aRun.Bix → Y.st.pend.idx → ℝ) (cd : QUO2aRun.Bix → Y.st.ord.idx → ℝ)
    (cr : QUO2aRun.Bix → AccN P Y.st (lF P Y) → ℝ) (cR : QUO2aRun.Bix → Y.st.ord.idx → ℝ) :
    QUO2aRun.Bix → QPS2.PCol P Y :=
  fun b => ⟨ua b, uo b, upU b, cd b, cr b, cR b⟩

/-- **The pass residual of a clock** (see the header). -/
def PassRes (P : Params) (Y Y' : GState L) (hY : NearOK P (UL L) (UL L) Y)
    (hY' : NearOK P (UL L) (UL L) Y') (hne : ∀ q, (Y.ori q).I.Nonempty)
    (hne' : ∀ q, (Y'.ori q).I.Nonempty) (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    (W W' ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin L → ℝ) (cols : Finset QUO2aRun.Bix)
    (d : QUO2aRun.Bix → ℝ) : Prop :=
  ∀ (e : LocIso (UL L) Y Y') ua uo up, ItemInvB W ε u Pf φ cols d e ua uo up →
    ∃ (cd : QUO2aRun.Bix → Y.st.ord.idx → ℝ) (cr : QUO2aRun.Bix → AccN P Y.st (lF P Y) → ℝ)
      (cR : QUO2aRun.Bix → Y.st.ord.idx → ℝ) (S : QPS2.PSz P Y),
      (∀ b i, 0 ≤ cd b i) ∧ (∀ b x, 0 ≤ cr b x) ∧ (∀ b i, 0 ≤ cR b i) ∧ S.Nonneg ∧
      PassMod (⟨SameMeta.refl P, hY, hY', e, hne, hne'⟩ : PCtx P P Y Y') π π'
        ((PCol.lin cols d (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR)).bds S) ∧
      (∀ b ∈ cols, ∀ j, outA π (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR)
          S b j ≤ env W' ε u ((PX.FC.cpassC P Y π (lF P Y)).st.atom j).weight
        ((PX.FC.cpassC P Y π (lF P Y)).st.atom j).grade (Pf b)
        (aPhi φ b ((PX.FC.cpassC P Y π (lF P Y)).st.atom j))) ∧
      (∀ b ∈ cols, ∀ i, outO π (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR)
          S b i ≤ env W' ε u ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).weight
        ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).grade (Pf b)
        (φ b ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).anchor)) ∧
      (∀ b ∈ cols, ∀ q : PSub (UL L) (PX.FC.cpassC P Y π (lF P Y)),
        outP π (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) S b q.1 ≤
          env W' ε u ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).weight
          ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).grade (Pf b)
          (φ b ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).anchor)) ∧
      (∀ b ∈ cols, ∑ j, outA π (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR)
          S b j ≤ W' * ε ^ (u * (Pf b : ℝ))) ∧
      (∀ b ∈ cols, ∀ s : Finset (PX.FC.cpassC P Y π (lF P Y)).st.ord.idx,
        ∑ i ∈ s, outO π (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) S b i ≤
          W' * ε ^ (u * (Pf b : ℝ))) ∧
      (∀ b ∈ cols, ∀ s : Finset (PSub (UL L) (PX.FC.cpassC P Y π (lF P Y))),
        ∑ q ∈ s, outP π (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) S b q.1 ≤
          W' * ε ^ (u * (Pf b : ℝ)))

/-- **The pass of a clock from its residual** (`itemInv_pass` with `QUNv.Hyp` assembled from the invariant's
old items, `hyp_old_of_itemInv`, and `PassMod`). -/
theorem itemInv_passRes {P : Params} {Y Y' : GState L} {hY : NearOK P (UL L) (UL L) Y}
    {hY' : NearOK P (UL L) (UL L) Y'} {hne : ∀ q, (Y.ori q).I.Nonempty}
    {hne' : ∀ q, (Y'.ori q).I.Nonempty} {π : I1WPass.Prim Y.st} {π' : I1WPass.Prim Y'.st}
    {W W' ε u : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ} {cols : Finset QUO2aRun.Bix}
    {d : QUO2aRun.Bix → ℝ} (hres : PassRes P Y Y' hY hY' hne hne' π π' W W' ε u Pf φ cols d)
    (h : ItemInv W ε u Pf φ cols d Y Y') :
    ItemInv W' ε u Pf φ cols d (PX.FC.cpassC P Y π (lF P Y)) (PX.FC.cpassC P Y' π' (lF P Y')) := by
  obtain ⟨e, ua, uo, up, hB⟩ := h
  obtain ⟨cd, cr, cR, S, hcd, hcr, hcR, hS, hmod, hEA, hEO, hEP, hSA, hSO, hSP⟩ := hres e ua uo up hB
  obtain ⟨h1, h2, h3, hA, hO, hP, -⟩ := hB
  let c : PCtx P P Y Y' := ⟨SameMeta.refl P, hY, hY', e, hne, hne'⟩
  obtain ⟨oA, oO, oP⟩ := hyp_old_of_itemInv c ua uo up hA hO hP
  refine itemInv_pass c π π' (passU ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) S
    (fun b => ⟨h1 b, h2 b, fun q => h3 b _, hcd b, hcr b, hcR b⟩) hS ?_ hEA hEO hEP hSA hSO hSP
  exact ⟨oA, oO, hmod.ordN, oP, hmod.pendN, hmod.split, hmod.splitN, hmod.shell, hmod.maj, hmod.maj',
    hmod.res, hmod.resN⟩

end Pass

/-! ## 2. The step residual (frozen copies' provider) -/

section StepR
variable {Z Z' : GState L}

/-- The rotations of the births of clock `k` under the frozen copies' provider. -/
abbrev tMix (T : QUO2aRun.Bix → Prop) (p : QUO2aRun.Bix → unitaryGroup (Config L) ℂ) (R2 : QUO2aRun.Prov L)
    (k : ℕ) (bs : List QUO2aRun.Trip) (Z : GState L) : Fin bs.length → unitaryGroup (Config L) ℂ :=
  fun i => QUO2aRun.mixProv T (QUO2aRun.frzProv p) R2 k (bs.get i) Z

/-- **The step residual of a clock** (see the header): rotations of `mixProv T (frzProv p) R2`. -/
def StepRes (P : Params) (Z Z' : GState L) (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (T : QUO2aRun.Bix → Prop) (p p' : QUO2aRun.Bix → unitaryGroup (Config L) ℂ) (R2 : QUO2aRun.Prov L)
    (k : ℕ) (cn : TIx L bs → Bool)
    (W W' ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin L → ℝ) (cols : Finset QUO2aRun.Bix)
    (d : QUO2aRun.Bix → ℝ) : Prop :=
  ∀ (e : LocIso (UL L) Z Z') ua uo up, ItemInvB W ε u Pf φ cols d e ua uo up →
    ∃ (ρin : QUO2aRun.Bix → Fin bs.length → ℝ) (Mo : Z.st.ord.idx → ℝ)
      (Bo : Z.st.ord.idx → Finset (Fin bs.length)) (Mp : Z.st.pend.idx → ℝ)
      (Bp : Z.st.pend.idx → Finset (Fin bs.length)) (Mt : TIx L bs → ℝ)
      (Bt : TIx L bs → Finset (Fin bs.length)) (S : TIx L bs → Finset Z.st.pend.idx),
      (∀ b i, 0 ≤ ρin b i) ∧ (∀ i, 0 ≤ Mo i) ∧ (∀ q, 0 ≤ Mp q) ∧ (∀ τ, 0 ≤ Mt τ) ∧
      -- in-run births: endpoint columns
      (∀ i, ¬ T (k, bs.get i) →
        ‖(R2 k (bs.get i) Z' : Op L) - (R2 k (bs.get i) Z : Op L)‖ ≤ ∑ b ∈ cols, ρin b i * d b) ∧
      -- localized conjugation: records and run-mode tables
      (∀ i, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs (tMix T p R2 k bs Z) (tMix T p' R2 k bs Z')
        (Z.st.ord.entry i).op (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i)) ∧
      (∀ q, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs (tMix T p R2 k bs Z) (tMix T p' R2 k bs Z')
        (Z.st.pend.entry q).op (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q)) ∧
      (∀ τ, cn τ = false → LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs (tMix T p R2 k bs Z)
        (tMix T p' R2 k bs Z') ((QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)).Atab τ)
        ((QUO2aRun.stepDataT P Z' R' bs (tMix T p' R2 k bs Z')).Atab τ) (Mt τ) (Bt τ)) ∧
      -- canonical tables: Hermitian slices
      (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
        ((QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)).tCore τ)
        ((QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)).Atab τ) c).IsHermitian) ∧
      (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
        ((QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)).tCore τ)
        ((QUO2aRun.stepDataT P Z' R' bs (tMix T p' R2 k bs Z')).Atab τ) c).IsHermitian) ∧
      (∀ τ q, (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)).asgQ q = some τ → q ∈ S τ) ∧
      -- envelopes and sectors of the explicit outputs at `W'`
      (∀ b ∈ cols, ∀ j, stA (P := P) R' bs (tMix T p R2 k bs Z) cn ua
          (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) S Mt Bt (rhoMix T k bs ρin) b j ≤
        env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.atom j).weight
          ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.atom j).grade (Pf b)
          (aPhi φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.atom j))) ∧
      (∀ b ∈ cols, ∀ i, stO (P := P) R' bs (tMix T p R2 k bs Z) cn uo
          (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) Mo Bo Mp Bp (rhoMix T k bs ρin) b i ≤
        env W' ε u
          ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.ord.entry i).weight
          ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.ord.entry i).grade
          (Pf b)
          (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.ord.entry i).anchor)) ∧
      (∀ b ∈ cols, ∀ q, stP (P := P) R' bs (tMix T p R2 k bs Z) cn
          (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) Mp Bp (rhoMix T k bs ρin) b q ≤
        env W' ε u
          ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.pend.entry q.1).weight
          ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.pend.entry q.1).grade
          (Pf b)
          (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.pend.entry
            q.1).anchor)) ∧
      (∀ b ∈ cols, ∑ j, stA (P := P) R' bs (tMix T p R2 k bs Z) cn ua
          (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) S Mt Bt (rhoMix T k bs ρin) b j ≤
        W' * ε ^ (u * (Pf b : ℝ))) ∧
      (∀ b ∈ cols, ∀ s : Finset (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn).st.ord.idx,
        ∑ i ∈ s, stO (P := P) R' bs (tMix T p R2 k bs Z) cn uo
          (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) Mo Bo Mp Bp (rhoMix T k bs ρin) b i ≤
        W' * ε ^ (u * (Pf b : ℝ))) ∧
      (∀ b ∈ cols, ∀ s : Finset (PSub (UL L)
          (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn)),
        ∑ q ∈ s, stP (P := P) R' bs (tMix T p R2 k bs Z) cn
          (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) Mp Bp (rhoMix T k bs ρin) b q ≤
        W' * ε ^ (u * (Pf b : ℝ)))

/-- **The step of a clock from its residual**: the frozen births' rotation columns are exact
(`rot_mix_cols`), the rest is `StepRes`. -/
theorem itemInv_stepRes {P : Params} {hne : ∀ q, (Z.ori q).I.Nonempty} {hne' : ∀ q, (Z'.ori q).I.Nonempty}
    {R' : PP.Reg} {bs : List QUO2aRun.Trip} {T : QUO2aRun.Bix → Prop}
    {p p' : QUO2aRun.Bix → unitaryGroup (Config L) ℂ} {R2 : QUO2aRun.Prov L} {k : ℕ}
    {cn : TIx L bs → Bool} {W W' ε u : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {cols : Finset QUO2aRun.Bix} {d : QUO2aRun.Bix → ℝ}
    (hd : ∀ b ∈ cols, d b = @dist (QUO2a.Frm L) _ (p' b) (p b))
    (hT : ∀ i, T (k, bs.get i) → (k, bs.get i) ∈ cols)
    (hres : StepRes P Z Z' hne hne' R' bs T p p' R2 k cn W W' ε u Pf φ cols d)
    (h : ItemInv W ε u Pf φ cols d Z Z') :
    ItemInv W' ε u Pf φ cols d (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs (tMix T p R2 k bs Z)) cn)
      (QUO2aRun.outR (QUO2aRun.stepDataT P Z' R' bs (tMix T p' R2 k bs Z')) cn) := by
  obtain ⟨e, ua, uo, up, hB⟩ := h
  obtain ⟨ρin, Mo, Bo, Mp, Bp, Mt, Bt, S, hs⟩ := hres e ua uo up hB
  obtain ⟨hρin, hMo, hMp, hMt, hin, hLo, hLp, hLt, hH, hH', hS, hEA, hEO, hEP, hSA, hSO, hSP⟩ := hs
  obtain ⟨h1, h2, h3, hA, hO, hP, -⟩ := hB
  refine itemInv_step (SameMeta.refl P) e hne hne' R' bs (tMix T p R2 k bs Z) (tMix T p' R2 k bs Z') cn
    ua uo (fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩) h1 h2 (fun b q => h3 b _) hA hO
    (fun q => by rw [epU_apply]; exact hP _) (rhoMix T k bs ρin) (rhoMix_nonneg hρin)
    (fun i => rot_mix_cols T p p' R2 k bs Z Z' cols d hd hT ρin hin i)
    Mo hMo Bo hLo Mp hMp Bp hLp Mt hMt Bt hLt hH hH' S hS hEA hEO hEP hSA hSO hSP

end StepR

/-! ## 3. The frozen filtered copies: registers, births, one clock -/

section Run
variable (ρ : FormalRow) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L) (T : QUO2aRun.Bix → Prop)
  (cn : QUO2aRun.TabMode) (y : ρ.κ → ℝ)

/-- The filtered state before the step of clock `k`. -/
abbrev zF (p : QUO2aRun.Bix → Frm ρ.L) (k : ℕ) : GState ρ.L :=
  fl y k (PX.FC.wPassC ρ.par' (W ρ y) (stZF ρ fl T cn y p k))

/-- The register committed at clock `k`. -/
abbrev rgF (p : QUO2aRun.Bix → Frm ρ.L) (k : ℕ) : PP.Reg :=
  cc (commitBs (cfg (W ρ y).par (stZF ρ fl T cn y p k).Y.st.k) (stZF ρ fl T cn y p k).F
    (I1OpRun.birthsAt ρ.hist k))

/-- One clock of the filtered copy, unfolded. -/
theorem stZF_succ_Y (p : QUO2aRun.Bix → Frm ρ.L) (k : ℕ) :
    (stZF ρ fl T cn y p (k + 1)).Y =
      QUO2aRun.outR (QUO2aRun.stepDataT (W ρ y).P (zF ρ fl T cn y p k) (rgF ρ fl T cn y p k)
        (I1OpRun.birthsAt ρ.hist k) (tMix T p (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k) (zF ρ fl T cn y p k)))
        (fun τ => cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1)) := rfl

/-- **The two frozen copies commit the same register and counter** at every clock, whatever the frames,
for a filter that keeps the counter (every `MetaZF`). -/
theorem stZF_kF (hk : ∀ j Z, (fl y j Z).st.k = Z.st.k) (p p' : QUO2aRun.Bix → Frm ρ.L) (j : ℕ) :
    (stZF ρ fl T cn y p' j).Y.st.k = (stZF ρ fl T cn y p j).Y.st.k ∧
      (stZF ρ fl T cn y p' j).F = (stZF ρ fl T cn y p j).F := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · show (zF ρ fl T cn y p' j).st.k + 1 = (zF ρ fl T cn y p j).st.k + 1
      rw [hk, hk]
      exact congrArg (· + 1) h1
    · show rgF ρ fl T cn y p' j = rgF ρ fl T cn y p j
      unfold rgF
      rw [h1, h2]

/-- Every metadata filter keeps the counter. -/
theorem metaZF_k {fl0 : ℕ → GState L → GState L} (h : MetaZF fl0) (j : ℕ) (Z : GState L) :
    (fl0 j Z).st.k = Z.st.k := by
  obtain ⟨Zr, hf, -⟩ := h
  rw [hf j Z]
  rfl

/-- **Every frozen birth of a clock before the row's clock is a column of the next clock** (the structural
hypothesis `hT` of `rot_mix_cols`, proved). -/
theorem frz_mem_colsAt (rt : RouteG ρ) {k : ℕ} (hk : k < ρ.clock) (i : Fin (I1OpRun.birthsAt ρ.hist k).length)
    (hT : rt.T (k, (I1OpRun.birthsAt ρ.hist k).get i)) :
    (k, (I1OpRun.birthsAt ρ.hist k).get i) ∈ colsAt (IxG rt) (k + 1) := by
  simp only [colsAt, IxG, Finset.mem_filter, mem_bixG]
  exact ⟨⟨⟨hk, List.get_mem _ _⟩, hT⟩, Nat.lt_succ_self k⟩

/-- **The state invariants of the two frozen filtered copies** (the analogue of `QUNvRun.TwoRun.OK`). -/
structure OKF (p p' : QUO2aRun.Bix → Frm ρ.L) (N : ℕ) : Prop where
  okA : ∀ j, j < N → NearOK (W ρ y).P (UL ρ.L) (UL ρ.L) (stZF ρ fl T cn y p j).Y
  okB : ∀ j, j < N → NearOK (W ρ y).P (UL ρ.L) (UL ρ.L) (stZF ρ fl T cn y p' j).Y
  neA : ∀ j, j < N → ∀ q, ((stZF ρ fl T cn y p j).Y.ori q).I.Nonempty
  neB : ∀ j, j < N → ∀ q, ((stZF ρ fl T cn y p' j).Y.ori q).I.Nonempty
  nfA : ∀ j, j < N → ∀ q, ((zF ρ fl T cn y p j).ori q).I.Nonempty
  nfB : ∀ j, j < N → ∀ q, ((zF ρ fl T cn y p' j).ori q).I.Nonempty

end Run

/-! ## 4. The assembled theorem -/

theorem Wrun_nonneg {W₀ : ℝ} (hW : 0 ≤ W₀) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k) (j : ℕ) : 0 ≤ Wrun W₀ θ j :=
  mul_nonneg hW (Finset.prod_nonneg fun k _ => by linarith [hθ k])

/-- The per-clock loss of a clock: pass then step. -/
def thetaPS (θP θS : ℕ → ℝ) (k : ℕ) : ℝ := (1 + θP k) * (1 + θS k) - 1

theorem thetaPS_nonneg {θP θS : ℕ → ℝ} (hP : ∀ k, 0 ≤ θP k) (hS : ∀ k, 0 ≤ θS k) (k : ℕ) :
    0 ≤ thetaPS θP θS k := by
  unfold thetaPS; nlinarith [hP k, hS k]

/-- **The assembled clock induction on the frozen filtered copies** (see the header). The base-frame run is at
`p = π x x`, the moved run at `p′ = π x y`; columns `colsAt (IxG rt) j`; distances `d_b = dist(p′ b, p b)`. -/
theorem itemInv_stZF {ρ : FormalRow} (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    (x y : ρ.κ → ℝ) (hfl : MetaZF (fl y)) {ε u : ℝ} (hε : 0 ≤ ε) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k)
    (hθS : ∀ k, 0 ≤ θS k) (N : ℕ) (hN : N ≤ ρ.clock)
    (ok : OKF ρ fl rt.T rt.cn y (piR rt x x) (piR rt x y) N)
    (hpass : ∀ k (hk : k < N), PassRes (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y
      (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x x) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y.st)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x y) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x y) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y.st)
      (Wrun W₀ (thetaPS θP θS) k) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) ε u Pf φ
      (colsAt (IxG rt) k) (fun b => dist (piR rt x y b) (piR rt x x b)))
    (hstep : ∀ k (hk : k < N), StepRes (W ρ y).P (zF ρ fl rt.T rt.cn y (piR rt x x) k)
      (zF ρ fl rt.T rt.cn y (piR rt x y) k) (ok.nfA k hk) (ok.nfB k hk) (rgF ρ fl rt.T rt.cn y (piR rt x x) k)
      (I1OpRun.birthsAt ρ.hist k) rt.T (piR rt x x) (piR rt x y) (ownG ρ y) k
      (fun τ => rt.cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1))
      (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε u Pf φ
      (colsAt (IxG rt) (k + 1)) (fun b => dist (piR rt x y b) (piR rt x x b))) :
    ∀ j ≤ N, ItemInv (Wrun W₀ (thetaPS θP θS) j) ε u Pf φ (colsAt (IxG rt) j)
      (fun b => dist (piR rt x y b) (piR rt x x b))
      (stZF ρ fl rt.T rt.cn y (piR rt x x) j).Y (stZF ρ fl rt.T rt.cn y (piR rt x y) j).Y := by
  have hθ := thetaPS_nonneg hθP hθS
  refine itemInv_run_cols _ _ W₀ (thetaPS θP θS) N ?_ fun k hk h => ?_
  · rw [colsAt_zero]
    exact itemInv_start_ZF ρ fl rt.T rt.cn (W := W₀) hW₀ hε Pf φ ∅ _ y (piR rt x x) (piR rt x y)
  · have hWk := Wrun_nonneg hW₀ hθ k
    have hW1 : 0 ≤ Wrun W₀ (thetaPS θP θS) k * (1 + θP k) := mul_nonneg hWk (by linarith [hθP k])
    have hW2 : Wrun W₀ (thetaPS θP θS) k * (1 + thetaPS θP θS k) =
        Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k) := by unfold thetaPS; ring
    rw [hW2]
    -- the pass
    have h1 := itemInv_passRes (hpass k hk) h
    -- the filter
    have h2 := itemInv_metaZF hfl k h1
    -- the columns of the clock
    have h3 := itemInv_cols_mono hW1 hε (colsAt_mono (IxG rt) (Nat.le_succ k)) h2
    -- the step
    have h4 := itemInv_stepRes (fun b _ => rfl)
      (fun i hT => frz_mem_colsAt ρ rt (lt_of_lt_of_le hk hN) i hT) (hstep k hk) h3
    -- the second run commits the same register
    obtain ⟨hkk, hFF⟩ := stZF_kF ρ fl rt.T rt.cn y (metaZF_k hfl) (piR rt x x) (piR rt x y) k
    have hR : rgF ρ fl rt.T rt.cn y (piR rt x y) k = rgF ρ fl rt.T rt.cn y (piR rt x x) k := by
      unfold rgF; rw [hkk, hFF]
    rw [stZF_succ_Y, stZF_succ_Y, hR]
    exact h4

/-- **At the row's clock**: the invariant over all frozen births of the route. -/
theorem itemInv_stZF_clock {ρ : FormalRow} (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    (x y : ρ.κ → ℝ) (hfl : MetaZF (fl y)) {ε u : ℝ} (hε : 0 ≤ ε) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k)
    (hθS : ∀ k, 0 ≤ θS k) (ok : OKF ρ fl rt.T rt.cn y (piR rt x x) (piR rt x y) ρ.clock)
    (hpass : ∀ k (hk : k < ρ.clock), PassRes (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y
      (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x x) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y.st)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x y) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x y) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y.st)
      (Wrun W₀ (thetaPS θP θS) k) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) ε u Pf φ
      (colsAt (IxG rt) k) (fun b => dist (piR rt x y b) (piR rt x x b)))
    (hstep : ∀ k (hk : k < ρ.clock), StepRes (W ρ y).P (zF ρ fl rt.T rt.cn y (piR rt x x) k)
      (zF ρ fl rt.T rt.cn y (piR rt x y) k) (ok.nfA k hk) (ok.nfB k hk) (rgF ρ fl rt.T rt.cn y (piR rt x x) k)
      (I1OpRun.birthsAt ρ.hist k) rt.T (piR rt x x) (piR rt x y) (ownG ρ y) k
      (fun τ => rt.cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1))
      (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε u Pf φ
      (colsAt (IxG rt) (k + 1)) (fun b => dist (piR rt x y b) (piR rt x x b))) :
    ItemInv (Wrun W₀ (thetaPS θP θS) ρ.clock) ε u Pf φ (IxG rt)
      (fun b => dist (piR rt x y b) (piR rt x x b))
      (stZF ρ fl rt.T rt.cn y (piR rt x x) ρ.clock).Y (stZF ρ fl rt.T rt.cn y (piR rt x y) ρ.clock).Y := by
  have := itemInv_stZF rt fl x y hfl hε Pf φ W₀ hW₀ θP θS hθP hθS ρ.clock le_rfl ok hpass hstep ρ.clock le_rfl
  rwa [colsAt_IxG] at this

end QPS2
