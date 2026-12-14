import imbrie.QFEcR5
import imbrie.QFEcMod
import imbrie.QUNearStep
import imbrie.I1RPPass
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QULocNF
import imbrie.I1QNat
import imbrie.I1RLDefs

/-! # QFEcR6 · round six, track `engcore` (Opus lead): the two-rate modulus form, sizes of the second run

QA workflow, round six (second Opus cycle), track `engcore`. New file; no existing file edited. Memo:
`imbrie/QF_EC_plan_r6.md`.

The statement of record `QFEcFrz.Eng` is NOT changed. The leaves with rates `QFEcR5.EngLeavesHR` (round five,
D-EC8) are kept; this file freezes their MODULUS form at two rates and three intermediate statements that the
round-six workers prove in their own files.

1. **The two-rate modulus form `ModR`** (port of `QFEcMod.Mod`). The pass of a clock takes the invariant's body
   at the INPUT rate `ra` and produces the scalar fields `QFEcMod.ModAt` at the OUTPUT rate `rz ≤ ra`. This is
   the form in which the rate drop of D-EC3 is usable: the shell columns `cr` are produced from the input
   envelope at `ra` (`ShLocR`), and the word clause `WSh` is asked at `rz` (`WShOfLocRStmt`). `Mod` at `rz`
   implies `ModR` at any `ra ≥ rz` (`modR_of_mod`, proved here), so `ModR` is no harder than `Mod`.
   `EngInMR` / `EngLeavesMR`: the leaves in two-rate modulus form; `EngOfLeavesMRStmt` (worker): they give the
   statement of record.
2. **The local shell clause at two rates `ShLocR`** and `WShOfLocRStmt` (worker): `ShLocR` at `(A, ra, κ)`, a
   drop `κ + δ ≤ ra − rz`, a margin `rz + δ ≤ B1` with `Γ ≤ ε^{B1}`, and `n A ε^{δ n} ≤ θ` give `QFEcMod.WSh`
   at `rz` for every word of the pass (flat profile), from `QFEcAuditR5.qWordRateU`.
3. **Sizes of the SECOND run** (finding of this round, memo §2). `QPS2.PassMod`'s size fields `ordN`, `pendN`,
   `splitN`, `resN` bound the PARTNER's items (the state `Y'` of run `B`: sample `y`, frames of `x`), not those
   of run `A`. No size theorem exists along run `B`. `SzCoreStmt` / `SzBStmt` (worker): the partner's sizes
   follow from the sizes of run `A` (base `Γ0 ≤ ε^r`) and the invariant's body at rate `r`, at the base
   `(1 + D) ε^r`, where `D ≥ W Σ_c dv c` bounds the ℓ¹ distance of the pair. So the size leaves of the engine
   reduce to ONE-SAMPLE size bounds of run `A` plus a distance bound `D` on the pair, at the price of the rate
   loss `log(1 + D)/log(1/ε)` in the base of the majorant.
4. **Sizes of run `A`: the word algebra** `J6WordStmt` (worker): the outputs of the completed pass that are
   words (ordinary words, `Q`-words) satisfy the size bound `|weight| Γ^{grade}` given the bound on their seeds,
   the contraction of the split, and the capped shells under their majorants (`QFEcSz.maj_of_cap` at
   non-crowded records).
5. **The radius floor `RqFloor`** (definition, for the truth check of this round) and the scalar gate move
   `GateMoveStmt` (worker).

Proved here: `invB_rate_mono`, `modR_of_mod`. Not proved here: the `…Stmt` propositions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEcR6

open PX PX.PW I1RLDefs I1QNat QUNear QUNv QUO2aRun QUO2a QRS4C QULocNF I1RPPass

variable {L : ℕ}

/-! ## 1. The invariant's body is antitone in the rate -/

section Body
variable {Y Y' : GState L}

/-- **The body `QFEcPassW.InvB` at the rate `r` gives the body at any rate `r' ≤ r`** (same coefficients, same
correspondence, same ledger). -/
theorem invB_rate_mono {W ε r r' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : r' ≤ r) {κ : Type}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {σ : Sec} {tb : κ → Y.st.aIdx → ℝ}
    {e : LocIso (UL L) Y Y'} {ua : κ → Y.st.aIdx → ℝ} {uo : κ → Y.st.ord.idx → ℝ}
    {up : κ → PSub (UL L) Y → ℝ}
    (h : QFEcPassW.InvB W ε r S φ dv σ tb e ua uo up) :
    QFEcPassW.InvB W ε r' S φ dv σ tb e ua uo up := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun c hc j => ?_,
    fun c hc i => QFEcR5.le_env_rate (h2 c i) le_rfl hε hε1 hr (h8 c hc i),
    fun c hc q => QFEcR5.le_env_rate (h3 c q) le_rfl hε hε1 hr (h9 c hc q), h10, h11, h12⟩
  by_cases ht : (Y.st.atom j).IsTable
  · have h7j := h7 c hc j
    rw [QFEcFrz.aBd_tab ht] at h7j
    rw [QFEcFrz.aBd_tab ht]
    exact h7j
  · have h7j := h7 c hc j
    rw [QFEcFrz.aBd_ntab ht] at h7j
    rw [QFEcFrz.aBd_ntab ht]
    exact QFEcR5.le_env_rate (h1 c j) le_rfl hε hε1 hr h7j

end Body

/-! ## 2. The two-rate modulus form -/

section Red
variable {Y Y' : GState L} {P P' : Params}

/-- **FROZEN (round six): the named leaves of one pass at two rates.** As `QFEcMod.Mod`, except that the
invariant's body is taken at the INPUT rate `ra` and the scalar fields `QFEcMod.ModAt` (envelopes of the split
and residual columns, the word clause `WSh`, the sizes and sectors) are asked at the OUTPUT rate `rz ≤ ra`.
The constants `Cst` are at the output rate (`Γ ≤ ε^{rz}`). -/
structure ModR (hm : SameMeta P P') (hY : NearOK P (UL L) (UL L) Y) (hY' : NearOK P' (UL L) (UL L) Y')
    (hne : ∀ q, (Y.ori q).I.Nonempty) (hne' : ∀ q, (Y'.ori q).I.Nonempty)
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (W W1 W' ε ra rz θ Γ : ℝ) {κ : Type}
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : Sec) (tb : κ → Y.st.aIdx → ℝ) : Prop where
  cst : QFEcMod.Cst W W1 W' ε rz θ Γ
  drop : rz ≤ ra
  cols : ∀ (e : LocIso (UL L) Y Y') ua uo up, QFEcPassW.InvB W ε ra S φ dv σ tb e ua uo up →
    ∃ (cd : κ → Y.st.ord.idx → ℝ) (cr : κ → AccN P Y.st (lF P Y) → ℝ) (cR : κ → Y.st.ord.idx → ℝ)
      (Sz : QPS2.PSz P Y),
      QPS2.PassMod (⟨hm, hY, hY', e, hne, hne'⟩ : PCtx P P' Y Y') π π'
        ((QPS2.PCol.lin S dv (QFEcMod.colM hne ua uo up cd cr cR)).bds Sz) ∧
      QFEcMod.ModAt P Y hne W W1 ε rz θ Γ S φ σ σ' ua uo up cd cr cR Sz

/-- **`Mod` at the output rate is `ModR` at any input rate above it** (proved). -/
theorem modR_of_mod {hm : SameMeta P P'} {hY : NearOK P (UL L) (UL L) Y}
    {hY' : NearOK P' (UL L) (UL L) Y'} {hne : ∀ q, (Y.ori q).I.Nonempty}
    {hne' : ∀ q, (Y'.ori q).I.Nonempty} {π : I1WPass.Prim Y.st} {π' : I1WPass.Prim Y'.st}
    {W W1 W' ε ra rz θ Γ : ℝ} {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {σ σ' : Sec}
    {tb : κ → Y.st.aIdx → ℝ}
    (h : QFEcMod.Mod hm hY hY' hne hne' π π' W W1 W' ε rz θ Γ S φ dv σ σ' tb) (hr : rz ≤ ra) :
    ModR hm hY hY' hne hne' π π' W W1 W' ε ra rz θ Γ S φ dv σ σ' tb :=
  ⟨h.cst, hr, fun e ua uo up hB => h.cols e ua uo up (invB_rate_mono h.cst.ε0 h.cst.ε1 hr hB)⟩

end Red

/-- **TO PROVE (worker `QFEcMr`): one pass at two rates.** `ModR` and `Inv` at `(W, ra)` with the ledger `tb`
before the pass give `Inv` at `(W', rz)` with the ledger `ledgPass tb` after it, along `passIsoN` (the template
is `QFEcPassW.inv_of_res` with `QFEcMod.pRes_of_mod`'s body; the output envelopes are those of `QFEcMod` at the
rate `rz`, after `invB_rate_mono`). -/
def InvOfModRStmt : Prop :=
  ∀ {L : ℕ} {Y Y' : GState L} {P P' : Params} (hm : SameMeta P P') (hY : NearOK P (UL L) (UL L) Y)
    (hY' : NearOK P' (UL L) (UL L) Y') (hne : ∀ q, (Y.ori q).I.Nonempty)
    (hne' : ∀ q, (Y'.ori q).I.Nonempty) (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    (W W1 W' ε ra rz θ Γ : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : Sec)
    (tb : κ → Y.st.aIdx → ℝ),
    ModR hm hY hY' hne hne' π π' W W1 W' ε ra rz θ Γ S φ dv σ σ' tb →
    ∀ e : LocIso (UL L) Y Y', QFEcFrz.Inv W ε ra S φ dv σ tb e →
      QFEcFrz.Inv W' ε rz S φ dv σ' (QFEcFrz.ledgPass (P := P) π (lF P Y) tb)
        (passIsoN (⟨hm, hY, hY', e, hne, hne'⟩ : PCtx P P' Y Y') π π')

section Run
variable (T : TwoRun L)

/-- **FROZEN (round six): the leaves of a two-run in two-rate modulus form.** `OK`, the plan, `CstR`, the start
at `(Wa 0, ra 0)` and the canonical ledger with rates `QFEcR5.ledCR`, and per clock `j < N`: `ModR` of the
pass of clock `j` at `(Wa j, ra j) → (Wz j, rz j)` (with some `W1 θ Γ`) UNDER the conclusion of the engine
below `j` and the equality of the registers at `j`; `StepBase`; `AsgFin`. -/
def EngInMR (N : ℕ) (Wa Wz ra rz : ℕ → ℝ) (ε : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ QFEcR5.CstR N Wa Wz ra rz ∧
    QFEcFrz.Start T (Wa 0) ε (ra 0) S φ dv (pl.σ 0) (QFEcR5.ledCR T Wz rz ε φ) ∧
    (∀ j (hj : j < N),
      QFEcR5.EngOutR T j Wa Wz ra rz ε S φ dv pl (QFEcR5.ledCR T Wz rz ε φ) →
      (T.rB j).F = (T.rA j).F →
      ∃ W1 θ Γ : ℝ, ModR T.hm (ok.okA j hj) (ok.okB j hj) (ok.neA j hj) (ok.neB j hj)
        (T.πA j) (T.πB j) (Wa j) W1 (Wz j) ε (ra j) (rz j) θ Γ S φ dv (pl.σ j) (pl.σP j)
        (QFEcR5.ledAR T Wz rz ε φ j)) ∧
    ∀ j, j < N → QFEcFrz.StepBase T j ∧ QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)

end Run

/-- **TO PROVE (worker `QFEcMr`)**: the two-rate modulus leaves give the leaves with rates. -/
def EngInCHRofMRStmt : Prop :=
  ∀ {L : ℕ} (T : TwoRun L) (N : ℕ) (Wa Wz ra rz : ℕ → ℝ) (ε : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan),
    EngInMR T N Wa Wz ra rz ε S φ dv pl → QFEcR5.EngInCHR T N Wa Wz ra rz ε S φ dv pl

section Row
variable (ρ : QPFRow.FormalRow)

/-- **FROZEN (round six): the row-level leaves in two-rate modulus form** (candidate working leaves, decision
D-EC9): at every pair of `Pr`, constants below `Wt`, rates above `rt`, and a plan with `EngInMR` at the
all-frozen pair. -/
def EngLeavesMR (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz ra rz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt rt ε : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → (∀ j, j ≤ ρ.clock → Wa x y j ≤ Wt ∧ rt ≤ ra x y j) ∧
    (∀ j, j < ρ.clock → Wz x y j ≤ Wt ∧ rt ≤ rz x y j) ∧
    ∃ pl : SPlan, EngInMR (QFEcFrz.two ρ cn (fr x) x y) ρ.clock (Wa x y) (Wz x y) (ra x y) (rz x y) ε S φ
      (fun k => |x k - y k|) pl

end Row

/-- **TO PROVE (worker `QFEcMr`)**: the statement of record from the two-rate modulus leaves (through
`EngInCHRofMRStmt` and `QFEcHr.eng_of_leavesHR`). -/
def EngOfLeavesMRStmt : Prop :=
  ∀ (ρ : QPFRow.FormalRow) (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz ra rz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt rt ε : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ), 0 < ε → ε ≤ 1 → 0 ≤ rt →
    EngLeavesMR ρ cn Pr S fr Wa Wz ra rz Wt rt ε φ → QFEcFrz.Eng ρ cn Pr S fr Wt ε rt φ

/-- **TO PROVE (worker `QFEcMr`)**: the leaves of record of round four (`EngLeavesM`, one rate) are the
constant-rate case of the two-rate modulus leaves. -/
def EngLeavesMRofMStmt : Prop :=
  ∀ (ρ : QPFRow.FormalRow) (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ), 0 ≤ us →
    QFEcAuditR4.EngLeavesM ρ cn Pr S fr Wa Wz Wt ε us φ →
      EngLeavesMR ρ cn Pr S fr Wa Wz (fun _ _ _ => us) (fun _ _ _ => us) Wt us ε φ

/-! ## 3. The word clause from local shell columns at two rates -/

/-- **FROZEN (round six): the local shell clause at two rates.** Every accepted shell `x` has relative column
`cr c x` with `Γ^{p_x} cr c x ≤ A W ε^{(ra − κ) p_x}`: the input envelope at `ra`, amplified by the window
`ε^{−κ p_x}`, up to the constant `A` (which carries `c₀ / rq`, see the radius floor). -/
def ShLocR (P : Params) (Y : GState L) (A W Γ ε ra κ : ℝ) {ι : Type} (S : Finset ι)
    (cr : ι → AccN P Y.st (lF P Y) → ℝ) : Prop :=
  ∀ c ∈ S, ∀ x, Γ ^ tgN P Y.st (lF P Y) x * cr c x ≤
    A * W * ε ^ ((ra - κ) * (tgN P Y.st (lF P Y) x : ℝ))

/-- **TO PROVE (worker `QFEcSl`): the word clause `WSh` at the output rate from `ShLocR`**, flat profile, for
all three word kinds (ordinary words, `Q`-words, words of selected records), from `QFEcAuditR5.qWordRateU`
(one call per word: `ps` = the seed's grade, letters = the word's shells) and `QFEcWr.flr_flat`-type rewriting
of `QPS2.flr ε rz 0 (φ c a) G` at `φ c a ≤ 0`. -/
def WShOfLocRStmt : Prop :=
  ∀ {L : ℕ} (P : Params) (Y : GState L) (W θ A Γ ε ra rz κ B1 δ : ℝ) {ι : Type} (S : Finset ι)
    (φ : ι → Fin L → ℝ) (cr : ι → AccN P Y.st (lF P Y) → ℝ),
    0 < ε → ε ≤ 1 → 0 ≤ W → 0 ≤ Γ → Γ ≤ ε ^ B1 → 0 ≤ A → 0 ≤ rz →
    (∀ c x, 0 ≤ cr c x) → (∀ x, 1 ≤ tgN P Y.st (lF P Y) x) →
    rz + δ ≤ B1 → κ + δ ≤ ra - rz →
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) * A * ε ^ (δ * (n : ℝ)) ≤ θ) →
    (∀ c ∈ S, ∀ s, φ c s ≤ 0) →
    ShLocR P Y A W Γ ε ra κ S cr →
    ∀ c ∈ S, QFEcMod.WSh P Y Γ (θ * W) ε rz (φ c) (cr c)

/-! ## 4. Sizes of the second run from the first run and the invariant -/

/-- **TO PROVE (worker `QFEcSb`): the scalar core of the partner's sizes.** A nonnegative size `a` under the
base `Γ0 ≤ ε^r` at grade `G ≥ 1`, and a partner value `a' ≤ a + Σ_c u c dv c` with every column under the flat
envelope `W |w| ε^{r G}`: then `a' ≤ |w| ((1 + D) ε^r)^G` whenever `W Σ_c dv c ≤ D`. -/
def SzCoreStmt : Prop :=
  ∀ {κ : Type} (S : Finset κ) (u dv : κ → ℝ) (a a' w W ε r D Γ0 : ℝ) (G : ℕ),
    0 < ε → ε ≤ 1 → 0 ≤ r → 0 ≤ W → 0 ≤ Γ0 → Γ0 ≤ ε ^ r → 1 ≤ G →
    (∀ c ∈ S, 0 ≤ dv c) → W * ∑ c ∈ S, dv c ≤ D →
    (∀ c ∈ S, 0 ≤ u c ∧ u c ≤ W * |w| * ε ^ (r * (G : ℝ))) →
    a ≤ |w| * Γ0 ^ G → a' ≤ a + ∑ c ∈ S, u c * dv c →
    a' ≤ |w| * ((1 + D) * ε ^ r) ^ G

/-- **TO PROVE (worker `QFEcSb`): the partner's ordinary and pending records** from the sizes of the first
state (base `Γ0`, grades `≥ 1`) and the invariant's body at rate `r` (flat profile `φ ≤ 0`), at the base
`(1 + D) ε^r`. These are the fields `PassMod.ordN` / `pendN` with `Sz.No`, `Sz.Np` the partner's norms and
`ModAt.szO` / `szP` at `Γ := (1 + D) ε^r`. -/
def SzBStmt : Prop :=
  ∀ {L : ℕ} {Y Y' : GState L} (e : LocIso (UL L) Y Y') {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (σ : Sec) (tb : κ → Y.st.aIdx → ℝ) (ua : κ → Y.st.aIdx → ℝ)
    (uo : κ → Y.st.ord.idx → ℝ) (up : κ → PSub (UL L) Y → ℝ) (W ε r D Γ0 : ℝ),
    0 < ε → ε ≤ 1 → 0 ≤ r → 0 ≤ W → 0 ≤ Γ0 → Γ0 ≤ ε ^ r →
    (∀ c ∈ S, 0 ≤ dv c) → W * ∑ c ∈ S, dv c ≤ D → (∀ c ∈ S, ∀ s, φ c s ≤ 0) →
    QFEcPassW.InvB W ε r S φ dv σ tb e ua uo up →
    (∀ i, ‖(Y.st.ord.entry i).op‖ ≤ |(Y.st.ord.entry i).weight| * Γ0 ^ (Y.st.ord.entry i).grade) →
    (∀ q, ‖(Y.st.pend.entry q).op‖ ≤ |(Y.st.pend.entry q).weight| * Γ0 ^ (Y.st.pend.entry q).grade) →
    (∀ i, 1 ≤ (Y.st.ord.entry i).grade) → (∀ q, 1 ≤ (Y.st.pend.entry q).grade) →
    (∀ i, ‖(Y'.st.ord.entry (eoU e i)).op‖ ≤
      |(Y.st.ord.entry i).weight| * ((1 + D) * ε ^ r) ^ (Y.st.ord.entry i).grade) ∧
    (∀ q : PSub (UL L) Y, ‖(Y'.st.pend.entry (e.ep q).1).op‖ ≤
      |(Y.st.pend.entry q.1).weight| * ((1 + D) * ε ^ r) ^ (Y.st.pend.entry q.1).grade)

/-! ## 5. Sizes of the first run: the word algebra of the completed pass -/

/-- **TO PROVE (worker `QFEcJw`): the words of the completed pass are under their majorants**, given the sizes
of their seeds (ordinary records and pending records at the base `Γ`), the contraction of the split
(`‖π.gd i‖ ≤ ‖op_i‖`, `QFEcSplit.norm_splitT_le` for `compPrimT`), and the capped shells under their majorants
(`QFEcSz.maj_of_cap` at non-crowded records). Ordinary words `oOpN (.inr v)` and `Q`-words
`pOpN (.inl (.inr (.inr w)))`. -/
def J6WordStmt : Prop :=
  ∀ {L : ℕ} (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (Γ : ℝ), 0 ≤ Γ →
    (∀ i, ‖(Y.st.ord.entry i).op‖ ≤ |(Y.st.ord.entry i).weight| * Γ ^ (Y.st.ord.entry i).grade) →
    (∀ q, ‖(Y.st.pend.entry q).op‖ ≤ |(Y.st.pend.entry q).weight| * Γ ^ (Y.st.pend.entry q).grade) →
    (∀ i, ‖π.gd i‖ ≤ ‖(Y.st.ord.entry i).op‖) →
    (∀ x : AccN P Y.st (lF P Y), ‖I1WPass.Ahat P Y.st π x.1.1 x.1.2‖ ≤
      |twN P Y.st (lF P Y) x| * Γ ^ tgN P Y.st (lF P Y) x) →
    (∀ v : OWordN P Y.st (lF P Y),
      ‖oOpN P Y.st (lF P Y) π (.inr v)‖ ≤
        |oWeightN P Y.st (lF P Y) (.inr v)| * Γ ^ oGradeN P Y.st (lF P Y) (.inr v)) ∧
    (∀ w : QWordN P Y.st (lF P Y),
      ‖pOpN P Y.st (lF P Y) π (.inl (.inr (.inr w)))‖ ≤
        |pWeightN P Y.st (lF P Y) (.inl (.inr (.inr w)))| *
          Γ ^ pGradeN P Y.st (lF P Y) (.inl (.inr (.inr w))))

/-! ## 6. The radius floor (definition, truth check) and the scalar gate move -/

/-- **The radius floor of a two-run up to clock `N`**: every window radius `rq` read by a record of either run
at a clock `≤ N` is at least `ρmin` (the window of a record is `rq · ε^{κ p}`, `PX.Weak.win`). -/
def RqFloor (T : TwoRun L) (N : ℕ) (ρmin : ℝ) : Prop :=
  ∀ j, j ≤ N →
    (∀ i : (T.rA j).Y.st.ord.idx, ρmin ≤
      T.W.P.rq L (T.rA j).Y.st.part ((T.rA j).Y.st.ord.entry i).book (T.rA j).Y.st.k) ∧
    (∀ i : (T.rB j).Y.st.ord.idx, ρmin ≤
      T.W'.P.rq L (T.rB j).Y.st.part ((T.rB j).Y.st.ord.entry i).book (T.rB j).Y.st.k)

/-- **TO PROVE (worker `QFEcGl`): the move of the gate sum** `𝖲 = Σ_y Σ_{a ≠ a'} f_p((λ_a − λ_{a'})/g)` when
every eigenvalue moves by at most `η` and the scale moves from `g` to `g'` (both `> 0`): per term at most
`2p (2η + |g' − g|) / min(g, g')` (from `|f_p'| ≤ 2p` and `|x f_p'(x)| ≤ 2p`, `I1GateDer`), times the number of
terms `|ι| · |d|²`. -/
def GateMoveStmt : Prop :=
  ∀ {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d] (p : ℕ) (lam lam' : ι → d → ℝ) (g g' η : ℝ),
    1 ≤ p → 0 < g → 0 < g' → (∀ y a, |lam' y a - lam y a| ≤ η) →
    |I1Gate.gateSum p g' lam' - I1Gate.gateSum p g lam| ≤
      (Fintype.card ι : ℝ) * (Fintype.card d : ℝ) ^ 2 * (2 * p * (2 * η + |g' - g|) / min g g')

end QFEcR6
