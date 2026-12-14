import imbrie.QFEcR5
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvNF
import imbrie.QUNvRun
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QRD8Route
import imbrie.QFEcFrzChk
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowRad
import imbrie.QFEgNeed

/-! # QFEcHr · round five, track `engcore`, task `ec5-hr`: the engine with clock-indexed rates

New file; no existing file edited. Proves the three statements of `QFEcR5` named there:
`QFEcR5.EngineHRStmt L` (`engineHR`), `QFEcR5.EngOfLeavesHRStmt` (`eng_of_leavesHR`),
`QFEcR5.EngLeavesHRofMStmt` (`engLeavesHR_of_M`), the two monotonicity lemmas they need
(`ledgNext_rate_mono`, `ledAR_le`) and the two consumer checks (`sampHP_of_leavesHR`, `frozenGR_of_leavesHR`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFEcHr

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1RLDefs I1OpStep QUNear QUNv QPRun QPT1Price QPRLK QUO2aRun
  QRS4C

variable {L : ℕ}

/-! ## 1. The engine with clock-indexed rates -/

/-- **The engine with clock-indexed constants and rates** (`QFEcR5.EngineHRStmt L`): the induction of
`QFEcAuditR4.engineH`; the step is `QFEcFrz.step` at `(Wz j, rz j)`, then `QFEcR5.inv_rate_mono` to
`(Wa (j+1), ra (j+1))`. -/
theorem engineHR (L : ℕ) : QFEcR5.EngineHRStmt L := by
  intro T N Wa Wz ra rz ε hε0 hε1 κ S φ dv pl Λ hin
  obtain ⟨ok, har, hC, ⟨e0, h0⟩, hp, hf⟩ := hin
  have hε : 0 ≤ ε := hε0.le
  have hrun : ∀ j, j ≤ N →
      QFEcR5.EngOutR T j Wa Wz ra rz ε S φ dv pl Λ ∧ (T.rB j).F = (T.rA j).F := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl⟩
      have hi0 : i = 0 := Nat.le_zero.1 hi
      subst hi0
      exact ⟨e0, h0⟩
    | succ j ih =>
      intro hjN
      have hj : j < N := Nat.lt_of_succ_le hjN
      obtain ⟨hout, hF⟩ := ih hj.le
      obtain ⟨e, he⟩ := hout.1 j le_rfl
      have hpass := hp j hj hout hF e he
      have hk : (T.rB j).Y.st.k = (T.rA j).Y.st.k := e.k_eq
      have hR : cc (commitBs (cfg T.W'.par (T.rB j).Y.st.k) (T.rB j).F (T.bs j)) = T.reg j := by
        rw [T.hpar, hk, hF]
      have hfj := hf j hj
      obtain ⟨g1, g2, g3⟩ := har j hj
      have hcj := hC j hj
      have h2 : ∀ tb : Fin (T.bs j).length → unitaryGroup (Config L) ℂ, tb = T.tA j →
          QFEcFrz.Inv (Wz j) ε (rz j) S φ dv (pl.σ (j + 1)) (Λ.a (j + 1))
            (stepIsoU T.hm (passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)) (ok.nePA j hj)
              (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) tb (T.cnj j)) := by
        rintro _ rfl
        exact QFEcFrz.step T.hm _ (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.cnj j)
          (Wz j) ε (rz j) hcj.1 hε hε1 hcj.2.2.2.2 S φ dv (pl.σP j) (pl.σ (j + 1)) (Λ.z j) (Λ.a (j + 1))
          hfj.base.herm hfj.base.herm' hfj.carry hfj.budget g1 g2 g3 hpass
      have key : ∀ RB : PP.Reg, RB = T.reg j →
          ∃ e' : LocIso (UL L) (T.rA (j + 1)).Y
            (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) RB (T.bs j) (T.tB j)) (T.cnj j)),
            QFEcFrz.Inv (Wz j) ε (rz j) S φ dv (pl.σ (j + 1)) (Λ.a (j + 1)) e' := by
        rintro _ rfl
        exact ⟨_, h2 _ hfj.base.rot⟩
      obtain ⟨e', he'⟩ := key _ hR
      have hnext : ∃ e2 : LocIso (UL L) (T.rA (j + 1)).Y (T.rB (j + 1)).Y,
          QFEcFrz.Inv (Wa (j + 1)) ε (ra (j + 1)) S φ dv (pl.σ (j + 1)) (Λ.a (j + 1)) e2 ∧
            (T.rB (j + 1)).F = (T.rA (j + 1)).F :=
        ⟨e', QFEcR5.inv_rate_mono hcj.2.1 hε0 hε1 hcj.2.2.2.1 (fun _ _ _ _ => le_rfl) he', hR⟩
      obtain ⟨e2, he2, hF2⟩ := hnext
      have hafter : ∃ e1 : LocIso (UL L) (T.zA j) (T.zB j),
          QFEcFrz.Inv (Wz j) ε (rz j) S φ dv (pl.σP j) (Λ.z j) e1 :=
        ⟨passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j), hpass⟩
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hF2⟩
      · rcases Nat.lt_or_ge i (j + 1) with h | h
        · exact hout.1 i (Nat.lt_succ_iff.1 h)
        · have hij : i = j + 1 := le_antisymm hi h
          subst hij
          exact ⟨e2, he2⟩
      · rcases Nat.lt_or_ge i j with h | h
        · exact hout.2 i h
        · have hij : i = j := le_antisymm (Nat.lt_succ_iff.1 hi) h
          subst hij
          exact hafter
  exact (hrun N le_rfl).1

/-! ## 2. Monotonicity of the canonical ledger in the constants and the rates -/

/-- The ledger after a step is monotone in the constant, antitone in the rate, entrywise monotone in the
input ledger. -/
theorem ledgNext_rate_mono (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    {W W' ε r r' : ℝ} (hW : 0 ≤ W) (hWW : W ≤ W') (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : r' ≤ r)
    {κ : Type} (φ : κ → Fin L → ℝ)
    (Sq : (QUO2aRun.stepDataT P Z R' bs tr).tIdx → Finset Z.st.pend.idx)
    {tb tb' : κ → Z.st.aIdx → ℝ} (h : ∀ c j, tb c j ≤ tb' c j) (c : κ)
    (x : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs tr) cn).st.aIdx) :
    QFEcFrz.ledgNext P Z R' bs tr cn W ε r φ Sq tb c x ≤
      QFEcFrz.ledgNext P Z R' bs tr cn W' ε r' φ Sq tb' c x := by
  rcases x with i | τ
  · exact h c i.1
  · show (∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
          QFEcFrz.aBd W ε r φ Z tb c j +
        ∑ q ∈ Sq τ, QPS2.env W ε r (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor)) ≤
      (∑ j ∈ Finset.univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs tr).asgA j = some τ),
          QFEcFrz.aBd W' ε r' φ Z tb' c j +
        ∑ q ∈ Sq τ, QPS2.env W' ε r' (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade 0
          (φ c (Z.st.pend.entry q).anchor))
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun q _ => ?_)
    · exact QFEcR5.aBd_rate_mono hW hWW hε hε1 hr φ Z (fun _ => h c j)
    · exact QFEcR5.env_rate_mono hW hWW hε hε1 hr _ _ _ _

/-- **The canonical ledger with clock-indexed constants and rates is below the frozen canonical ledger at
`(Wt, rt)`**, as long as the clocks below `j` have `0 ≤ Wz i ≤ Wt` and `rt ≤ rz i`. -/
theorem ledAR_le (T : QUNv.TwoRun L) {κ : Type} (Wz rz : ℕ → ℝ) (Wt rt ε : ℝ) (φ : κ → Fin L → ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ j, (∀ i, i < j → 0 ≤ Wz i ∧ Wz i ≤ Wt ∧ rt ≤ rz i) → ∀ (c : κ) (x : (T.rA j).Y.st.aIdx),
      QFEcR5.ledAR T Wz rz ε φ j c x ≤ QFEcFrz.ledA T Wt ε rt φ j c x := by
  intro j
  induction j with
  | zero => intro _ c x; exact le_rfl
  | succ j ih =>
    intro hW c x
    have hj := hW j (Nat.lt_succ_self j)
    exact ledgNext_rate_mono T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) hj.1 hj.2.1 hε hε1
      hj.2.2 φ _
      (fun c' y => QFEcLedMono.ledgPass_mono (P := T.W.P) (T.πA j)
        (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
        (fun c'' z => ih (fun i hi => hW i (Nat.lt_succ_of_lt hi)) c'' z) c' y) c x

/-! ## 3. The statement of record from the leaves with rates -/

section Row
variable {ρ : QPFRow.FormalRow}

/-- **`QFEcR5.EngOfLeavesHRStmt`: the frozen statement of record from the leaves with clock-indexed rates.** -/
theorem eng_of_leavesHR : QFEcR5.EngOfLeavesHRStmt := by
  intro ρ cn Pr S fr Wa Wz ra rz Wt rt ε φ hε0 hε1 hrt h x y hxy
  obtain ⟨hWa, hWz, pl, hpl⟩ := h x y hxy
  obtain ⟨ok, har, hC, hst, hp, hf⟩ := hpl
  have hout := engineHR ρ.L (QFEcFrz.two ρ cn (fr x) x y) ρ.clock (Wa x y) (Wz x y) (ra x y) (rz x y) ε
    hε0 hε1 S φ (fun k => |x k - y k|) pl (QFEcR5.ledCR (QFEcFrz.two ρ cn (fr x) x y) (Wz x y) (rz x y) ε φ)
    ⟨ok, har, hC, hst, hp, fun j hj =>
      QFEcR5.stepFacts_ledCR _ (Wz x y) (rz x y) ε S φ j (hf j hj).1 (hf j hj).2⟩
  have hbd : ∀ j, j ≤ ρ.clock → ∀ i, i < j → 0 ≤ Wz x y i ∧ Wz x y i ≤ Wt ∧ rt ≤ rz x y i :=
    fun j hj i hi =>
      ⟨(hC i (lt_of_lt_of_le hi hj)).1, (hWz i (lt_of_lt_of_le hi hj)).1,
        (hWz i (lt_of_lt_of_le hi hj)).2⟩
  refine ⟨pl, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he⟩ := hout.1 j hj
    exact ⟨e, QFEcR5.inv_rate_mono (hWa j hj).1 hε0 hε1 (hWa j hj).2
      (fun c _ i _ => ledAR_le _ (Wz x y) (rz x y) Wt rt ε φ hε0 hε1 j (hbd j hj) c i) he⟩
  · obtain ⟨e, he⟩ := hout.2 j hj
    refine ⟨e, QFEcR5.inv_rate_mono (hWz j hj).1 hε0 hε1 (hWz j hj).2 (fun c _ i _ => ?_) he⟩
    rcases i with i | i
    · exact ledAR_le _ (Wz x y) (rz x y) Wt rt ε φ hε0 hε1 j (hbd j hj.le) c i
    · exact le_rfl

end Row

/-! ## 4. Constant rates: the leaves of record of round four -/

/-- At a constant rate the ledger with rates is the ledger of round four. -/
theorem ledCR_const (T : QUNv.TwoRun L) {κ : Type} (Wz : ℕ → ℝ) (ε us : ℝ) (φ : κ → Fin L → ℝ) :
    QFEcR5.ledCR T Wz (fun _ => us) ε φ = QFEcPassW.ledCW T Wz ε us φ := by
  have h' : QFEcR5.ledAR T Wz (fun _ => us) ε φ = QFEcPassW.ledAW T Wz ε us φ :=
    funext (QFEcR5.ledAR_const T Wz ε us φ)
  unfold QFEcR5.ledCR QFEcPassW.ledCW
  rw [h']

/-- The leaves with the pass leaf with history at constant rates are the leaves with rates. -/
theorem engInCHR_const {T : QUNv.TwoRun L} {N : ℕ} {Wa Wz : ℕ → ℝ} {ε us : ℝ} {κ : Type}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {pl : SPlan} (hus : 0 ≤ us)
    (h : QFEcAuditR4.EngInCH T N Wa Wz ε us S φ dv pl) :
    QFEcR5.EngInCHR T N Wa Wz (fun _ => us) (fun _ => us) ε S φ dv pl := by
  obtain ⟨ok, har, hWs, hst, hp, hf⟩ := h
  rw [QFEcR5.EngInCHR, ledCR_const]
  refine ⟨ok, har, fun j hj => ⟨(hWs j hj).1, (hWs j hj).2, le_rfl, le_rfl, hus⟩, hst, ?_, hf⟩
  intro j hj hout hF e1 he1
  exact hp j hj hout hF e1 he1

/-- **`QFEcR5.EngLeavesHRofMStmt`: the leaves of record of round four are the constant-rate case.** -/
theorem engLeavesHR_of_M : QFEcR5.EngLeavesHRofMStmt := by
  intro ρ cn Pr S fr Wa Wz Wt ε us φ hus h x y hxy
  obtain ⟨hWa, hWz, pl, hpl⟩ := h x y hxy
  exact ⟨fun j hj => ⟨hWa j hj, le_rfl⟩, fun j hj => ⟨hWz j hj, le_rfl⟩, pl,
    engInCHR_const hus (QFEcAuditR4.engInCH_of_M hpl)⟩

/-! ## 5. Consumer checks -/

section TyI
open QRD8 ImbrieModel.SLPolar QFEcFrzChk

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **Type I's consumer check from the leaves with clock-indexed rates**: `SampHP` from
`QFEcR5.EngLeavesHR` at the Type I row (common rate `rt`), and W3's interface `HPSecEnv`. -/
theorem sampHP_of_leavesHR (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    {W ε rt Ct : ℝ} {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hε0 : 0 < ε) (hrt : 0 ≤ rt)
    (Wa Wz ra rz : (coords e → ℝ) → (coords e → ℝ) → ℕ → ℝ)
    (heng : QFEcR5.EngLeavesHR (QPFRow.rowI F par' γ L e n r) cn
      (fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) Wa Wz ra rz W rt ε φ)
    (hsec : HPSecEnv F par' γ L e r.1 T D S Rx cn m W ε rt Ct φ βF) :
    SampHP F par' γ L e r.1 T D S Rx cn m βF :=
  sampHP_of_eng n r T D S Rx cn m βF hW hε (eng_of_leavesHR (QPFRow.rowI F par' γ L e n r) cn _ S _ Wa Wz ra rz W rt ε φ hε0 hε1 hrt heng)
    hsec

end TyI

section Geo
open QPFRow QPFRowRad QFEgNeed QFEcFrzChk

variable {ρ : FormalRow}

/-- **Geo's consumer check (W6) from the leaves with clock-indexed rates**: `FrozenGR` at the share
`βL + βS` from (SEP-all), `QFEcR5.EngLeavesHR` (common rate `rt`) and the read interface at the canonical
ledger. -/
theorem frozenGR_of_leavesHR {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε rtt : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hε0 : 0 < ε) (hrt : 0 ≤ rtt)
    (Wa Wz ra rz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ)
    (heng : QFEcR5.EngLeavesHR ρ rt.cn Pr S (baseFr rt) Wa Wz ra rz Wc rtt ε φ)
    (hread : LeadSecL rt Pr lead S Wc ε rtt φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) Wc ε rtt φ) βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) :=
  frozenGR_of_eng hsep (eng_of_leavesHR ρ rt.cn Pr S (baseFr rt) Wa Wz ra rz Wc rtt ε φ hε0 hε1 hrt heng) hread

end Geo

end QFEcHr
