import imbrie.QPBXEncGOps
import imbrie.QPBXEncGRec
import imbrie.QPBXEncFBits
import imbrie.QPBXEncFNest
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncG
import imbrie.QPBXEncFRun
import imbrie.QPBXEncF

/-! # QPBXEncGRun · rule 2: BITS (term side), the run statements and the port-count reduction

Round of 2026-12-08; log `QP_ENCG_log.md`. No existing file is edited.

* **BITS-CF2 (proved, old functional)** `bitsCF2`: the numeric bits of `toTermF2` are at most
  `2 · QPBXEncF.bitsF U τ q + opsB` (the rule-1 bound holds for every guide, and the rule-2 code is
  the rule-1 code along `rstG`). So `QPBXEncF.BitsRunFStmt` (BITS-RUN-F, open) serves both codes.
  Caveat (log): `bitsF` prices the `conj` ports by the runs meeting the GLOBAL `U`, which is
  quadratic-prone like `portF`; a sharper rule-2 bits functional is not written.
* **Frozen run statements for rule 2**: `PortRunStmt2` (PORT-RUN-2), `ConjSum2Stmt` (the `conj`
  count), `CpLiveStmt` (the bridge `cpF2 ≤ 2 · liveRunCnt + Ka n`, open), `LabRunStmtF2`,
  `EncMassR2Stmt` (L1 for `labF2`).
* **Reductions (proved)**: `portRun2_of_cp` (`Kp ≥ Ko/4 + Kc`), `conjSum2_of_live`
  (`Kc = 2 Kr + Ka`), `conjSum2_of_liveMassR` (`Kc = 2 Kl + Ka`), `labRunF2_of_splitR0` (at `F3`,
  escape mass `0`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
open QPBXTC CLEx QPBXEncG QPBXEncGOps QPBXEncGRec
open QPBXEncF hiding bitsF

namespace QPBXEncGRun

/-! ## 1. BITS-CF2 (old functional) -/

/-- **BITS-CF2** (frozen form, with the rule-1 guide-free functional `QPBXEncF.bitsF`). -/
def BitsCF2Stmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L),
      ((QPT2Code.compile (toTermF2 plusAt val keep q piv τ).flow).map QPT2Code.fbits).sum ≤
        2 * QPBXEncF.bitsF (usubF τ) τ q + QPBXFlow.opsB τ

/-- **BITS-CF2 (proved).** -/
theorem bitsCF2 : BitsCF2Stmt := by
  intro L plusAt val keep q piv τ
  rw [toTermF2_eq_G]
  set g := rstG (usubF τ) τ (gOpt2 plusAt val keep q τ)
  have h := QPBXFlowBits.bitsF_node_word 0 ((QPBXEncF.flF plusAt val keep (usubF τ) g τ [] q
      fun _ => false).1 ++
      QPBXLab.revL (QPBXEncF.flF plusAt val keep (usubF τ) g τ [] q fun _ => false).2.1) []
  have h' : ((QPT2Code.compile (QPBXEncFRec.toTermG plusAt val keep q piv τ g).flow).map
        QPT2Code.fbits).sum =
      QPBXFlowBits.bitsL (QPBXEncF.flF plusAt val keep (usubF τ) g τ [] q fun _ => false).1 +
        QPBXFlowBits.bitsL (QPBXEncF.flF plusAt val keep (usubF τ) g τ [] q fun _ => false).2.1 := by
    have : ((QPT2Code.compile (QPBXEncFRec.toTermG plusAt val keep q piv τ g).flow).map
          QPT2Code.fbits).sum =
        QPBXFlowBits.bitsF (.node 0 .word ((QPBXEncF.flF plusAt val keep (usubF τ) g τ [] q
            fun _ => false).1 ++ QPBXLab.revL (QPBXEncF.flF plusAt val keep (usubF τ) g τ [] q
              fun _ => false).2.1) []) := rfl
    rw [this, h, QPBXFlowBits.bitsL_append, QPBXLabCO.bitsL_revL]
    simp [QPBXFlowBits.rbits, nbits]
  rw [h']
  exact QPBXEncFBits.bits_flF plusAt val keep (usubF τ) g τ [] q _

/-! ## 2. Frozen run statements for rule 2 -/

section Frozen
variable {F : RuleFam} {γ : ℝ}

/-- **PORT-RUN-2** (the run half of OPS-CF2): the extra ports per pass of rule 2 are `≤ K_p n`. -/
def PortRunStmt2 (Y : YRuleC F γ) (Kp : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF2 Y) L ω j i t, (portF2 (toL τ) : ℝ) ≤ Kp * grade F γ ω L j i

/-- **CONJ-SUM-2** (open): the rule-2 `conj` ports of every surviving term are `≤ K_c n`. -/
def ConjSum2Stmt (Y : YRuleC F γ) (Kc : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF2 Y) L ω j i t, (cpF2 (toL τ) : ℝ) ≤ Kc * grade F γ ω L j i

/-- **The bridge to the run count** (open; the term/run link of rule 2): the rule-2 `conj` ports
of a surviving term are at most twice the live run count of the root shell, plus `K_a` per grade
unit for what `liveRunCnt` does not see (`conj` nodes above fresh or terminal shells, runs of
`ndS Tall_t` that are finer than the runs of `newCells t`; see the log, §Rung 3). -/
def CpLiveStmt (Y : YRuleC F γ) (Ka : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF2 Y) L ω j i t,
        (cpF2 (toL τ) : ℝ) ≤
          2 * (QPBXEncFNest.liveRunCnt (Y.cut L ω j i t) (QPBXEncF.newCells F γ ω L) true (j + 1)
            (texShellAtC F γ ω L j i t) : ℝ) + Ka * grade F γ ω L j i

/-- **LAB-RUN-F2**: `labF2 (toL τ) ≤ K_w n`. -/
def LabRunStmtF2 (Y : YRuleC F γ) (Kw : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF2 Y) L ω j i t,
        (labF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤ Kw * grade F γ ω L j i

/-- **L1 for rule 2** (open): `QPBXEncFChk.EncMassRStmt` with `labF2` in place of `labF`. Since
`labF ≤ labF2` (`QPBXEncG.labF_le_labF2`) it implies `EncMassRStmt`, not conversely. -/
def EncMassR2Stmt (Y : YRuleC F γ) (Ce Cb : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpF2 Y) L ω j i t,
        (labF2 (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => Y.keep L ω j i t τ σ)
          (CD.lo (key F γ ω L j i) + 1) (toL τ) : ℝ) ≤
          Ce * ((QPBXEncF.termMassF (Y.cut L ω j i t) true (texShellAtC F γ ω L j i t) : ℝ) +
            (QPBXEncFChk.liveMassR (Y.cut L ω j i t) (QPBXEncF.newCells F γ ω L) true (j + 1)
              (texShellAtC F γ ω L j i t) : ℝ) +
            (QPBXEncFChk.escMassF (Y.cut L ω j i t) ∅ true (texShellAtC F γ ω L j i t) : ℝ) +
            (QPBXEncF.seedF (usubF (toL τ)) (toL τ) : ℝ)) +
          Cb * ((QPBXEncF.facF (toL τ) : ℝ) + 1)

/-- `EncMassR2Stmt` implies the rule-1 `EncMassRStmt` (rule 2's window minimum is larger). -/
theorem encMassR_of_R2 {Y : YRuleC F γ} {Ce Cb : ℝ} (h : EncMassR2Stmt Y Ce Cb) :
    QPBXEncFChk.EncMassRStmt Y Ce Cb := by
  intro L ω j i t hf τ hτ
  have hτ2 : τ ∈ ltsC (toLExpF2 Y) L ω j i t := by
    rw [ltsC_F2, ← QPBXEncF.ltsC_F]; exact hτ
  refine le_trans ?_ (h L ω j i t hf τ hτ2)
  exact_mod_cast labF_le_labF2 _ _ _ _ _

end Frozen

/-! ## 3. Reductions -/

section Red
variable {F : RuleFam} {γ : ℝ}

theorem mem_ltsC {Y : YRuleC F γ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpF2 Y) L ω j i t) :
    τ ∈ ltsC (toLExpC Y) L ω j i t := by
  rwa [ltsC_F2] at hτ

theorem mem_ltsF {Y : YRuleC F γ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpF2 Y) L ω j i t) :
    τ ∈ ltsC (toLExpF Y) L ω j i t := by
  rw [QPBXEncF.ltsC_F]; exact mem_ltsC hτ

/-- **PORT-RUN-2 from OPS-RUN and CONJ-SUM-2**: every `Kp ≥ Ko/4 + Kc`. -/
theorem portRun2_of_cp {Y : YRuleC F γ} {Ko Kc Kp : ℝ} (hO : OpsRunStmtC Y Ko)
    (hC : ConjSum2Stmt Y Kc) (hK : Ko / 4 + Kc ≤ Kp) : PortRunStmt2 Y Kp := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h1 := portF2_le_cpF2 (toL τ)
  have h1' : (4 * portF2 (toL τ) : ℝ) ≤
      ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) + 4 * (cpF2 (toL τ) : ℝ) := by
    push_cast; exact_mod_cast (by omega : 4 * portF2 (toL τ) ≤
      4 + QPBXFlow.opsB (toL τ) + 4 * cpF2 (toL τ))
  have h2 := hO L ω j i t hf τ (mem_ltsC hτ)
  have h3 := hC L ω j i t hf τ hτ
  have h4 : (Ko / 4 + Kc) * grade F γ ω L j i ≤ Kp * grade F γ ω L j i :=
    mul_le_mul_of_nonneg_right hK hn
  push_cast at h1' h2
  nlinarith

/-- **CONJ-SUM-2 from the bridge and the live run count**: `Kc = 2 Kr + Ka`. -/
theorem conjSum2_of_live {Y : YRuleC F γ} {Ka Kr : ℝ} (hB : CpLiveStmt Y Ka)
    (hR : QPBXEncFNest.LiveRunCntStmt Y Kr) : ConjSum2Stmt Y (2 * Kr + Ka) := by
  intro L ω j i t hf τ hτ
  have h1 := hB L ω j i t hf τ hτ
  have h2 := hR L ω j i t hf
  nlinarith

/-- **CONJ-SUM-2 from the bridge and LIVE-MASS-R**: `Kc = 2 Kl + Ka`
(`QPBXEncFNest.liveRunCnt_of_liveMassR`). -/
theorem conjSum2_of_liveMassR {Y : YRuleC F γ} {Ka Kl : ℝ} (hB : CpLiveStmt Y Ka)
    (hL : QPBXEncFChk.LiveMassRStmt Y Kl) : ConjSum2Stmt Y (2 * Kl + Ka) :=
  conjSum2_of_live hB (QPBXEncFNest.liveRunCnt_of_liveMassR hL)

/-- **LAB-RUN-F2 from its split** (L1 for rule 2, TERM-MASS-F, LIVE-MASS-R, ESC-MASS, SEED-MASS-F,
OPS-RUN): every `Kw ≥ Ce (Kt + Kl + Ke + Ks) + Cb Ko`. -/
theorem labRunF2_of_splitR {Y : YRuleC F γ} {Ce Cb Kt Kl Ke Ks Ko Kw : ℝ} (hCe : 0 ≤ Ce)
    (hCb : 0 ≤ Cb) (hE : EncMassR2Stmt Y Ce Cb) (hT : QPBXEncF.TermMassFStmt Y Kt)
    (hL : QPBXEncFChk.LiveMassRStmt Y Kl) (hX : QPBXEncFChk.EscMassFStmt Y Ke)
    (hS : QPBXEncF.SeedMassFStmt Y Ks) (hO : OpsRunStmtC Y Ko)
    (hKw : Ce * (Kt + Kl + Ke + Ks) + Cb * Ko ≤ Kw) : LabRunStmtF2 Y Kw := by
  intro L ω j i t hf τ hτ
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have h1 := hE L ω j i t hf τ hτ
  have h2 := hT L ω j i t hf
  have h3 := hL L ω j i t hf
  have h3' := hX L ω j i t hf
  have h4 := hS L ω j i t hf τ (mem_ltsF hτ)
  have h5 := hO L ω j i t hf τ (mem_ltsC hτ)
  have hfo := QPBXEncF.facF_le_opsB (toL τ)
  have hfo' : (QPBXEncF.facF (toL τ) : ℝ) + 1 ≤ ((4 + QPBXFlow.opsB (toL τ) : ℕ) : ℝ) := by
    push_cast
    have : (16 * QPBXEncF.facF (toL τ) : ℝ) ≤ QPBXFlow.opsB (toL τ) := by exact_mod_cast hfo
    have : (0 : ℝ) ≤ QPBXEncF.facF (toL τ) := Nat.cast_nonneg _
    linarith
  have hc : (QPBXEncF.facF (toL τ) : ℝ) + 1 ≤ Ko * grade F γ ω L j i := le_trans hfo' h5
  calc _ ≤ _ := h1
    _ ≤ Ce * ((Kt + Kl + Ke + Ks) * grade F γ ω L j i) + Cb * (Ko * grade F γ ω L j i) := by
        gcongr
        linarith
    _ = (Ce * (Kt + Kl + Ke + Ks) + Cb * Ko) * grade F γ ω L j i := by ring
    _ ≤ Kw * grade F γ ω L j i := mul_le_mul_of_nonneg_right hKw hn

end Red

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- **LAB-RUN-F2 at `F3` without the escape term** (`QPBXEncFNest.escMass_F3`). -/
theorem labRunF2_of_splitR0 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    {Y : YRuleC (QXFinal3.F3 P q) γ} {Ce Cb Kt Kl Ks Ko Kw : ℝ} (hCe : 0 ≤ Ce) (hCb : 0 ≤ Cb)
    (hE : EncMassR2Stmt Y Ce Cb) (hT : QPBXEncF.TermMassFStmt Y Kt)
    (hL : QPBXEncFChk.LiveMassRStmt Y Kl) (hS : QPBXEncF.SeedMassFStmt Y Ks)
    (hO : OpsRunStmtC Y Ko) (hKw : Ce * (Kt + Kl + Ks) + Cb * Ko ≤ Kw) : LabRunStmtF2 Y Kw :=
  labRunF2_of_splitR hCe hCb hE hT hL (QPBXEncFNest.escMass_F3 hγ Y) hS hO (by simpa using hKw)

/-- **PORT-RUN-2 at `YRuleF3CO`** from TREE-LINK's two open inputs (`opsRun_F3O_K`, `Ko = 151`)
and CONJ-SUM-2: every `Kp ≥ 151/4 + Kc`. -/
theorem portRun2_F3O_of_cp (γ : ℝ) (hγ : (QXFinal3.F3 P q).InRange γ)
    (hS : QPBXTCLink.SpineStmt (QXFinal3.F3 P q) γ)
    (hC : QPBXTCLink.CoincStmt (QXFinal3.F3 P q) γ (2 / 3)) {Kc Kp : ℝ}
    (hCS : ConjSum2Stmt (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kc) (hK : 151 / 4 + Kc ≤ Kp) :
    PortRunStmt2 (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kp :=
  portRun2_of_cp (QPBXRun.opsRun_F3O_K γ hγ hS hC le_rfl) hCS hK

end F3

end QPBXEncGRun
