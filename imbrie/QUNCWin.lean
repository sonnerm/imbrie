import imbrie.QPBXTCSel
import imbrie.QPBXTCFiber
import imbrie.QUFinAudTC
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXWO
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule

/-! # QUNCWin · the Type II run facts `win`, `bud` of the no-cap route, at every rule over `CLEx`

Round of 2026-12-07 20:00, item 4, worker QUNC. Log: `QU_NC_log.md`.

`QUFinAudTC.noCap_of_frozen` (any rule `Y` over `CLEx`) excludes a capped shell from STRUCT, WEIGHT,
FIBERSYM, COUNT, the price smallness and two run facts at that shell: `hwin` (every row of a surviving
term at most its erased factor `τ₀⁻¹ ε^{−κ n_h}`) and `hbud` (the full erasure fits the budget: at most
`V n` rows, row grades at most `C_E n`). This file states the two facts for an arbitrary rule
(`WinStmtC`, `BudStmtC`, the halves `BudSumStmtC`, `BudLenStmtC`) and settles them.

* **`win` is proved for EVERY rule, every cut, every shell** (`win_rule`, `win_F3`): every exposed node
  of every labeling of the root is a run-state shell (`QPBXTCStruct.clt_root`), its window is the
  window of its principal (`sinfo`), at least `τ₀ ε^{κ n_h}` (`QUWt.window_run`); a row costs
  `rowF δ x = (max |x| δ)⁻¹ ≤ δ⁻¹` (`prod_rows_le`).
* **The row count of `bud` follows from TREE-LINK at the rule's cut** (`budLen_of_TL`, `budLen_rule`):
  at most `3 (gens + 1)` copies (the count of `QPBXTCSel.nodes_le_of_TL`, re-proved for every cut),
  at most `V_T n ≤ V n` (`QUY2Count.copies_le_F3_of_len`).
* **The grade sum of `bud` does NOT follow from TREE-LINK.** It follows from TREE-LINK and the Y
  certificate of the erase-all selection (`budSum_of_eraseAll`, through `QUY2Erase.erased_sum_le`), and
  at small grades from TREE-LINK alone: every exposed node has grade `≤ n` (`grade_tags`, by a
  selection-aware transport of the run tags: shells are formed only at selected principals of earlier
  steps, `QUFinAudTC.grade_sel_lt_root_F3`), so the sum is `≤ V_T n · n ≤ C_E n` when
  `V_T n ≤ C_E`, i.e. `n ≤ 104430` (`budSum_of_small`, `small_of_grade_le`).
* **The adversary's reading** (`noCap_of_budSum`, `capFail_budSum_gt`, `bud_iff_noCap`,
  `noCap_grade_le`): given WEIGHT, OPS/BITS/LAB-RUN (`OpenPieces`) and TREE-LINK at a rule, `bud` at a
  rule is EQUIVALENT to the absence of capped shells; at every capped shell some surviving term has
  erase-all grade sum `> C_E n`; no capped shell has principal grade `≤ 104430`. So `bud` is not a run
  fact that can be checked at a capped shell independently of the conclusion: it is the conclusion. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QUNCWin

open CEx CLEx

/-! ## 1. The two run facts at a rule (the exact hypotheses of `QUFinAudTC.noCap_of_frozen`) -/

section Stmts
variable {F : RuleFam} {γ : ℝ}

/-- **`win` at a rule**: at every capped shell, every row of every surviving term is at most its
erased factor (`hwin` of `QUFinAudTC.noCap_of_frozen`). -/
def WinStmtC (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        QPBXY.rowsAll (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) ≤
          QPBXY.eFac F γ (ersOfC F γ L ω (fun _ => false) τ)

/-- **The grade-sum half of `bud`**: the erase-all grades of every surviving term sum to `≤ C_E n`. -/
def BudSumStmtC (Y : YRuleC F γ) (c : QPBX.Consts) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        (((ersOfC F γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i

/-- **The row-count half of `bud`**: every surviving term has at most `V n` rows. -/
def BudLenStmtC (Y : YRuleC F γ) (c : QPBX.Consts) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        ((ersOfC F γ L ω (fun _ => false) τ).length : ℝ) ≤ c.V * grade F γ ω L j i

/-- **`bud` at a rule** (`hbud` of `QUFinAudTC.noCap_of_frozen`, at every capped shell). -/
def BudStmtC (Y : YRuleC F γ) (c : QPBX.Consts) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        (((ersOfC F γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i ∧
          ((ersOfC F γ L ω (fun _ => false) τ).length : ℝ) ≤ c.V * grade F γ ω L j i

/-- **TREE-LINK at the cut of a rule** (`QPBXTCStop.TreeLinkStmtCG` at `YRuleF3CG`,
`QPBXTCLink.TreeLinkStmtCO` at `YRuleF3CO`, by `Iff.rfl`). -/
def TreeLinkY (Y : YRuleC F γ) (θ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      TL (QPBXY.rootT F γ L ω j i) (Y.cut L ω j i t) (QPBXY.StopAt F γ θ L ω j i) []
        ((texCAt F γ ω L j).ord i)

/-- **Form check**: `WinStmtC` and `BudStmtC` are exactly what `QUFinAudTC.noCap_of_frozen`
consumes (any rule). -/
theorem noCap_of_win_bud (Y : YRuleC F γ) (c : QPBX.Consts) {K Cw ρw : ℝ} (hK0 : 0 ≤ K)
    (hS : StructStmtC Y K) (hW : WeightStmtC Y K Cw ρw) (hFS : FiberSymStmtC Y)
    (hC : CountBC (toLExpC Y) c) (hCw : Cw ≤ c.Cbx) (hρ : ρw ≤ c.ρ)
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) (hwin : WinStmtC Y) (hbud : BudStmtC Y c)
    (hsmall : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t →
        Real.exp (c.Cbx * grade F γ ω L j i) * QPBXA.ubound (F := F) (γ := γ) c L ω j i t ≤
          Weak.tM (F.Pr γ ω) (St F γ ω L j) i t) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), ¬ CapFail F γ L ω j i t :=
  fun L ω j i t hf => QUFinAudTC.noCap_of_frozen Y c hK0 hS hW hFS hC hCw hρ hε0 hε1 hτ0 hτ1 hκ
    (hwin L ω j i t hf) (hbud L ω j i t hf) (hsmall L ω j i t) hf

end Stmts

/-! ## 2. `win`: proved for every rule -/

section Win

/-- Products of nonnegative factors are monotone factor by factor. -/
theorem prod_map_le_prod_map {α : Type*} (f g : α → ℝ) :
    ∀ l : List α, (∀ a ∈ l, 0 ≤ f a) → (∀ a ∈ l, f a ≤ g a) → (l.map f).prod ≤ (l.map g).prod
  | [], _, _ => le_rfl
  | a :: l, h0, h1 => by
      simp only [List.map_cons, List.prod_cons]
      have ha0 := h0 a List.mem_cons_self
      have ha1 := h1 a List.mem_cons_self
      have ih := prod_map_le_prod_map f g l (fun b hb => h0 b (List.mem_cons_of_mem a hb))
        (fun b hb => h1 b (List.mem_cons_of_mem a hb))
      have hl0 : 0 ≤ (l.map f).prod := List.prod_nonneg fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact h0 b (List.mem_cons_of_mem a hb)
      exact mul_le_mul ha1 ih hl0 (ha0.trans ha1)

/-- **One row at most its erased factor**: `rowF δ x ≤ δ⁻¹ ≤ τ₀⁻¹ ε^{−κ g}` when
`τ₀ ε^{κ g} ≤ δ`. -/
theorem rowF_le_eTerm {δ x τ0 ε κ : ℝ} {g : ℕ} (hτ : 0 < τ0) (hε : 0 < ε) (hδ : 0 < δ)
    (hw : τ0 * ε ^ (κ * (g : ℝ)) ≤ δ) : QPBXW.rowF δ x ≤ τ0⁻¹ * ε ^ (-(κ * (g : ℝ))) := by
  have hc : 0 < τ0 * ε ^ (κ * (g : ℝ)) := mul_pos hτ (Real.rpow_pos_of_pos hε _)
  have h1 : QPBXW.rowF δ x ≤ δ⁻¹ := inv_anti₀ hδ (le_max_right _ _)
  have h2 : δ⁻¹ ≤ (τ0 * ε ^ (κ * (g : ℝ)))⁻¹ := inv_anti₀ hc hw
  have h3 : (τ0 * ε ^ (κ * (g : ℝ)))⁻¹ = τ0⁻¹ * ε ^ (-(κ * (g : ℝ))) := by
    rw [mul_inv, Real.rpow_neg hε.le]
  rw [← h3]
  exact h1.trans h2

/-- The erase-all grades of a labeled term: one copy of the node's grade per row. -/
theorem erasedOf_false {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : LEx L) :
    erasedOf plusAt val (fun _ _ => false) τ =
      (shellRows plusAt val τ).flatMap fun p => p.2.map fun _ => p.1.grade := by
  simp only [erasedOf, Bool.not_false, List.filter_true]

theorem ersOfC_false (F : RuleFam) (γ : ℝ) {L : ℕ} (ω : Disorder) (τ : CLEx L) :
    ersOfC F γ L ω (fun _ => false) τ =
      (shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ)).flatMap
        fun p => p.2.map fun _ => p.1.grade :=
  erasedOf_false _ _ _

/-- **All rows of a node list at most their erased factors**, given the window bound at every node. -/
theorem prod_rows_le (F : RuleFam) (γ : ℝ) {L : ℕ} (val : KRow → ℝ) (hτ0 : 0 < (F.n γ).τ0)
    (hε0 : 0 < (F.P γ).ε) :
    ∀ l : List (SInfo L × List KRow),
      (∀ p ∈ l, 0 < p.1.δ ∧ (F.n γ).τ0 * (F.P γ).ε ^ ((F.P γ).κ * (p.1.grade : ℝ)) ≤ p.1.δ) →
      (l.map fun p => (p.2.map fun h => QPBXW.rowF p.1.δ (val h)).prod).prod ≤
        QPBXY.eFac F γ (l.flatMap fun p => p.2.map fun _ => p.1.grade)
  | [], _ => by simp [QPBXY.eFac]
  | p :: l, hw => by
      have hp := hw p List.mem_cons_self
      have ih := prod_rows_le F γ val hτ0 hε0 l fun p' hp' => hw p' (List.mem_cons_of_mem p hp')
      have hsplit : QPBXY.eFac F γ ((p :: l).flatMap fun p => p.2.map fun _ => p.1.grade) =
          QPBXY.eFac F γ (p.2.map fun _ => p.1.grade) *
            QPBXY.eFac F γ (l.flatMap fun p => p.2.map fun _ => p.1.grade) := by
        simp only [QPBXY.eFac, List.flatMap_cons, List.map_append, List.prod_append]
      have hnode : (p.2.map fun h => QPBXW.rowF p.1.δ (val h)).prod ≤
          QPBXY.eFac F γ (p.2.map fun _ => p.1.grade) := by
        unfold QPBXY.eFac
        rw [List.map_map]
        exact prod_map_le_prod_map _ _ p.2 (fun h _ => QUWt.rowF_nonneg _ _)
          (fun h _ => rowF_le_eTerm hτ0 hε0 hp.1 hp.2)
      have hl0 : 0 ≤ (l.map fun p => (p.2.map fun h => QPBXW.rowF p.1.δ (val h)).prod).prod :=
        List.prod_nonneg fun x hx => by
          obtain ⟨p', -, rfl⟩ := List.mem_map.mp hx
          exact List.prod_nonneg fun y hy => by
            obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
            exact QUWt.rowF_nonneg _ _
      have he0 := QPBXY.eFac_nonneg (F := F) (γ := γ) hε0 hτ0 (p.2.map fun _ => p.1.grade)
      simp only [List.map_cons, List.prod_cons]
      rw [hsplit]
      exact mul_le_mul hnode ih hl0 he0

/-- **Tag soundness for windows**: every exposed node of every labeling of the root (any cut) has a
positive window `≥ τ₀ ε^{κ n_h}` (`QPBXTCStruct.clt_root`: run-state shells; `QUWt.window_run`). -/
theorem window_tags {F : RuleFam} {γ : ℝ} (hP : (F.P γ).Valid) (hτ : 0 < (F.n γ).τ0)
    (hε : 0 < (F.P γ).ε) {L : ℕ} (ω : Disorder) (cut : Note L → Bool) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (plusAt : ℕ → Config L)
    (val : KRow → ℝ) :
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t),
      ∀ p ∈ shellRows plusAt val (toL τ),
        0 < p.1.δ ∧ (F.n γ).τ0 * (F.P γ).ε ^ ((F.P γ).κ * (p.1.grade : ℝ)) ≤ p.1.δ := by
  intro τ hτl p hp
  have hclt := QPBXTCStruct.clt_root F γ ω L cut j i t τ hτl
  have hall : QPBXTCRows.CAll (fun σ : SInfo L => 0 < σ.δ ∧
      (F.n γ).τ0 * (F.P γ).ε ^ ((F.P γ).κ * (σ.grade : ℝ)) ≤ σ.δ) τ :=
    QPBXTCSel.cAll_of_clt (fun σ κ0 n nums h => by
      obtain ⟨j', i', t', rfl, -⟩ := h
      exact QUWt.window_run hP hτ hε ω L j' i') τ hclt
  exact (QPBXTCRows.shellRows_toL plusAt val _ τ hall p hp).1

/-- **`win` for every rule** (every cut, every selection; the capped-shell hypothesis is not used). -/
theorem win_rule {F : RuleFam} {γ : ℝ} (hP : (F.P γ).Valid) (hτ : 0 < (F.n γ).τ0)
    (hε : 0 < (F.P γ).ε) (Y : YRuleC F γ) : WinStmtC Y := by
  intro L ω j i t _ τ hτ'
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ').1
  rw [ersOfC_false]
  unfold QPBXY.rowsAll
  exact prod_rows_le F γ (QPT2RL.actRow F γ L ω) hτ hε
    (shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ))
    (window_tags hP hτ hε ω (Y.cut L ω j i t) j i t (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) τ hτl)

/-- **`win` at `F3` for every rule** (range only). -/
theorem win_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (Y : YRuleC (QXFinal3.F3 P q) γ) : WinStmtC Y :=
  win_rule (QXFinal.legal_X _ hγ).valid (QPConstEx.τT_pos _) (QXFinal.eps_X hγ).1 Y

end Win

/-! ## 3. Run tags with selection: every exposed node of a capped shell has grade `≤ n` -/

section SelTransport
variable {L : ℕ}

/-- `RT` is monotone in the tag predicate. -/
theorem rt_mono {Sh Sh' : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop}
    (h : ∀ σ κ0 n nums, Sh σ κ0 n nums → Sh' σ κ0 n nums) :
    ∀ e : CEx L, QPBXTCStruct.RT Sh e → QPBXTCStruct.RT Sh' e
  | .tex _, _ => trivial
  | .leaf _ _, _ => trivial
  | .pinch e, he => rt_mono h e he
  | .offd e, he => rt_mono h e he
  | .res _ e _ sh _, he => ⟨rt_mono h e he.1, fun k => rt_mono h (sh k) (he.2 k)⟩
  | .conj _ e, he => rt_mono h e he
  | .word _ s _ sh, he => ⟨rt_mono h s he.1, fun k => rt_mono h (sh k) (he.2 k)⟩
  | .shell σ _ κ0 p n nums cs, he =>
      ⟨h σ κ0 n nums he.1, rt_mono h p he.2.1, fun k => rt_mono h (cs k) (he.2.2 k)⟩
  | .note _ e, he => rt_mono h e he

theorem rtp_mono {Y : GState L} {e : CExP Y}
    {Sh Sh' : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop}
    (h : ∀ σ κ0 n nums, Sh σ κ0 n nums → Sh' σ κ0 n nums) (he : QPBXTCStruct.RTP Sh e) :
    QPBXTCStruct.RTP Sh' e :=
  ⟨fun i => rt_mono h _ (he.ord i), fun q => rt_mono h _ (he.pend q),
    fun a => rt_mono h _ (he.atom a)⟩

/-- **A pass forms shells only at selected principals** (the selection-aware `FormsSh`). -/
def FormsSel (P : Params) (j : ℕ) (Y : GState L)
    (Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop) : Prop :=
  ∀ i ∈ Weak.sel P Y.st, ∀ t : ShellIx Y.st.aIdx,
    Sh (sinfo P j Y i t) (kz P Y.st i t) t.conns.length (numD Y.st i t)

/-- The principal of an accepted shell of the pass is selected. -/
theorem accIx_sel {P : Params} {X : State L} (x : Weak.AccIx P X) : x.1.1 ∈ Weak.sel P X := by
  obtain ⟨⟨i, t⟩, hx⟩ := x
  have hx2 : (i, t) ∈ (Weak.short P X).biUnion fun i' => (Weak.acc P X i').image fun t' => (i', t') :=
    hx
  obtain ⟨i', hi', hx'⟩ := Finset.mem_biUnion.mp hx2
  obtain ⟨t', -, he⟩ := Finset.mem_image.mp hx'
  have hii : i' = i := (Prod.mk.inj he).1
  subst hii
  exact (Finset.mem_filter.mp hi').1

section PassSel
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}
  {Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop}
  (hF : FormsSel P j Y Sh) (he : QPBXTCStruct.RTP Sh e)
include hF he

theorem rts_cshExC (c : ℝ) {i : Y.st.ord.idx} (hi : i ∈ Weak.sel P Y.st) (t : ShellIx Y.st.aIdx) :
    QPBXTCStruct.RT Sh (cshExC P j e c i t) :=
  ⟨hF i hi t, he.ord i, fun _ => he.atom _⟩

theorem rts_cshEx {i : Y.st.ord.idx} (hi : i ∈ Weak.sel P Y.st) (t : ShellIx Y.st.aIdx) :
    QPBXTCStruct.RT Sh (cshEx P j e i t) :=
  rts_cshExC P j hF he _ hi t

theorem rts_cshellEx (x : Weak.AccIx P Y.st) : QPBXTCStruct.RT Sh (cshellEx P j e x) :=
  rts_cshEx P j hF he (accIx_sel x) _

theorem rts_cresEx {i : Y.st.ord.idx} (hi : i ∈ Weak.sel P Y.st) :
    QPBXTCStruct.RT Sh (cresEx P j e i) :=
  ⟨he.ord i, fun _ => rts_cshEx P j hF he hi _⟩

theorem rts_cseedEx (s : Weak.Seed P Y.st) : QPBXTCStruct.RT Sh (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact he.ord i
  · exact he.ord i
  · exact he.ord i
  · have hv' : i ∈ Weak.short P Y.st ∧ i ∈ Weak.seeds P Y.st := hv
    exact rts_cresEx P j hF he (Finset.mem_filter.mp hv'.1).1
  · exact he.ord i

theorem rts_cwordEx (w : Weak.Word P Y.st) : QPBXTCStruct.RT Sh (cwordEx P j e w) :=
  ⟨rts_cseedEx P j hF he _, fun _ => rts_cshellEx P j hF he _⟩

/-- **The pass carries a selection-aware tag predicate** (`QPBXTCStruct.RTP.pass` with `FormsSel`). -/
theorem rtps_pass : QPBXTCStruct.RTP Sh (e.pass P j) where
  ord := by
    intro x
    show QPBXTCStruct.RT Sh (cexPassOrd P j e x)
    rcases x with i | w
    · exact he.ord _
    · exact rts_cwordEx P j hF he _
  pend := by
    intro x
    show QPBXTCStruct.RT Sh (cexPassPend P j e x)
    rcases x with ((q | i | w | w) | z)
    · exact he.pend q
    · exact rts_cresEx P j hF he i.2
    · exact rts_cwordEx P j hF he _
    · exact ⟨he.pend _, fun _ => rts_cshellEx P j hF he _⟩
    · exact ⟨rts_cresEx P j hF he z.seed_sel, fun _ => rts_cshellEx P j hF he _⟩
  atom := by
    intro x
    show QPBXTCStruct.RT Sh (cexPassAtom P e x)
    rcases x with a | i
    · exact he.atom _
    · exact he.ord _

end PassSel

end SelTransport

section RunSel
variable (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)

/-- **A shell formed before clock `J` at a selected principal.** -/
def SelSh (J : ℕ) : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop :=
  fun σ _ _ _ => ∃ j' < J, ∃ (i : (St F γ ω L j').ord.idx) (t : ShellIx (St F γ ω L j').aIdx),
    σ = sinfo (F.Pr γ ω) j' (F.runAt γ ω L j').1 i t ∧ i ∈ Weak.sel (F.Pr γ ω) (St F γ ω L j')

theorem selSh_mono {J J' : ℕ} (h : J ≤ J') :
    ∀ σ κ0 n nums, SelSh F γ ω L J σ κ0 n nums → SelSh F γ ω L J' σ κ0 n nums := by
  rintro σ κ0 n nums ⟨j', hj', i, t, hσ, hi⟩
  exact ⟨j', lt_of_lt_of_le hj' h, i, t, hσ, hi⟩

/-- **Every shell of the connector-exposing run before clock `J` is formed at a selected principal of
an earlier step.** -/
theorem rtp_selSh : ∀ J : ℕ, QPBXTCStruct.RTP (SelSh F γ ω L J) (texCAt F γ ω L J)
  | 0 => ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | J + 1 =>
      QPBXTCStruct.RTP.step (SelSh F γ ω L (J + 1)) _
        (rtps_pass (F.Pr γ ω) J (fun i hi t => ⟨J, Nat.lt_add_one J, i, t, rfl, hi⟩)
          (rtp_mono (selSh_mono F γ ω L (Nat.le_add_right J 1)) (rtp_selSh J)))

end RunSel

/-- The tag predicate "grade at most `n`". -/
def GradeLe {L : ℕ} (n : ℕ) : SInfo L → (Config L → Config L → ℝ) → (k : ℕ) → (Fin k → NumD L) → Prop :=
  fun σ _ _ _ => σ.grade ≤ n

section GradeTags
variable {L : ℕ}

/-- **At a capped shell of `F3`, every exposed node of every labeling of the root has grade at most
the root's** (any cut): the root shell has grade `n`; every other node is a shell of a selected
principal of an earlier step (`rtp_selSh`), of grade `< n` (`QUFinAudTC.grade_sel_lt_root_F3`). -/
theorem grade_tags {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) (cut : Note L → Bool) (plusAt : ℕ → Config L)
    (val : KRow → ℝ) :
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC (QXFinal3.F3 P q) γ ω L j i t),
      ∀ p ∈ shellRows plusAt val (toL τ), p.1.grade ≤ grade (QXFinal3.F3 P q) γ ω L j i := by
  intro τ hτ p hp
  have hinner : ∀ σ κ0 k nums, SelSh (QXFinal3.F3 P q) γ ω L j σ κ0 k nums →
      GradeLe (grade (QXFinal3.F3 P q) γ ω L j i) σ κ0 k nums := by
    rintro σ κ0 k nums ⟨j', hj', i', t', rfl, hi'⟩
    exact (QUFinAudTC.grade_sel_lt_root_F3 hf hj' hi').le
  have hroot : QPBXTCStruct.RT (GradeLe (L := L) (grade (QXFinal3.F3 P q) γ ω L j i))
      (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) :=
    ⟨le_rfl, rt_mono hinner _ ((rtp_selSh (QXFinal3.F3 P q) γ ω L j).ord i), fun _ => trivial⟩
  have hclt := QPBXTCStruct.labelingsC_clt _ cut _ hroot τ hτ
  have hall : QPBXTCRows.CAll (fun σ : SInfo L => σ.grade ≤ grade (QXFinal3.F3 P q) γ ω L j i) τ :=
    QPBXTCSel.cAll_of_clt (Sh := GradeLe (L := L) (grade (QXFinal3.F3 P q) γ ω L j i))
      (SO := fun σ : SInfo L => σ.grade ≤ grade (QXFinal3.F3 P q) γ ω L j i)
      (fun σ κ0 k nums h => h) τ hclt
  exact (QPBXTCRows.shellRows_toL plusAt val _ τ hall p hp).1

end GradeTags

/-! ## 4. The node count from TREE-LINK, at any cut -/

section Count
variable {F : RuleFam} {γ θ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
  {t : ShellIx (St F γ ω L j).aIdx} {cut : Note L → Bool}

/-- `QPBXTCSel.nodes_le_of_TL` for every cut: at most `gens + 1` exposed nodes. -/
theorem nodes_le_of_TL_cut
    (h : TL (QPBXY.rootT F γ L ω j i) cut (QPBXY.StopAt F γ θ L ω j i) [] ((texCAt F γ ω L j).ord i))
    (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t),
      (shellRows plusAt val (toL τ)).length ≤ (QPBXY.rootT F γ L ω j i).gens + 1 := by
  intro τ hτ
  rw [QPBXTCSel.length_shellRows_labelingsC plusAt val _ _ τ hτ]
  have h0 := QPBXTCSel.nSh_le_of_TL h (y := QPBXY.rootT F γ L ω j i) rfl
  unfold texShellAtC rootC
  simp only [QPBXTCSel.nSh, Finset.sum_const_zero, add_zero]
  omega

/-- `QPBXTCSel.copies_len_le_of_TL` for every cut: at most `3 (gens + 1)` copies. -/
theorem copies_len_le_of_TL_cut
    (h : TL (QPBXY.rootT F γ L ω j i) cut (QPBXY.StopAt F γ θ L ω j i) [] ((texCAt F γ ω L j).ord i))
    (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → Bool) (τ : CLEx L)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    (QPBXTCSel.copiesOf plusAt val keep (toL τ)).length ≤
      3 * ((QPBXY.rootT F γ L ω j i).gens + 1) := by
  unfold QPBXTCSel.copiesOf
  rw [QPBXTCSel.length_nodeCopies]
  refine (QPBXTCSel.sum_length_le_three _
    (QPBXTCSel.rows_le_three F γ ω L _ j i t plusAt val τ hτ)).trans ?_
  exact Nat.mul_le_mul_left 3 (nodes_le_of_TL_cut h plusAt val τ hτ)

end Count

/-! ## 5. `bud` at `F3`: the row count from TREE-LINK; the grade sum at small grades; the sum from the
erase-all Y certificate -/

/-- A sum of naturals each at most `n` is at most `length · n`. -/
theorem sum_le_length_mul (n : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x ≤ n) → l.sum ≤ l.length * n
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a List.mem_cons_self
      have hl := sum_le_length_mul n l fun x hx => h x (List.mem_cons_of_mem a hx)
      simp only [List.sum_cons, List.length_cons]
      calc a + l.sum ≤ n + l.length * n := Nat.add_le_add ha hl
        _ = (l.length + 1) * n := by ring

/-- `V_T n ≤ C_E` for `n ≤ 104430` (`V_T = 480/1463`, `C_E = 34263`). -/
theorem small_of_grade_le {n : ℕ} (h : n ≤ 104430) :
    QUY2Count.VcT * (n : ℝ) ≤ QPConstEx.CET2 := by
  have hc : QUY2Count.VcT = 480 / 1463 := by rw [QUY2Count.VcT_eq]; norm_num
  rw [hc]
  have hn : (n : ℝ) ≤ 104430 := by exact_mod_cast h
  unfold QPConstEx.CET2
  linarith

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **The erase-all copies of a term number at most `V_T n`** (TREE-LINK at the rule's cut). -/
theorem ersLen_le_VcT (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ) {θ : ℝ}
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx} (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (Y.cut L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3 P q) γ θ L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC Y) L ω j i t) :
    ((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).length : ℝ) ≤
      QUY2Count.VcT * grade (QXFinal3.F3 P q) γ ω L j i := by
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  set cs := QPBXTCSel.copiesOf (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) (fun _ => false) (toL τ) with hcs
  have he : ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ = QUCovWeight.erasedN cs :=
    QPBXTCSel.erasedOf_eq (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
      (fun _ => false) (toL τ)
  have hlen := copies_len_le_of_TL_cut hTL (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) (fun _ => false) τ hτl
  have hV := QUY2Count.copies_le_F3_of_len P q hγ hf hlen
  rw [he]
  have h1 : ((QUCovWeight.erasedN cs).length : ℝ) ≤ cs.length := by
    exact_mod_cast QPBXTCSel.length_erasedN_le cs
  exact h1.trans hV

/-- **The row-count half of `bud` at a capped shell from TREE-LINK at the rule's cut.** -/
theorem budLen_of_TL (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ) {θ : ℝ}
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx} (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (Y.cut L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3 P q) γ θ L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC Y) L ω j i t) :
    ((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).length : ℝ) ≤
      (QXFinal3.cBX q).V * grade (QXFinal3.F3 P q) γ ω L j i :=
  (ersLen_le_VcT hγ Y hf hTL hτ).trans
    (mul_le_mul_of_nonneg_right QUY2Count.VcT_le_VT2 (Nat.cast_nonneg _))

/-- **`BudLenStmtC` at a rule from TREE-LINK at its cut.** -/
theorem budLen_rule (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ) {θ : ℝ}
    (hTL : TreeLinkY Y θ) : BudLenStmtC Y (QXFinal3.cBX q) :=
  fun L ω j i t hf _ hτ => budLen_of_TL hγ Y hf (hTL L ω j i t hf) hτ

/-- Every erase-all grade of a surviving term at a capped shell is at most `n`. -/
theorem ers_false_le_grade (Y : YRuleC (QXFinal3.F3 P q) γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpC Y) L ω j i t) :
    ∀ x ∈ ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ,
      x ≤ grade (QXFinal3.F3 P q) γ ω L j i := by
  intro x hx
  rw [ersOfC_false] at hx
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
  exact grade_tags hf (Y.cut L ω j i t) _ _ τ (List.mem_filter.mp hτ).1 p hp

/-- **The grade-sum half of `bud` at small grades**: from TREE-LINK at the rule's cut, when
`V_T n ≤ C_E` (`Σ ≤ #copies · n ≤ V_T n · n`). -/
theorem budSum_of_small (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ)
    {θ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx} (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
    (hTL : TL (QPBXY.rootT (QXFinal3.F3 P q) γ L ω j i) (Y.cut L ω j i t)
      (QPBXY.StopAt (QXFinal3.F3 P q) γ θ L ω j i) [] ((texCAt (QXFinal3.F3 P q) γ ω L j).ord i))
    {τ : CLEx L} (hτ : τ ∈ ltsC (toLExpC Y) L ω j i t)
    (hn : QUY2Count.VcT * grade (QXFinal3.F3 P q) γ ω L j i ≤ (QXFinal3.cBX q).CE) :
    (((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) ≤
      (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i := by
  have h1 := sum_le_length_mul (grade (QXFinal3.F3 P q) γ ω L j i)
    (ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ) (ers_false_le_grade Y hf hτ)
  have h2 := ersLen_le_VcT hγ Y hf hTL hτ
  have hn0 : (0 : ℝ) ≤ (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) := Nat.cast_nonneg _
  have h1' : (((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) ≤
      ((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).length : ℝ) *
        (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) := by exact_mod_cast h1
  calc (((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).sum : ℕ) : ℝ)
      ≤ ((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).length : ℝ) *
          (grade (QXFinal3.F3 P q) γ ω L j i : ℝ) := h1'
    _ ≤ (QUY2Count.VcT * grade (QXFinal3.F3 P q) γ ω L j i) * grade (QXFinal3.F3 P q) γ ω L j i :=
        mul_le_mul_of_nonneg_right h2 hn0
    _ = grade (QXFinal3.F3 P q) γ ω L j i * (QUY2Count.VcT * grade (QXFinal3.F3 P q) γ ω L j i) := by
        ring
    _ ≤ grade (QXFinal3.F3 P q) γ ω L j i * (QXFinal3.cBX q).CE := mul_le_mul_of_nonneg_left hn hn0
    _ = (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i := by ring

/-- **The erase-all Y certificate** (the selection `keep = false` of `QPBXTCSel.SelCertStmt`'s
budget object `QUY2Erase.YCert`): at every capped shell, the copies of every surviving term with every
row erased carry a Y certificate. Upstream's log `QP_TCSEL_log.md` §2: "at erase-all, YCert needs
`Σ grades ≤ C_E n`; that grows like `n · #stages` and fails for large `n`". -/
def EraseAllCertStmt {F : RuleFam} {γ' : ℝ} (Y : YRuleC F γ') (k : QUY2Erase.YConsts) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ' ω L j).ord.idx)
    (t : ShellIx (St F γ' ω L j).aIdx), CapFail F γ' L ω j i t →
      ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
        Nonempty (QUY2Erase.YCert (QPBXTCSel.copiesOf (plusRun F γ' ω L) (QPT2RL.actRow F γ' L ω)
          (fun _ => false) (toL τ)) (grade F γ' ω L j i) k)

/-- **`bud` from TREE-LINK and the erase-all Y certificate** (`QPBXTCSel.budget_of_ycert`'s route at
`keep = false`, any rule). -/
theorem bud_of_eraseAll (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ) {θ : ℝ}
    (hTL : TreeLinkY Y θ) (hY : EraseAllCertStmt Y QPBXY.kT) : BudStmtC Y (QXFinal3.cBX q) := by
  intro L ω j i t hf τ hτ
  refine ⟨?_, budLen_of_TL hγ Y hf (hTL L ω j i t hf) hτ⟩
  obtain ⟨Yc⟩ := hY L ω j i t hf τ hτ
  have hτl : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t))
      (texShellAtC (QXFinal3.F3 P q) γ ω L j i t) := (List.mem_filter.mp hτ).1
  have he : ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ =
      QUCovWeight.erasedN (QPBXTCSel.copiesOf (plusRun (QXFinal3.F3 P q) γ ω L)
        (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) (fun _ => false) (toL τ)) :=
    QPBXTCSel.erasedOf_eq (plusRun (QXFinal3.F3 P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω)
      (fun _ => false) (toL τ)
  have hlen := copies_len_le_of_TL_cut (hTL L ω j i t hf) (plusRun (QXFinal3.F3 P q) γ ω L)
    (QPT2RL.actRow (QXFinal3.F3 P q) γ L ω) (fun _ => false) τ hτl
  have hV := QUY2Count.copies_le_F3_of_len P q hγ hf hlen
  have h1 := QUY2Erase.erased_sum_le Yc hV
  have h2 : QUY2Erase.CE QPBXY.kT QUY2Count.VcT ≤ QPConstEx.CET2 :=
    (QUY2Iface.CE_mono QPBXY.kT QUY2Count.VcT_le_VT2).trans QPBXY.CE_kT_le
  rw [he]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

/-! ## 6. The adversary's question: `bud` is the no-cap conclusion -/

/-- **The pieces of the no-cap route still open upstream at a rule `Y` of `F3`** (STRUCT is proved
upstream at `Kst`, `QPBXTCStruct.struct_rule`; FIBERSYM for every rule, `QPBXTCFiber.fiberSym`):
WEIGHT with STRUCT at the same `K`, and OPS/BITS/LAB-RUN, with the constants of
`QUFinAudAsm.RemainingNoCap`. -/
structure OpenPieces (Y : YRuleC (QXFinal3.F3 P q) γ) : Prop where
  weight : ∃ K Cw ρw : ℝ, 0 ≤ K ∧ Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧
    StructStmtC Y K ∧ WeightStmtC Y K Cw ρw
  ops_run : OpsRunStmtC Y 2000
  bits_run : BitsRunStmtC Y 100000
  lab_run : LabRunStmtC Y 75000

/-- WEIGHT at STRUCT's proved constant gives `OpenPieces.weight`. -/
theorem weight_of_Kst (hγ : (QXFinal3.F3 P q).InRange γ) (Y : YRuleC (QXFinal3.F3 P q) γ)
    {Cw ρw : ℝ} (hCw : Cw ≤ QPConstEx.CT2 / 2) (hρ : ρw ≤ QPConstEx.ρT2)
    (hW : WeightStmtC Y QPBXTCStruct.Kst Cw ρw) :
    ∃ K Cw ρw : ℝ, 0 ≤ K ∧ Cw ≤ QPConstEx.CT2 / 2 ∧ ρw ≤ QPConstEx.ρT2 ∧
      StructStmtC Y K ∧ WeightStmtC Y K Cw ρw :=
  ⟨QPBXTCStruct.Kst, Cw, ρw, QPBXTCStruct.Kst_nonneg, hCw, hρ,
    QPBXTCStruct.struct_rule P q γ hγ Y, hW⟩

/-- COUNT at a rule from OPS/BITS/LAB-RUN (FLOW-D's F1/F2 and CODE/WORD proved; `noCap_F3`'s route). -/
theorem countC_of_pieces (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) {Y : YRuleC (QXFinal3.F3 P q) γ} (h : OpenPieces Y) :
    CountBC (toLExpC Y) (QXFinal3.cBX q) := by
  have hc0 : 0 ≤ q.cO ∧ 0 ≤ q.cB ∧ 0 ≤ q.cW := by
    rw [hq.1, hq.2.1, hq.2.2]; norm_num
  have hc : (20 * q.cO + 2 * q.cB + 3 * q.cW + 1) * Real.log 2 ≤ QPConstEx.CT2 / 2 := by
    rw [hq.1, hq.2.1, hq.2.2]; exact QPBXFlow.row_ok
  have hF : FlowStmtC Y (QXFinal3.cBX q) :=
    flowStmt_of_partsC QPBXFlowOps.opsC QPBXFlowBits.bitsC h.ops_run h.bits_run h.lab_run
      (by show (2000 : ℝ) ≤ q.cO; rw [hq.1])
      (by show (100000 : ℝ) ≤ q.cB; rw [hq.2.1])
      (by show 2 * (75000 : ℝ) ≤ q.cW; rw [hq.2.2]; norm_num)
  exact countBC_of_code QPBXM4C.hCodeCount hF
    (fun L ω j i t => ⟨pivRC Y L ω j i t, fun _ => rfl⟩)
    (fun L _ _ _ _ τ => hWordFlowCC L _ _ _ _ _ τ) (QPBXW3.grade_one_F3 hγ) hc0 hc

/-- **No capped shell where the erase-all grade sums fit `C_E n`** (any rule `Y` of `F3`, given the
open pieces and TREE-LINK at `Y`'s cut; `win` proved, the row count from TREE-LINK, STRUCT and
FIBERSYM upstream, the smallness `QUFinAudTC.r_F3`). -/
theorem noCap_of_budSum (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) {Y : YRuleC (QXFinal3.F3 P q) γ} (h : OpenPieces Y)
    {θ : ℝ} (hTL : TreeLinkY Y θ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hsum : ∀ τ ∈ ltsC (toLExpC Y) L ω j i t,
      (((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) ≤
        (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i) :
    ¬ CapFail (QXFinal3.F3 P q) γ L ω j i t := by
  intro hf
  obtain ⟨K, Cw, ρw, hK0, hCw, hρ, hSt, hW⟩ := h.weight
  have hε := QXFinal.eps_X hγ
  have hκ : 0 ≤ ((QXFinal3.F3 P q).P γ).κ := QXFinal3.kappa_nonneg P q γ
  refine QUFinAudTC.noCap_of_frozen Y (QXFinal3.cBX q) hK0 hSt hW (QPBXTCFiber.fiberSym Y)
    (countC_of_pieces hq hγ h) hCw hρ hε.1 hε.2 (QPConstEx.τT_pos _) (QPConstEx.τT_le_one _) hκ
    (win_F3 hγ Y L ω j i t hf) (fun τ hτ => ⟨hsum τ hτ, budLen_of_TL hγ Y hf (hTL L ω j i t hf) hτ⟩)
    ?_ hf
  exact QUFinAudTC.small_of_r (QXFinal3.cBX q) hε.1 hε.2 (QPConstEx.τT_pos _)
    (QPConstEx.τT_le_one _) hκ (by show (0 : ℝ) ≤ QPConstEx.VT2; norm_num [QPConstEx.VT2])
    (by show (0 : ℝ) ≤ QPConstEx.CET2; norm_num [QPConstEx.CET2]) (QUFinAudTC.r_F3 hS hγ)

/-- **At every capped shell some surviving term's erase-all grades exceed `C_E n`** (given the open
pieces and TREE-LINK). So `bud` can only hold at a capped shell if one of WEIGHT, OPS/BITS/LAB-RUN,
TREE-LINK fails there. -/
theorem capFail_budSum_gt (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) {Y : YRuleC (QXFinal3.F3 P q) γ} (h : OpenPieces Y)
    {θ : ℝ} (hTL : TreeLinkY Y θ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) :
    ∃ τ ∈ ltsC (toLExpC Y) L ω j i t, (QXFinal3.cBX q).CE * grade (QXFinal3.F3 P q) γ ω L j i <
      (((ersOfC (QXFinal3.F3 P q) γ L ω (fun _ => false) τ).sum : ℕ) : ℝ) := by
  by_contra hcon
  push Not at hcon
  exact noCap_of_budSum hS hq hγ h hTL hcon hf

/-- **`bud` is the no-cap conclusion**: given the open pieces and TREE-LINK at a rule, `bud` (as a
field asked at capped shells) holds iff there is no capped shell at all. -/
theorem bud_iff_noCap (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) {Y : YRuleC (QXFinal3.F3 P q) γ} (h : OpenPieces Y)
    {θ : ℝ} (hTL : TreeLinkY Y θ) :
    BudStmtC Y (QXFinal3.cBX q) ↔
      ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
        (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), ¬ CapFail (QXFinal3.F3 P q) γ L ω j i t := by
  constructor
  · intro hb L ω j i t hf
    exact noCap_of_budSum hS hq hγ h hTL (fun τ hτ => (hb L ω j i t hf τ hτ).1) hf
  · intro hn L ω j i t hf
    exact absurd hf (hn L ω j i t)

/-- **No capped shell of small grade** (`V_T n ≤ C_E`): the deterministic argument closes there. -/
theorem noCap_small (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) {Y : YRuleC (QXFinal3.F3 P q) γ} (h : OpenPieces Y)
    {θ : ℝ} (hTL : TreeLinkY Y θ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hn : QUY2Count.VcT * grade (QXFinal3.F3 P q) γ ω L j i ≤ (QXFinal3.cBX q).CE) :
    ¬ CapFail (QXFinal3.F3 P q) γ L ω j i t := by
  intro hf
  exact noCap_of_budSum hS hq hγ h hTL
    (fun τ hτ => budSum_of_small hγ Y hf (hTL L ω j i t hf) hτ hn) hf

/-- **No capped shell whose principal grade is at most `104430`** (given the open pieces and
TREE-LINK at the rule). -/
theorem noCap_grade_le (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) {Y : YRuleC (QXFinal3.F3 P q) γ} (h : OpenPieces Y)
    {θ : ℝ} (hTL : TreeLinkY Y θ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hn : grade (QXFinal3.F3 P q) γ ω L j i ≤ 104430) :
    ¬ CapFail (QXFinal3.F3 P q) γ L ω j i t :=
  noCap_small hS hq hγ h hTL (small_of_grade_le hn)

end F3

/-! ## 7. At upstream's corrected rule `YRuleF3CG` -/

section G
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem treeLinkY_G :
    TreeLinkY (YRuleF3CG P q γ) (2 / 3) ↔ TreeLinkStmtCG (QXFinal3.F3 P q) γ (2 / 3) := Iff.rfl

/-- **`win` at `YRuleF3CG`** (no hypothesis beyond the range). -/
theorem win_F3G (hγ : (QXFinal3.F3 P q).InRange γ) : WinStmtC (YRuleF3CG P q γ) := win_F3 hγ _

/-- **The row-count half of `bud` at `YRuleF3CG` from `TreeLinkStmtCG`.** -/
theorem budLen_F3G (hγ : (QXFinal3.F3 P q).InRange γ)
    (hTL : TreeLinkStmtCG (QXFinal3.F3 P q) γ (2 / 3)) :
    BudLenStmtC (YRuleF3CG P q γ) (QXFinal3.cBX q) :=
  budLen_rule hγ _ (treeLinkY_G.mpr hTL)

/-- **`bud` at `YRuleF3CG` from `TreeLinkStmtCG` and the erase-all Y certificate.** -/
theorem bud_F3G_of_eraseAll (hγ : (QXFinal3.F3 P q).InRange γ)
    (hTL : TreeLinkStmtCG (QXFinal3.F3 P q) γ (2 / 3))
    (hY : EraseAllCertStmt (YRuleF3CG P q γ) QPBXY.kT) :
    BudStmtC (YRuleF3CG P q γ) (QXFinal3.cBX q) :=
  bud_of_eraseAll hγ _ (treeLinkY_G.mpr hTL) hY

/-- **At `YRuleF3CG`, `bud` is the no-cap conclusion.** -/
theorem bud_iff_noCap_F3G (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) (h : OpenPieces (YRuleF3CG P q γ))
    (hTL : TreeLinkStmtCG (QXFinal3.F3 P q) γ (2 / 3)) :
    BudStmtC (YRuleF3CG P q γ) (QXFinal3.cBX q) ↔
      ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
        (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx), ¬ CapFail (QXFinal3.F3 P q) γ L ω j i t :=
  bud_iff_noCap hS hq hγ h (treeLinkY_G.mpr hTL)

/-- **At `YRuleF3CG`, no capped shell of grade `≤ 104430`.** -/
theorem noCap_grade_le_F3G (hS : 0 < q.S) (hq : q.cO = 2000 ∧ q.cB = 100000 ∧ q.cW = 150000)
    (hγ : (QXFinal3.F3 P q).InRange γ) (h : OpenPieces (YRuleF3CG P q γ))
    (hTL : TreeLinkStmtCG (QXFinal3.F3 P q) γ (2 / 3)) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx}
    (hn : grade (QXFinal3.F3 P q) γ ω L j i ≤ 104430) :
    ¬ CapFail (QXFinal3.F3 P q) γ L ω j i t :=
  noCap_grade_le hS hq hγ h (treeLinkY_G.mpr hTL) hn

end G

end QUNCWin
