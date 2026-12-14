import imbrie.QPClsWinChk
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls

/-! # QPClsWin · the repaired Y deletion classes `clsW`, completeness, and the frozen budgets

Round of 2026-12-08. Log: `QP_CLSWIN_log.md`. Truth checks: `QPClsWinChk`.

`QPBXTCCls.clsPaper` has two defects (`QPClsWinChk` §1; `cell_budget_text_rule.md` (BY) §6.1):
* its root is `topInfo (toL τ)`, which is `none` at every term, so it has no outer class, chooses no
  maximal core and removes no guard;
* its cores are ALL births of the local history, and its maximal core is chosen among the births
  meeting the root footprint (the manuscript's choice, L5481), for which the short-endpoint sum is
  false (BY 6.1).

**`clsW`** repairs both, by CP2-B §8 (= repair (b) of BY 6.3): the root is the tag of the term's own
`CLEx.shell` node (`rootInfo`); the *selected cores* are the births whose cell meets the footprint of
the root or of a node of the term; the maximal core `b*` is the selected core of largest clock; the
assignment components are built from the selected cores other than `b*`. Everything else is as in
`clsPaper` (priority outer, preb, zspan, thin, `P_*`, short; `ThinRow`, `ShortRow`, `PrebN` reused).

**§2 Completeness (proved).** `clsCompleteW_of`: sided witness existence at `clsW` from `K_A ≥ 0` and the
frozen `PivBoxW`, `PivSafeW`, `QPBXTCCls.BoxGdR`. The selected cores contain every pivot candidate of
every row of the term by definition, so no footprint inclusion is needed here.

**§3 Assembly (proved).** `ySlotsR_clsW`, and the field `sel_cert` (`selCertField_clsW`) with
`GradePosR` discharged (`QPClsWinChk.gradePosR_F3`).

**§4 Frozen statements for the budget provers.** `ActWinR` (the copies of a node occurrence have one
active set: CP2-T §4.1), `FootRootR` (every node's footprint lies in the root's), `TagNodupR`
(a tag labels one node of a term), and the shape `ClsBudgetsW`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QPClsWin

open CLEx QPBXTCCert QPBXTCCertP QPBXTCCertY QPBXTCCertYC QUY2Erase
  QPBXTCCls

/-! ## 1. The repaired classification -/

section Pure
variable {L : ℕ}

/-- **The root tag of a term**: the tag of its own `CLEx.shell` node. -/
def rootInfo : CLEx L → Option (SInfo L)
  | .shell σ _ _ _ _ _ _ _ _ _ _ _ _ => some σ
  | _ => none

/-- The footprint of node `σ` meets the cell of the birth `b`. -/
def MeetN (σ : SInfo L) (b : PX.FH.BirthRec) : Prop := ∃ x, FootN σ x ∧ InCell b x

/-- **A selected core** (CP2-B §8 "current cores lying in the selected cells"): its cell meets the
footprint of the root or of a node of the term (`tl`: the tagged rows). -/
def SelC (rt : Option (SInfo L)) (tl : List (SInfo L × KRow)) (b : PX.FH.BirthRec) : Prop :=
  (∃ ρ ∈ rt, MeetN ρ b) ∨ ∃ p ∈ tl, MeetN p.1 b

/-- The selected cores of a term. -/
def selCores (H : List PX.FH.BirthRec) (rt : Option (SInfo L)) (tl : List (SInfo L × KRow)) :
    List PX.FH.BirthRec :=
  H.filter fun b => decide (SelC rt tl b)

/-- **The maximal core `b*`**: the selected core of largest clock (largest tag). -/
def bstar (H : List PX.FH.BirthRec) (rt : Option (SInfo L)) (tl : List (SInfo L × KRow)) :
    Option PX.FH.BirthRec :=
  (selCores H rt tl).argmax (·.k)

/-- **`P_*` deletion**: the node's footprint meets the cell of the maximal core. -/
def PstarW (H : List PX.FH.BirthRec) (rt : Option (SInfo L)) (tl : List (SInfo L × KRow)) (σ : SInfo L) :
    Prop :=
  ∃ b ∈ bstar H rt tl, MeetN σ b

/-- **The cores of the assignment components**: the selected cores other than `b*` whose quantum interval
is not contained in `b*`'s. Re-frozen 2026-12-09 (repair (R), `QR_M7_CORESR_log.md`; was
`coresOf (selCores H rt tl) (bstar H rt tl)`): the history keeps absorbed cores, and an older core nested in
`B*` with a large tag made the short class unbounded (`QR_M7_W10_log.md` §2). -/
def coresW (H : List PX.FH.BirthRec) (rt : Option (SInfo L)) (tl : List (SInfo L × KRow)) :
    List PX.FH.BirthRec :=
  (coresOf (selCores H rt tl) (bstar H rt tl)).filter fun b => decide (∀ bs ∈ bstar H rt tl, ¬ b.B.Sub bs.B)

/-- **The repaired classification of a node** (pure). Priority as in `QPBXTCCls.clsN`: outer, prebirth
(57), zero span (55), thin (56), `P_*`, short (8.4). `ps`: the PROJECTED part of the prebirth test (57)
(`π(I_h)` meets the strip `W_P` without the footprint meeting the cell physically: a cell merged into
the same repeated component, manuscript L5453); like `zs` it needs the repeated-cell set `O` and is not
computable from the record. The prebirth class is `PrebN ∨ ps`. -/
def clsNW (H : List PX.FH.BirthRec) (rt : Option (SInfo L)) (tl : List (SInfo L × KRow)) (rs : List KRow)
    (zs ps : Prop) (pr : ClsPar) (tg : PX.FH.BirthRec → ℕ) (σ : SInfo L) : Option Del :=
  if rt = some σ then some .outer
  else if PrebN H σ ∨ ps then some .preb
  else if zs then some .zspan
  else if ∃ h ∈ rs, ThinRow pr.δ σ.grade h then some .thin
  else if PstarW H rt tl σ then some .pstar
  else if ∃ h ∈ rs, ShortRow (coresW H rt tl) pr.KA pr.T0 pr.p' tg σ.grade h then some .short
  else none

variable {H : List PX.FH.BirthRec} {rt : Option (SInfo L)} {tl : List (SInfo L × KRow)} {rs : List KRow}
  {zs ps : Prop} {pr : ClsPar} {tg : PX.FH.BirthRec → ℕ} {σ : SInfo L}

theorem clsNW_ne_small : clsNW H rt tl rs zs ps pr tg σ ≠ some .small := by
  unfold clsNW
  split_ifs <;> simp

theorem clsNW_outer_iff : clsNW H rt tl rs zs ps pr tg σ = some .outer ↔ rt = some σ := by
  unfold clsNW
  split_ifs with h1 <;> simp [h1]

/-- **An unclassified node** passes every test. -/
theorem clsNW_none_iff : clsNW H rt tl rs zs ps pr tg σ = none ↔
    rt ≠ some σ ∧ ¬ (PrebN H σ ∨ ps) ∧ ¬ zs ∧ (∀ h ∈ rs, ¬ ThinRow pr.δ σ.grade h) ∧ ¬ PstarW H rt tl σ ∧
      ∀ h ∈ rs, ¬ ShortRow (coresW H rt tl) pr.KA pr.T0 pr.p' tg σ.grade h := by
  unfold clsNW
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp only [false_iff]; intro hc; obtain ⟨h, hh, ht⟩ := h4; exact hc.2.2.2.1 h hh ht
  · simp [h5]
  · simp only [false_iff]; intro hc; obtain ⟨h, hh, ht⟩ := h6; exact hc.2.2.2.2.2 h hh ht
  · simp only [true_iff]
    refine ⟨h1, h2, h3, fun h hh ht => h4 ⟨h, hh, ht⟩, h5, fun h hh ht => h6 ⟨h, hh, ht⟩⟩

/-- **The paper's parameters of the geometric classes** at `C_θ = 3` (`θ = 2/3`): `δ = 1/(4C_θ) = 1/12`,
`T₀ = max(1, 16 K_A/δ) = max(1, 192 K_A)` (CP2-B (8.2)); `K_A` and `1 < p' < p_geo` stay free. -/
def prPaper (KA p' : ℝ) : ClsPar := ⟨1 / 12, KA, max 1 (192 * KA), p'⟩

/-- **The maximal core has the largest clock among the selected cores.** -/
theorem bstar_max {b b' : PX.FH.BirthRec} (hb : bstar H rt tl = some b) (hb' : b' ∈ selCores H rt tl) :
    b'.k ≤ b.k :=
  List.le_of_mem_argmax hb' hb

theorem bstar_mem {b : PX.FH.BirthRec} (hb : bstar H rt tl = some b) : b ∈ selCores H rt tl :=
  List.argmax_mem hb

/-- A core of the components is a selected core other than `b*`, not nested in `b*`. -/
theorem mem_coresW {b : PX.FH.BirthRec} :
    b ∈ coresW H rt tl ↔ b ∈ H ∧ SelC rt tl b ∧ bstar H rt tl ≠ some b ∧
      ∀ bs ∈ bstar H rt tl, ¬ b.B.Sub bs.B := by
  unfold coresW coresOf selCores
  simp only [List.mem_filter, decide_eq_true_eq]
  tauto

/-- **A pivot candidate of a tagged row that is not `P_*` is a core of the components**: its quantum
interval contains an active site of the row, which lies in the row's node footprint. -/
theorem cand_mem_coresW {x : SInfo L × KRow} (hx : x ∈ tl) (hxI : x.2.I ∈ x.1.wins)
    (hp : ¬ PstarW H rt tl x.1) {b : PX.FH.BirthRec} (hb : b ∈ H) {y : ℤ} (hy : y ∈ act x.2)
    (hq : InQ b y) : b ∈ coresW H rt tl := by
  have hm : MeetN x.1 b := ⟨y, ⟨x.2.I, hxI, act_inIv hy⟩, Or.inr hq⟩
  refine mem_coresW.mpr ⟨hb, Or.inr ⟨x, hx, hm⟩, fun hbs => hp ⟨b, hbs, hm⟩, fun bs hbs hsub => ?_⟩
  exact hp ⟨bs, hbs, y, ⟨x.2.I, hxI, act_inIv hy⟩, Or.inr ⟨hsub.1.trans hq.1, hq.2.trans hsub.2⟩⟩

end Pure

section Family
variable (F : RuleFam) (γ : ℝ)

/-- The cores of the assignment components at a term. -/
abbrev csW {L : ℕ} (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (τ : CLEx L) :
    List PX.FH.BirthRec :=
  coresW (histF F γ L ω j i) (rootInfo τ) (tagF (F := F) (γ := γ) ω τ)

/-- **The repaired classification `clsW`** (a `YClassR`). -/
def clsW (pr : ClsPar) (zs ps : ZsO F γ) : YClassR F γ := fun L ω j i t τ σ =>
  clsNW (histF F γ L ω j i) (rootInfo τ) (tagF (F := F) (γ := γ) ω τ)
    (rowsAt (tagF (F := F) (γ := γ) ω τ) σ) (zs L ω j i t τ σ) (ps L ω j i t τ σ) pr (tgF F γ) σ

/-- The endpoint component of a row on a side, at a term. -/
abbrev regW (pr : ClsPar) {L : ℕ} (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (τ : CLEx L)
    (h : KRow) (s : Bool) : Set ℤ :=
  Reg (csW F γ ω j i τ) pr.KA (tgF F γ) (endS h s)

variable {F γ}

/-- **The root of a term of `ltYCx` is the tag of the capped shell.** -/
theorem rootInfo_ltYCx {cut : CutFam F γ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) :
    rootInfo τ = some (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t) := by
  obtain ⟨S0, z0, z0', a0, S, z, z', as, rfl, -, -⟩ := labelingsC_shell hτ
  rfl

/-- `clsW` never says small, so `effF` is `small` exactly on grades `1..n₀`. -/
theorem effF_clsW_none {k : YConsts} {pr : ClsPar} {zs ps : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} {σ : SInfo L}
    (hg : 1 ≤ σ.grade) (h : effF (i := i) (t := t) k (clsW F γ pr zs ps) τ σ = none) :
    k.n0 < σ.grade ∧ clsW F γ pr zs ps L ω j i t τ σ = none := by
  have hs : clsW F γ pr zs ps L ω j i t τ σ ≠ some .small := clsNW_ne_small
  change effC k (clsW F γ pr zs ps L ω j i t τ σ) σ = none at h
  unfold effC at h
  have h0 : σ.grade ≠ 0 := by omega
  by_cases h1 : σ.grade ≤ k.n0
  · simp [h0, h1] at h
  · simp only [h0, h1, hs, ↓reduceIte] at h
    exact ⟨by omega, h⟩

end Family

/-! ## 2. Completeness -/

section Complete
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (G : DRGeoP) (k : YConsts)

/-- **Sided completeness at `clsW`**: every row of a node kept by classification has, at each of its two
endpoint components, an `OwnOK` witness inside that component. -/
def ClsCompleteW (pr : ClsPar) (zs ps : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, 1 ≤ x.1.grade →
          effF (i := i) (t := t) k (clsW F γ pr zs ps) τ x.1 = none → ∀ s : Bool,
            ∃ o, OwnOK G (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) x.2 o ∧
              InCompW F γ L (regW F γ pr ω j i τ x.2 s) o

/-- **PIV-BOX at `clsW` (frozen; the plan's Q-B2, not in the paper)**: the paper pivot `pivIn` of an
unclassified row at either endpoint component is box-admissible (`BoxOK`), hence recorded. -/
def PivBoxW (pr : ClsPar) (zs ps : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, clsW F γ pr zs ps L ω j i t τ x.1 = none → ∀ (s : Bool) b,
          pivIn (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) x.2 (regW F γ pr ω j i τ x.2 s) = some b →
            QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b

/-- **PIV-SAFE at `clsW` (frozen; manuscript (68), CP2-B §8.4)**: the paper pivot of an unclassified
row is `G.safe`. -/
def PivSafeW (pr : ClsPar) (zs ps : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, clsW F γ pr zs ps L ω j i t τ x.1 = none → ∀ (s : Bool) b,
          pivIn (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) x.2 (regW F γ pr ω j i τ x.2 s) = some b →
            G.safe (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) x.2 b

variable {F γ cut G k}

/-- **Completeness at `clsW` (proved)** from `K_A ≥ 0`, `PivBoxW`, `PivSafeW` and BOX-IN-GUARD. An
unclassified row is not thin, so its endpoints are active; a free site there is a witness; otherwise
`pivIn` exists, is a selected core other than `b*` (the node is not `P_*`), and its box lies in the
component. -/
theorem clsCompleteW_of {pr : ClsPar} {zs ps : ZsO F γ} (hKA : 0 ≤ pr.KA) (hB : PivBoxW F γ cut k pr zs ps)
    (hS : PivSafeW F γ cut G k pr zs ps) (hG : BoxGdR F γ pr) : ClsCompleteW F γ cut G k pr zs ps := by
  intro L ω j i t hf τ hτ hne x hx hg he s
  obtain ⟨-, hn⟩ := effF_clsW_none hg he
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, hpst, -⟩ := clsNW_none_iff.mp hn'
  have hact : (act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  refine exists_own_in F γ (endS_mem hact s) (mem_reg_self _) fun b hb => ?_
  have hsp := pivIn_spec hb
  rw [hist_recC] at hsp
  obtain ⟨hbH, ⟨-, y, hy, hyR, hq⟩, -⟩ := hsp
  refine ⟨mem_piv_recC.mpr ⟨hbH, hB L ω j i t hf τ hτ hne x hx hn s b hb⟩,
    hS L ω j i t hf τ hτ hne x hx hn s b hb, fun z hz => ?_⟩
  have hcs : b ∈ csW F γ ω j i τ := cand_mem_coresW hx (tagged_spec hx).2 hpst hbH hy hq
  exact gd_sub_reg hcs hyR (gd_of_inQ hKA hq) (hG L ω j i b hbH z hz)

end Complete

/-! ## 3. Assembly -/

section AssemblyF
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (G : DRGeoP) (k : YConsts)

/-- **HALL-SLOTS at `clsW` (frozen; CP2-B §8.2–8.4, (8.3), (8.6), BY 3.6–3.8, 3.11; manuscript (60),
(77))**: as `QPBXTCCls.HallSlotsR`, at the record of `selY k clsW` and the components of `csW`. -/
def HallSlotsW (pr : ClsPar) (zs ps : ZsO F γ) (u v' K δ0 : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ H : HallD T2 F γ (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (csW F γ ω j i τ) pr.KA (tgF F γ),
          ∀ own, OwnAdm F γ L G H own →
            (∀ v, (blkS F γ L (key F γ ω L j i) (own v)).Nonempty) ∧
            ((∑ v, tagW F γ (own v) : ℕ) : ℝ) ≤ (kOf T2 F γ).Csig * grade F γ ω L j i ∧
            (∀ v, ((blkS F γ L (key F γ ω L j i) (own v)).card : ℝ) ≤
              (kOf T2 F γ).CR * max 1 (tagW F γ (own v) : ℝ)) ∧
            DistLinH F γ L (key F γ ω L j i) G H own u v' K δ0

variable {F γ cut T2 G k}

/-- **`YSlotsR` at `selY k clsW`** from the six budget clauses, positive grades, sided completeness and
HALL-SLOTS. -/
theorem ySlotsR_of_completeW {pr : ClsPar} {zs ps : ZsO F γ} {u v' K δ0 : ℝ}
    (hBud : ClsBudgets F γ cut k (clsW F γ pr zs ps)) (hGP : GradePosR F γ cut)
    (hC : ClsCompleteW F γ cut G k pr zs ps) (hH : HallSlotsW F γ cut T2 G k pr zs ps u v' K δ0) :
    YSlotsR F γ cut T2 G (selY F γ k (clsW F γ pr zs ps)) u v' K δ0 := by
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := hBud
  intro L ω j i t hf τ hτ hne
  obtain ⟨H, hHs⟩ := hH L ω j i t hf τ hτ hne
  have hw : ∀ v : Fin (recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.length, ∃ o,
      OwnOK G (recY F γ k (clsW F γ pr zs ps) L ω j i t τ)
          ((recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.get v) o ∧
        InCompW F γ L (Reg (csW F γ ω j i τ) pr.KA (tgF F γ)
          (endS ((recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.get v) (H.side v))) o := by
    intro v
    obtain ⟨x, hx, hxr, hsel⟩ := rec_row_tagged hτ (List.get_mem _ v)
    have hnone := (selY_keep_iff F γ cut k _ hO hZ hP hT hS hSh hf hτ hne x.1).mp hsel
    have := hC L ω j i t hf τ hτ hne x hx (hGP L ω j i t hf τ hτ hne x hx) hnone (H.side v)
    rw [hxr] at this
    exact this
  choose own hown using hw
  obtain ⟨hne', htag, hdim, hD⟩ := hHs own hown
  exact ⟨mkSlotsG H own hown hne' htag hdim, distLin_mkSlotsG H own hown hne' htag hdim hD⟩

/-- **`YSlotsR` at `selY k clsW` from the named remainders.** -/
theorem ySlotsR_clsW {pr : ClsPar} {zs ps : ZsO F γ} {u v' K δ0 : ℝ} (hKA : 0 ≤ pr.KA)
    (hBud : ClsBudgets F γ cut k (clsW F γ pr zs ps)) (hGP : GradePosR F γ cut)
    (hB : PivBoxW F γ cut k pr zs ps) (hS : PivSafeW F γ cut G k pr zs ps) (hG : BoxGdR F γ pr)
    (hH : HallSlotsW F γ cut T2 G k pr zs ps u v' K δ0) :
    YSlotsR F γ cut T2 G (selY F γ k (clsW F γ pr zs ps)) u v' K δ0 :=
  ySlotsR_of_completeW hBud hGP (clsCompleteW_of hKA hB hS hG) hH

end AssemblyF

/-! ## 4. Frozen statements for the budget provers -/

section Frozen
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ)

/-- **ACT-WIN (frozen; CP2-T §4.1 L345–346 "a shell has its principal's charge on its principal cells
and zero on its end cells")**: at a surviving term, all copies of one node occurrence have the same
active set. Equivalently (`QPClsWinChk.act_rowAt_sub`) no copy's window cuts the activity of the
principal label pair: every window `winS l r` contains the principal's booking, and the pair is
diagonal off it. Route: the principal monomial is supported on the booking of its record
(an invariant of the run like `QPBXTCRows.CGood`, not yet in Lean). -/
def ActWinR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ p ∈ shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ),
          ∀ h ∈ p.2, ∀ h' ∈ p.2, act h = act h'

/-- **FOOT-ROOT (frozen; CP2-B §2, §8.3 "all relevant cores and guards lie in the region of length
`R_phys ≤ C_range n`")**: the windows of every node of a surviving term lie in a window of the root, so
the selected cores of `clsW` are those of the root footprint. -/
def FootRootR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, ∀ I ∈ x.1.wins,
          ∃ I' ∈ (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t).wins, I'.lo ≤ I.lo ∧ I.hi ≤ I'.hi

/-- **TAG-NODUP (frozen; manuscript L5378–5392: two occurrences of one shell have the same cells, which
are then repeated and contracted, so both are dense and stopped)**: at a surviving term no tag labels
two nodes. `selY` and the classes are per tag; with this they are per node occurrence. -/
def TagNodupR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ((shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ)).map Prod.fst).Nodup

variable {F γ cut}

/-- **Under ACT-WIN, thinness does not depend on the copy**: if one copy of a node occurrence is thin,
all are. -/
theorem thin_all_of_actWin (hA : ActWinR F γ cut) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0)
    {p : SInfo L × List KRow}
    (hp : p ∈ shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ)) (δ : ℝ) (n : ℕ)
    {h h' : KRow} (hh : h ∈ p.2) (hh' : h' ∈ p.2) (ht : ThinRow δ n h) : ThinRow δ n h' :=
  (thinRow_congr (hA L ω j i t hf τ hτ hne p hp h hh h' hh') δ n).mp ht

end Frozen

end QPClsWin
