import imbrie.QPBXTCCertYH
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertY
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase

/-! # QPBXTCCls · the paper's deletion classes of SEL-CERT's Y side, and completeness

Round of 2026-12-08. Log: `QP_TCCLS_log.md`. Paper: `CP2_Actual_Budget.md` (CP2-B) §§4–9, the manuscript
`imbrie-log-moment/pointwise_exponential_lioms.tex` L5361–5530 ((54)–(60)), L5687–5700 (pipeline order),
L6125–6160 ((68)), L6215–6240 ((77)); `cell_budget_text_rule.md` (BY) §§1, 3.

**§1 (pure).** Footprints, the physical prebirth test (57), thin rows (56), the maximal core `P_*`, the
assignment guards and their connected components (`Reg`: a partition of `ℤ`, proved), endpoint
components of a row, short rows (8.4). Witnesses inside a region (`InCompW`) and the paper's pivot rule
(CP2-B §8.4: a free site of the region, else the least-clock earlier birth meeting the row's active sites
in the region, `pivIn`).

**§2 (pure, proved).** Witness lemmas: a free site gives `OwnOK .free`; `pivIn` in `c.piv` and `G.safe`
gives `OwnOK .core`; the dichotomy (an active site in the region gives a free site there or a `pivIn`);
blocks of witnesses in distinct regions are disjoint.

**§3.** The classification `clsN` (pure) and `clsPaper` (at a family): priority outer, preb, zspan, thin,
`P_*`, short; small by grade (`effC`). Definitional facts.

**§4.** Completeness (`ClsComplete`, `ClsCompleteS`), its proved part (`clsCompleteS_of`) and the frozen
remainder (`GradePosR`, `PivBoxR`, `PivSafeR`, `BoxGdR`).

**§5.** Assembly: `YSlotsR` at `selY kT clsPaper` (`ySlotsR_clsPaper`), and the field `sel_cert`
(`selCertField_cls`).

**§6.** Sanity: a one-row record.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop

namespace QPBXTCCls

open CLEx QPBXTCSel QPBXTCCert QPBXTCCertP QPBXTCCertY QPBXTCCertYC QUY2Erase

/-! ## 1. Pure objects -/

section Pure
variable {L : ℕ}

/-- `x` is a site of the interval `I`. -/
def InIv (I : PP.Iv) (x : ℤ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

/-- **The declared footprint of a node** (the record's version of CP2-B's `I_h`, "complete shell footprint
and paid connectors", L5439): the sites of its row windows. The paper's `I_h` is the shell footprint plus
paid connectors, whose leaves lie in the booking iv ⊆ window hull (QRL6V2C2 clause GC, `QRM7.book_sub_wins`);
the contact sites `ctx` (all touching atoms) over-approximated it. Re-frozen 2026-12-09 (Michael):
window-only. -/
def FootN (σ : SInfo L) (x : ℤ) : Prop :=
  ∃ I ∈ σ.wins, InIv I x

/-- The cell sites of a birth that the record sees: its guard `S` and its quantum interval `B` (both lie
in the current cell of the birth). -/
def InCell (b : PX.FH.BirthRec) (x : ℤ) : Prop := InIv b.S x ∨ InIv b.B x

/-- **Prebirth (57), physical form**: some birth of the history, not before the node's clock, has a cell
site in the node's footprint. (CP2-B §6: `t_h < b(P)` and `π I_h` meets `W_P`; physical meeting implies
projected meeting, so this set is contained in the paper's.) -/
def PrebN (H : List PX.FH.BirthRec) (σ : SInfo L) : Prop :=
  ∃ b ∈ H, σ.clock ≤ b.k ∧ ∃ x, FootN σ x ∧ InCell b x

/-- The length of the hull of a row's active sites (`0` if empty). -/
def hullLen (h : KRow) : ℤ :=
  if hn : (act h).Nonempty then (act h).max' hn - (act h).min' hn else 0

/-- **Thin row (56)**: empty active set, or active hull shorter than `δ n` (paper: `δ = 1/(4C_θ)`, projected
length; here physical length in sites, which is at least the projected one). -/
def ThinRow (δ : ℝ) (n : ℕ) (h : KRow) : Prop := act h = ∅ ∨ ((hullLen h : ℤ) : ℝ) < δ * n

/-- **The maximal core** (CP2-B §8, L5481): the birth of largest clock among the births whose cell meets
the root's footprint. -/
def pstarOf (H : List PX.FH.BirthRec) : Option (SInfo L) → Option PX.FH.BirthRec
  | none => none
  | some ρ => (H.filter fun b => decide (∃ x, FootN ρ x ∧ InCell b x)).argmax (·.k)

/-- **`P_*` deletion** (CP2-B §8, §9): the node's footprint meets the cell of the maximal core. -/
def PstarN (H : List PX.FH.BirthRec) (rt : Option (SInfo L)) (σ : SInfo L) : Prop :=
  ∃ b ∈ pstarOf H rt, ∃ x, FootN σ x ∧ InCell b x

/-- The cores of the assignment components: the births other than the maximal core. -/
def coresOf (H : List PX.FH.BirthRec) (bs : Option PX.FH.BirthRec) : List PX.FH.BirthRec :=
  H.filter fun b => decide (bs ≠ some b)

/-- **The assignment guard** of a core: radius `K_A m` about its quantum interval, `m = tg b` its tag. -/
def Gd (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (b : PX.FH.BirthRec) (x : ℤ) : Prop :=
  (b.B.lo : ℝ) - KA * tg b ≤ x ∧ (x : ℝ) ≤ b.B.hi + KA * tg b

/-- Two cores of `cs` with overlapping guards. -/
def Lk (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (b b' : PX.FH.BirthRec) : Prop :=
  b ∈ cs ∧ b' ∈ cs ∧ ∃ x, Gd KA tg b x ∧ Gd KA tg b' x

/-- Same assignment component. -/
def Conn (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) : PX.FH.BirthRec → PX.FH.BirthRec → Prop :=
  Relation.EqvGen (Lk cs KA tg)

/-- `x` lies in some guard. -/
def InG (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (x : ℤ) : Prop :=
  ∃ b ∈ cs, Gd KA tg b x

/-- **The component of a site** (CP2-B §8, BY 3.1): the union of the guards of the assignment component
containing `x`, or the ordinary singleton `{x}`. -/
def Reg (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (x : ℤ) : Set ℤ :=
  if InG cs KA tg x then {y | ∃ b ∈ cs, ∃ b' ∈ cs, Gd KA tg b x ∧ Conn cs KA tg b b' ∧ Gd KA tg b' y}
  else {x}

/-- **The endpoint of a row on a side** (`false` left, `true` right): the extreme active site. -/
def endS (h : KRow) (s : Bool) : ℤ :=
  if hn : (act h).Nonempty then (if s then (act h).max' hn else (act h).min' hn) else h.I.lo

/-- **Short row (8.4)**: an active endpoint lies in a tagged component `U` and `n ≤ T₀ M_U^{p'}` (as
`∃ b' ∈ U, n ≤ T₀ m_{b'}^{p'}`, equivalent since `M_U` is attained). -/
def ShortRow (cs : List PX.FH.BirthRec) (KA T0 p' : ℝ) (tg : PX.FH.BirthRec → ℕ) (n : ℕ) (h : KRow) :
    Prop :=
  (act h).Nonempty ∧ ∃ s : Bool, ∃ b ∈ cs, ∃ b' ∈ cs, Gd KA tg b (endS h s) ∧ Conn cs KA tg b b' ∧
    (n : ℝ) ≤ T0 * (tg b' : ℝ) ^ p'

/-- The rows of node `σ` in a tagged row list. -/
def rowsAt (tl : List (SInfo L × KRow)) (σ : SInfo L) : List KRow :=
  (tl.filter fun x => decide (x.1 = σ)).map Prod.snd

/-- A free site of row `h` (the free clause of `OwnOK`): active, in no earlier quantum interval. -/
def FreeAt (c : T2Class) (h : KRow) (s : ℤ) : Prop :=
  s ∈ act h ∧ ∀ b ∈ c.hist, b.k < h.t → ¬ InQ b s

/-- A pivot candidate in region `R`: an earlier birth whose quantum interval meets an active site in `R`. -/
def CandIn (h : KRow) (R : Set ℤ) (b : PX.FH.BirthRec) : Prop :=
  b.k < h.t ∧ ∃ y ∈ act h, y ∈ R ∧ InQ b y

/-- **The paper's core pivot in region `R`** (CP2-B §8.4: the changed core of least tag; tags increase with
the clock): a candidate of least clock. -/
def pivIn (c : T2Class) (h : KRow) (R : Set ℤ) : Option PX.FH.BirthRec :=
  (c.hist.filter fun b => decide (CandIn h R b)).argmin (·.k)

/-- **A witness inside region `R`**: its free site, or the whole birth box of its core. -/
def InCompW (F : RuleFam) (γ : ℝ) (L : ℕ) (R : Set ℤ) : OwnW → Prop
  | .free s => s ∈ R
  | .core b => ∀ x ∈ QUBxRowsRef.bbox F γ L b.k b.S, x ∈ R

end Pure

/-! ## 2. Proved facts about the pure objects -/

section PureFacts
variable {L : ℕ} {cs : List PX.FH.BirthRec} {KA : ℝ} {tg : PX.FH.BirthRec → ℕ}

theorem conn_of_gd {b b' : PX.FH.BirthRec} (hb : b ∈ cs) (hb' : b' ∈ cs) {x : ℤ} (h1 : Gd KA tg b x)
    (h2 : Gd KA tg b' x) : Conn cs KA tg b b' :=
  Relation.EqvGen.rel _ _ ⟨hb, hb', x, h1, h2⟩

theorem mem_reg_self (x : ℤ) : x ∈ Reg cs KA tg x := by
  unfold Reg
  split_ifs with h
  · obtain ⟨b, hb, hx⟩ := h
    exact ⟨b, hb, b, hb, hx, Relation.EqvGen.refl _, hx⟩
  · rfl

/-- **Components partition `ℤ`**: if `y` lies in the component of `x`, the two components coincide. -/
theorem reg_eq_of_mem {x y : ℤ} (hy : y ∈ Reg cs KA tg x) : Reg cs KA tg y = Reg cs KA tg x := by
  unfold Reg at hy
  split_ifs at hy with hx
  · obtain ⟨b, hb, b', hb', hbx, hbb', hb'y⟩ := hy
    have hy' : InG cs KA tg y := ⟨b', hb', hb'y⟩
    unfold Reg
    simp only [hy', hx, ↓reduceIte]
    ext w
    show (∃ c ∈ cs, ∃ c' ∈ cs, Gd KA tg c y ∧ Conn cs KA tg c c' ∧ Gd KA tg c' w) ↔
      ∃ d ∈ cs, ∃ d' ∈ cs, Gd KA tg d x ∧ Conn cs KA tg d d' ∧ Gd KA tg d' w
    constructor
    · rintro ⟨c, hc, c', hc', hcy, hcc', hc'w⟩
      have h1 : Conn cs KA tg b' c := conn_of_gd hb' hc hb'y hcy
      exact ⟨b, hb, c', hc', hbx, hbb'.trans _ _ _ (h1.trans _ _ _ hcc'), hc'w⟩
    · rintro ⟨d, hd, d', hd', hdx, hdd', hd'w⟩
      have h1 : Conn cs KA tg b d := conn_of_gd hb hd hbx hdx
      exact ⟨b', hb', d', hd', hb'y, (hbb'.symm _ _).trans _ _ _ (h1.trans _ _ _ hdd'), hd'w⟩
  · rw [Set.mem_singleton_iff] at hy
    rw [hy]

/-- **Distinct components are disjoint.** -/
theorem reg_disj {x x' y : ℤ} (hne : Reg cs KA tg x ≠ Reg cs KA tg x') (hy : y ∈ Reg cs KA tg x) :
    y ∉ Reg cs KA tg x' := fun hy' => hne ((reg_eq_of_mem hy).symm.trans (reg_eq_of_mem hy'))

/-- The guard of a core meeting a component lies in it. -/
theorem gd_sub_reg {b : PX.FH.BirthRec} (hb : b ∈ cs) {x y : ℤ} (hy : y ∈ Reg cs KA tg x)
    (hby : Gd KA tg b y) {z : ℤ} (hz : Gd KA tg b z) : z ∈ Reg cs KA tg x := by
  rw [← reg_eq_of_mem hy]
  have hG : InG cs KA tg y := ⟨b, hb, hby⟩
  unfold Reg
  simp only [hG, ↓reduceIte]
  exact ⟨b, hb, b, hb, hby, Relation.EqvGen.refl _, hz⟩

theorem gd_of_inQ (hKA : 0 ≤ KA) {b : PX.FH.BirthRec} {y : ℤ} (h : InQ b y) : Gd KA tg b y := by
  have h0 : 0 ≤ KA * (tg b : ℝ) := mul_nonneg hKA (Nat.cast_nonneg _)
  obtain ⟨h1, h2⟩ := h
  have h1' : (b.B.lo : ℝ) ≤ y := by exact_mod_cast h1
  have h2' : (y : ℝ) ≤ b.B.hi := by exact_mod_cast h2
  exact ⟨by linarith, by linarith⟩

theorem act_inIv {h : KRow} {x : ℤ} (hx : x ∈ act h) : InIv h.I x := by
  unfold act at hx
  exact (Finset.mem_filter.mp hx).2

theorem endS_mem {h : KRow} (hn : (act h).Nonempty) (s : Bool) : endS h s ∈ act h := by
  unfold endS
  simp only [hn, ↓reduceDIte]
  cases s
  · exact Finset.min'_mem _ hn
  · exact Finset.max'_mem _ hn

theorem act_ne_of_not_thin {δ : ℝ} {n : ℕ} {h : KRow} (hh : ¬ ThinRow δ n h) : (act h).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  exact fun he => hh (Or.inl he)

/-- **Free witness (definitional)**: `FreeAt` is the free clause of `OwnOK`. -/
theorem ownOK_free_iff (G : DRGeoP) (c : T2Class) (h : KRow) (s : ℤ) :
    OwnOK G c h (.free s) ↔ FreeAt c h s := Iff.rfl

theorem pivIn_spec {c : T2Class} {h : KRow} {R : Set ℤ} {b : PX.FH.BirthRec} (hp : pivIn c h R = some b) :
    b ∈ c.hist ∧ CandIn h R b ∧ ∀ b' ∈ c.hist, CandIn h R b' → b.k ≤ b'.k := by
  have hm : b ∈ c.hist.filter (fun b => decide (CandIn h R b)) := List.argmin_mem hp
  rw [List.mem_filter, decide_eq_true_iff] at hm
  refine ⟨hm.1, hm.2, fun b' hb' hc => ?_⟩
  have h1 : b' ∈ c.hist.filter (fun b => decide (CandIn h R b)) := by
    rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hb', hc⟩
  exact not_lt.mp (List.not_lt_of_mem_argmin h1 hp)

/-- **Core witness**: the paper's pivot, recorded (`∈ c.piv`) and safe, is an `OwnOK` witness. -/
theorem ownOK_core_of_pivIn {G : DRGeoP} {c : T2Class} {h : KRow} {R : Set ℤ} {b : PX.FH.BirthRec}
    (hp : pivIn c h R = some b) (hpiv : b ∈ c.piv) (hs : G.safe c h b) : OwnOK G c h (.core b) := by
  obtain ⟨-, ⟨hk, y, hy, -, hq⟩, -⟩ := pivIn_spec hp
  exact ⟨hpiv, hk, ⟨y, hy, hq⟩, hs⟩

/-- **The dichotomy** (CP2-B §8.4 "if a never-quantum site … changes …; otherwise a core label changes"):
an active site in region `R` gives a free site in `R` or a paper pivot `pivIn`. -/
theorem free_or_pivIn {c : T2Class} {h : KRow} {R : Set ℤ} {x : ℤ} (hx : x ∈ act h) (hxR : x ∈ R) :
    (∃ s ∈ R, FreeAt c h s) ∨ ∃ b, pivIn c h R = some b := by
  by_cases hf : FreeAt c h x
  · exact Or.inl ⟨x, hxR, hf⟩
  · right
    have : ∃ b ∈ c.hist, b.k < h.t ∧ InQ b x := by
      by_contra hn
      exact hf ⟨hx, fun b hb hk hq => hn ⟨b, hb, hk, hq⟩⟩
    obtain ⟨b, hb, hk, hq⟩ := this
    have hne : c.hist.filter (fun b => decide (CandIn h R b)) ≠ [] := by
      intro he
      have : b ∈ c.hist.filter (fun b => decide (CandIn h R b)) := by
        rw [List.mem_filter, decide_eq_true_iff]; exact ⟨hb, hk, x, hx, hxR, hq⟩
      rw [he] at this; simp at this
    rcases hp : pivIn c h R with _ | b'
    · exact absurd (List.argmin_eq_none.mp hp) hne
    · exact ⟨b', rfl⟩

/-- **Sided witness existence (row level)**: an active site in `R`; the paper pivot in `R` (if any) recorded,
safe and with its box in `R`. Then there is an `OwnOK` witness inside `R`. -/
theorem exists_own_in (F : RuleFam) (γ : ℝ) {G : DRGeoP} {c : T2Class} {h : KRow} {R : Set ℤ} {x : ℤ}
    (hx : x ∈ act h) (hxR : x ∈ R)
    (hcore : ∀ b, pivIn c h R = some b → b ∈ c.piv ∧ G.safe c h b ∧ InCompW F γ L R (.core b)) :
    ∃ o, OwnOK G c h o ∧ InCompW F γ L R o := by
  rcases free_or_pivIn (c := c) hx hxR with ⟨s, hsR, hs⟩ | ⟨b, hb⟩
  · exact ⟨.free s, hs, hsR⟩
  · obtain ⟨h1, h2, h3⟩ := hcore b hb
    exact ⟨.core b, ownOK_core_of_pivIn hb h1 h2, h3⟩

/-- The sites of a birth box are nonnegative (the box is clipped at `0`). -/
theorem bbox_nonnegC (F : RuleFam) (γ : ℝ) (k : ℕ) (S : PP.Iv) {x : ℤ}
    (hx : x ∈ QUBxRowsRef.bbox F γ L k S) : 0 ≤ x := by
  unfold QUBxRowsRef.bbox I1WRun.boxS at hx
  simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc] at hx
  rw [QPKeys.boxOf_lo] at hx
  have := le_max_right ((S.lo : ℤ) - ((F.bp.Kcmp * (F.P γ).a (k + 1) +
    (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3) : ℕ) : ℤ)) 0
  omega

/-- A block coordinate's region site: the coordinate's own site, or site `0` for the left boundary bond
`(−1, 2)` of a core block (repair R1). -/
theorem inBlk_site (F : RuleFam) (γ : ℝ) {e : CD.Key} {R : Set ℤ} {o : OwnW} (ho : InCompW F γ L R o)
    (k : crd (QuC e)) (h : InBlk F γ L o k) :
    (k.1 ≠ ((-1 : ℤ), 2) → k.1.1 ∈ R) ∧ (k.1 = ((-1 : ℤ), 2) → (0 : ℤ) ∈ R) := by
  cases o with
  | free s =>
      have hs : k.1 = (s, 0) := h
      refine ⟨fun _ => by rw [hs]; exact ho, fun hE => ?_⟩
      rw [hE] at hs
      simp at hs
  | core b =>
      rcases h with h | ⟨hE, h0⟩
      · refine ⟨fun _ => ho _ h, fun hE => ?_⟩
        have := bbox_nonnegC F γ b.k b.S h
        rw [hE] at this
        norm_num at this
      · exact ⟨fun hn => absurd hE hn, fun _ => ho _ h0⟩

/-- **Blocks of witnesses in disjoint regions are disjoint** (the `disj` field of `SlotsG`). -/
theorem inBlk_sep (F : RuleFam) (γ : ℝ) {e : CD.Key} {R R' : Set ℤ} (hRR : ∀ y, y ∈ R → y ∉ R')
    {o o' : OwnW} (ho : InCompW F γ L R o) (ho' : InCompW F γ L R' o') (k : crd (QuC e)) :
    InBlk F γ L o k → ¬ InBlk F γ L o' k := by
  intro h1 h2
  have s1 := inBlk_site F γ ho k h1
  have s2 := inBlk_site F γ ho' k h2
  by_cases hE : k.1 = ((-1 : ℤ), 2)
  · exact hRR _ (s1.2 hE) (s2.2 hE)
  · exact hRR _ (s1.1 hE) (s2.1 hE)

end PureFacts

/-! ## 3. The classification -/

section Cls
variable {L : ℕ}

/-- The parameters of the geometric classes: thin ratio `δ` (paper `1/(4C_θ)`), assignment radius `K_A`,
short threshold `T₀ ≥ max(1, 16K_A/δ)` and exponent `1 < p' < p_geo` (CP2-B (8.2)–(8.4)). -/
structure ClsPar where
  δ : ℝ
  KA : ℝ
  T0 : ℝ
  p' : ℝ

/-- **The classification of a node** (pure). Charging priority: outer, prebirth (57), zero span (55),
thin (56), `P_*`, short (8.4); a node in several sets is charged once, to the first (CP2-B §5 last
paragraph: (57) is charged before (55); L5687–5700: thin, then `P_*`, then short). Small is decided by
the grade (`effC`), before all of these. `zs`: the zero-span test (not computable from the record). -/
def clsN (H : List PX.FH.BirthRec) (rt : Option (SInfo L)) (rs : List KRow) (zs : Prop) (pr : ClsPar)
    (tg : PX.FH.BirthRec → ℕ) (σ : SInfo L) : Option Del :=
  if rt = some σ then some .outer
  else if PrebN H σ then some .preb
  else if zs then some .zspan
  else if ∃ h ∈ rs, ThinRow pr.δ σ.grade h then some .thin
  else if PstarN H rt σ then some .pstar
  else if ∃ h ∈ rs, ShortRow (coresOf H (pstarOf H rt)) pr.KA pr.T0 pr.p' tg σ.grade h then some .short
  else none

variable {H : List PX.FH.BirthRec} {rt : Option (SInfo L)} {rs : List KRow} {zs : Prop} {pr : ClsPar}
  {tg : PX.FH.BirthRec → ℕ} {σ : SInfo L}

/-- `clsN` never says `small` (small is the grade's business). -/
theorem clsN_ne_small : clsN H rt rs zs pr tg σ ≠ some .small := by
  unfold clsN
  split_ifs <;> simp

/-- Outer is exactly the root node. -/
theorem clsN_outer_iff : clsN H rt rs zs pr tg σ = some .outer ↔ rt = some σ := by
  unfold clsN
  split_ifs with h1 <;> simp [h1]

/-- **An unclassified node** passes every test. -/
theorem clsN_none_iff : clsN H rt rs zs pr tg σ = none ↔
    rt ≠ some σ ∧ ¬ PrebN H σ ∧ ¬ zs ∧ (∀ h ∈ rs, ¬ ThinRow pr.δ σ.grade h) ∧ ¬ PstarN H rt σ ∧
      ∀ h ∈ rs, ¬ ShortRow (coresOf H (pstarOf H rt)) pr.KA pr.T0 pr.p' tg σ.grade h := by
  unfold clsN
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp only [false_iff]; intro hc; obtain ⟨h, hh, ht⟩ := h4; exact hc.2.2.2.1 h hh ht
  · simp [h5]
  · simp only [false_iff]; intro hc; obtain ⟨h, hh, ht⟩ := h6; exact hc.2.2.2.2.2 h hh ht
  · simp only [true_iff]
    refine ⟨h1, h2, h3, fun h hh ht => h4 ⟨h, hh, ht⟩, h5, fun h hh ht => h6 ⟨h, hh, ht⟩⟩

/-- Membership in `rowsAt`. -/
theorem mem_rowsAt {tl : List (SInfo L × KRow)} {x : SInfo L × KRow} (hx : x ∈ tl) : x.2 ∈ rowsAt tl x.1 :=
  List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩, rfl⟩

/-- **Stability from (57)** (CP2-B §6): at a node that is not prebirth, every birth whose cell meets the
footprint is older than the node's clock. So the record's free sites (no earlier quantum interval) are
the paper's never-quantum sites, on the footprint. -/
theorem stable_of_not_preb (hp : ¬ PrebN H σ) {b : PX.FH.BirthRec} (hb : b ∈ H) {x : ℤ} (hx : FootN σ x)
    (hc : InCell b x) : b.k < σ.clock := by
  by_contra hk
  exact hp ⟨b, hb, not_lt.mp hk, x, hx, hc⟩

end Cls

section Family
variable (F : RuleFam) (γ : ℝ)

/-- A zero-span oracle (CP2-B §5, (55)): per shell, term and node, whether the node is an older row met by
the active coordinate of a later maximal zero-span child. Not computable from the record (it needs the
repeated-cell set `O` of the principal tree's leaf occurrences). -/
abbrev ZsO : Type :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), CLEx L → SInfo L → Prop

/-- The tag of a birth, `a_{k+1}`. -/
def tgF (b : PX.FH.BirthRec) : ℕ := (F.P γ).a (b.k + 1)

/-- The local history of a shell. -/
abbrev histF (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : List PX.FH.BirthRec :=
  locHist F γ L ω j (key F γ ω L j i)

/-- The cores of the assignment components at a term (the history without its maximal core). -/
abbrev csF {L : ℕ} (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (τ : CLEx L) : List PX.FH.BirthRec :=
  coresOf (histF F γ L ω j i) (pstarOf (histF F γ L ω j i) (topInfo (toL τ)))

/-- **The paper's classification `clsPaper`** (a `YClassR`). -/
def clsPaper (pr : ClsPar) (zs : ZsO F γ) : YClassR F γ := fun L ω j i t τ σ =>
  clsN (histF F γ L ω j i) (topInfo (toL τ)) (rowsAt (tagF (F := F) (γ := γ) ω τ) σ) (zs L ω j i t τ σ) pr
    (tgF F γ) σ

/-- The endpoint component of a row on a side, at a term. -/
abbrev regF (pr : ClsPar) {L : ℕ} (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (τ : CLEx L)
    (h : KRow) (s : Bool) : Set ℤ :=
  Reg (csF F γ ω j i τ) pr.KA (tgF F γ) (endS h s)

/-- The record of a term under the selection `selY k cls`. -/
abbrev recY (k : YConsts) (cls : YClassR F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : T2Class :=
  recC F γ L ω j i (fun _ => true) (selY F γ k cls L ω j i t τ) τ

variable {F γ}

/-- `clsPaper` never says small, so `effF` is `small` exactly on grades `1..n₀`. -/
theorem effF_clsPaper_none {k : YConsts} {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} {σ : SInfo L}
    (hg : 1 ≤ σ.grade) (h : effF (i := i) (t := t) k (clsPaper F γ pr zs) τ σ = none) :
    k.n0 < σ.grade ∧ clsPaper F γ pr zs L ω j i t τ σ = none := by
  have hs : clsPaper F γ pr zs L ω j i t τ σ ≠ some .small := clsN_ne_small
  change effC k (clsPaper F γ pr zs L ω j i t τ σ) σ = none at h
  unfold effC at h
  have h0 : σ.grade ≠ 0 := by omega
  by_cases h1 : σ.grade ≤ k.n0
  · simp [h0, h1] at h
  · simp only [h0, h1, hs, ↓reduceIte] at h
    exact ⟨by omega, h⟩

/-- The rows of the tagged list: clock `σ.clock`, window one of `σ.wins`. -/
theorem tagged_spec {L : ℕ} {plusAt : ℕ → Config L} {val : KRow → ℝ} {τ : LEx L} {x : SInfo L × KRow}
    (hx : x ∈ tagged plusAt val τ) : x.2.t = x.1.clock ∧ x.2.I ∈ x.1.wins := by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
  obtain ⟨z, z', hz⟩ := shellRows_form plusAt val τ p hp
  rw [hz] at hh
  exact QPBXTCRows.krows_spec p.1 plusAt z z' h (QPBXTCRows.mem_mtrans val _ h hh)

/-- An active site of a tagged row lies in its node's footprint. -/
theorem foot_of_act {L : ℕ} {plusAt : ℕ → Config L} {val : KRow → ℝ} {τ : LEx L} {x : SInfo L × KRow}
    (hx : x ∈ tagged plusAt val τ) {y : ℤ} (hy : y ∈ act x.2) : FootN x.1 y :=
  ⟨x.2.I, (tagged_spec hx).2, act_inIv hy⟩

/-- **The recorded pivots at `pv = true` are the box-admissible births of the local history.** -/
theorem mem_piv_recC {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {keep : SInfo L → Bool}
    {τ : CLEx L} {b : PX.FH.BirthRec} :
    b ∈ (recC F γ L ω j i (fun _ => true) keep τ).piv ↔
      b ∈ histF F γ L ω j i ∧ QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b := by
  have hp := QUBxRowsRef.recSt_piv F γ L ω j i (codeOfC F γ L ω j i (fun _ => true) keep τ)
  change b ∈ (QPBX.recSt F γ L ω j i (codeOfC F γ L ω j i (fun _ => true) keep τ)).piv ↔ _
  rw [hp]
  change b ∈ (locHist F γ L ω j (key F γ ω L j i)).filter (QPBXY.pivOf F γ L ω j i fun _ => true) ↔ _
  simp [QPBXY.pivOf]

/-- The history of the record is the local history. -/
theorem hist_recC {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {keep : SInfo L → Bool}
    {τ : CLEx L} : (recC F γ L ω j i (fun _ => true) keep τ).hist = histF F γ L ω j i :=
  QUBxRowsRef.recSt_hist F γ L ω j i _

end Family

/-! ### Budgets are monotone under shrinking a class -/

section Mono
variable {L : ℕ}

/-- **Budget monotonicity**: if every node of class `d` under `e` has class `d` under `e'`, the budget
clause of `d` at `e'` implies the one at `e`. So a classification whose class-`d` set is contained in the
paper's (the physical forms of (57), (56), `P_*` here) inherits the paper's budget for `d`. -/
theorem guard_mono {k : YConsts} {n : ℕ} {tl : List (SInfo L × KRow)} {e e' : SInfo L → Option Del}
    {d : Del} (hsub : ∀ σ, e σ = some d → e' σ = some d) : Guard k n tl e' d → Guard k n tl e d := by
  have hS : clsSet tl e d ⊆ clsSet tl e' d := fun i hi => by
    simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hsub _ hi
  have hply : ∀ {P0 : ℕ} {B : ℝ}, Nonempty (PlyCert (clsSet tl e' d) (gr tl) P0 B n) →
      Nonempty (PlyCert (clsSet tl e d) (gr tl) P0 B n) := fun ⟨Y⟩ =>
    ⟨plyComap Y _ _ id Function.injective_id (fun i hi => hS hi) (fun _ _ => rfl)⟩
  cases d with
  | outer => exact fun ⟨h1, h2⟩ => ⟨(Finset.card_le_card hS).trans h1, fun i hi => h2 i (hS hi)⟩
  | small => exact fun _ => trivial
  | zspan => exact hply
  | preb => exact hply
  | thin => exact hply
  | pstar => exact hply
  | short =>
      intro h
      refine le_trans ?_ h
      exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => Nat.cast_nonneg _

end Mono

/-! ## 4. Completeness -/

section Complete
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (G : DRGeoP) (k : YConsts)

/-- **`ClsComplete`**: every row of a node that `selY k cls` keeps by classification (positive grade, no
effective class) has an own-block witness (`OwnOK`) in the record. -/
def ClsComplete (cls : YClassR F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, 1 ≤ x.1.grade → effF (i := i) (t := t) k cls τ x.1 = none →
          ∃ o, OwnOK G (recY F γ k cls L ω j i t τ) x.2 o

/-- **`ClsCompleteS`** (sided; CP2-B §8.4, BY 3.7): at `clsPaper`, every such row has, at each of its two
endpoint components, an `OwnOK` witness inside that component. -/
def ClsCompleteS (pr : ClsPar) (zs : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, 1 ≤ x.1.grade →
          effF (i := i) (t := t) k (clsPaper F γ pr zs) τ x.1 = none → ∀ s : Bool,
            ∃ o, OwnOK G (recY F γ k (clsPaper F γ pr zs) L ω j i t τ) x.2 o ∧
              InCompW F γ L (regF F γ pr ω j i τ x.2 s) o

theorem clsComplete_of_S {pr : ClsPar} {zs : ZsO F γ} (h : ClsCompleteS F γ cut G k pr zs) :
    ClsComplete F γ cut G k (clsPaper F γ pr zs) := by
  intro L ω j i t hf τ hτ hne x hx hg he
  obtain ⟨o, ho, -⟩ := h L ω j i t hf τ hτ hne x hx hg he false
  exact ⟨o, ho⟩

/-- **The budget clauses at a classification** (the six frozen clauses of `QPBXTCCertYC`). -/
def ClsBudgets (cls : YClassR F γ) : Prop :=
  BudOuterR F γ cut k cls ∧ BudZspanR F γ cut k cls ∧ BudPrebR F γ cut k cls ∧ BudThinR F γ cut k cls ∧
    BudPstarR F γ cut k cls ∧ BudShortR F γ cut k cls

/-- **GRADE-POS (frozen; the plan's risk 7; paper: every row has cost `n_h ≥ 1`, L5368)**: every node of a
surviving term of a capped shell has positive grade. -/
def GradePosR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 → ∀ x ∈ tagF (F := F) (γ := γ) ω τ, 1 ≤ x.1.grade

/-- **PIV-BOX (frozen; the plan's Q-B2, not in the paper)**: the paper pivot `pivIn` of an unclassified row
at either endpoint component is box-admissible (`BoxOK`: its birth box lies in `Q`), hence recorded. -/
def PivBoxR (pr : ClsPar) (zs : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, clsPaper F γ pr zs L ω j i t τ x.1 = none → ∀ (s : Bool) b,
          pivIn (recY F γ k (clsPaper F γ pr zs) L ω j i t τ) x.2 (regF F γ pr ω j i τ x.2 s) = some b →
            QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b

/-- **PIV-SAFE (frozen; manuscript (68), L6131–6145; CP2-B §8.4 "the CP safe-pivot lemma applies to the
chosen least changed core")**: the paper pivot of an unclassified row is `G.safe`. -/
def PivSafeR (pr : ClsPar) (zs : ZsO F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, clsPaper F γ pr zs L ω j i t τ x.1 = none → ∀ (s : Bool) b,
          pivIn (recY F γ k (clsPaper F γ pr zs) L ω j i t τ) x.2 (regF F γ pr ω j i τ x.2 s) = some b →
            G.safe (recY F γ k (clsPaper F γ pr zs) L ω j i t τ) x.2 b

/-- **BOX-IN-GUARD (frozen; a choice of `K_A`; CP2-B §8.4 L667 "its complete birth box lies inside its own
assignment guard", manuscript L6131 "choose assignment guards larger than … all complete birth parameter
boxes")**: every birth box of the local history lies in the birth's assignment guard. -/
def BoxGdR (pr : ClsPar) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx), ∀ b ∈ histF F γ L ω j i,
    ∀ x ∈ QUBxRowsRef.bbox F γ L b.k b.S, Gd pr.KA (tgF F γ) b x

variable {F γ cut G k}

/-- **Completeness, proved part**: at `clsPaper`, `ClsCompleteS` follows from `K_A ≥ 0` and the three frozen
pivot statements. Proved here: an unclassified row is not thin, so its endpoints are active and lie in
their components; a free site there is a witness; otherwise `pivIn` exists, is a core of the components
(not the maximal core, since the node is not `P_*`), and its box lies in the component (BOX-IN-GUARD). -/
theorem clsCompleteS_of {pr : ClsPar} {zs : ZsO F γ} (hKA : 0 ≤ pr.KA) (hB : PivBoxR F γ cut k pr zs)
    (hS : PivSafeR F γ cut G k pr zs) (hG : BoxGdR F γ pr) : ClsCompleteS F γ cut G k pr zs := by
  intro L ω j i t hf τ hτ hne x hx hg he s
  obtain ⟨-, hn⟩ := effF_clsPaper_none hg he
  have hn' := hn
  change clsN _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, hpst, -⟩ := clsN_none_iff.mp hn'
  have hact : (act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  refine exists_own_in F γ (endS_mem hact s) (mem_reg_self _) fun b hb => ?_
  have hsp := pivIn_spec hb
  rw [hist_recC] at hsp
  obtain ⟨hbH, ⟨-, y, hy, hyR, hq⟩, -⟩ := hsp
  refine ⟨mem_piv_recC.mpr ⟨hbH, hB L ω j i t hf τ hτ hne x hx hn s b hb⟩,
    hS L ω j i t hf τ hτ hne x hx hn s b hb, fun z hz => ?_⟩
  have hcs : b ∈ csF F γ ω j i τ := by
    refine List.mem_filter.mpr ⟨hbH, decide_eq_true fun hbs => hpst ⟨b, hbs, y, ?_, Or.inr hq⟩⟩
    exact foot_of_act hx hy
  exact gd_sub_reg hcs hyR (gd_of_inQ hKA hq) (hG L ω j i b hbH z hz)

end Complete

/-! ## 5. Assembly -/

section Assembly
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {G : DRGeoP}

/-- **Hall data at the components** (CP2-B §8.2 (8.3), BY 3.6, manuscript (60)): at most `G_H` groups, a
side per row, positions injective per group, and distinct assigned components within a group. -/
structure HallD (T : T2Par) (F : RuleFam) (γ : ℝ) (c : T2Class) (cs : List PX.FH.BirthRec) (KA : ℝ)
    (tg : PX.FH.BirthRec → ℕ) where
  D : ℕ
  D_pos : 0 < D
  D_le : D ≤ (kOf T F γ).GH
  side : Fin c.rows.length → Bool
  grp : Fin c.rows.length → Fin D
  pos : Fin c.rows.length → ℕ
  pos_inj : ∀ v k, grp v = grp k → pos v = pos k → v = k
  sep : ∀ v w, grp v = grp w → v ≠ w →
    Reg cs KA tg (endS (c.rows.get v) (side v)) ≠ Reg cs KA tg (endS (c.rows.get w) (side w))

variable {cs : List PX.FH.BirthRec} {KA : ℝ} {tg : PX.FH.BirthRec → ℕ}

/-- Admissible witnesses for Hall data: `OwnOK` and inside the assigned component. -/
def OwnAdm (F : RuleFam) (γ : ℝ) (L : ℕ) (G : DRGeoP) (H : HallD T F γ c cs KA tg) (own : Fin c.rows.length → OwnW) :
    Prop :=
  ∀ v, OwnOK G c (c.rows.get v) (own v) ∧
    InCompW F γ L (Reg cs KA tg (endS (c.rows.get v) (H.side v))) (own v)

/-- **Structural slots from Hall data and admissible witnesses** (`disj` proved from the partition into
components). -/
def mkSlotsG (H : HallD T F γ c cs KA tg) (own : Fin c.rows.length → OwnW) (ha : OwnAdm F γ L G H own)
    (hne : ∀ v, (blkS F γ L e (own v)).Nonempty)
    (htag : ((∑ v, tagW F γ (own v) : ℕ) : ℝ) ≤ (kOf T F γ).Csig * n)
    (hdim : ∀ v, ((blkS F γ L e (own v)).card : ℝ) ≤ (kOf T F γ).CR * max 1 (tagW F γ (own v) : ℝ)) :
    SlotsG T F γ L e n c G where
  D := H.D
  D_pos := H.D_pos
  D_le := H.D_le
  grp := H.grp
  pos := H.pos
  pos_inj := H.pos_inj
  own := own
  own_ok := fun v => (ha v).1
  blk_ne := hne
  disj := fun v w hg hvw k =>
    inBlk_sep F γ (fun _ hy => reg_disj (H.sep v w hg hvw) hy) (ha v).2 (ha w).2 k
  tags := htag
  dims := hdim

/-- The tag sum strictly between `v` and `k` in `v`'s group, for Hall data and witnesses. -/
def midH (F : RuleFam) (γ : ℝ) (H : HallD T F γ c cs KA tg) (own : Fin c.rows.length → OwnW)
    (v k : Fin c.rows.length) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => H.grp l = H.grp v ∧ H.pos v < H.pos l ∧ H.pos l < H.pos k),
    (tagW F γ (own l) : ℝ)

/-- **DIST (input; KC (3.9) = BW/manuscript (77), plus the free spacing `δ₀`)** for Hall data and
witnesses: the same formula as `SlotsG.DistLin`. -/
def DistLinH (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (G : DRGeoP) (H : HallD T F γ c cs KA tg)
    (own : Fin c.rows.length → OwnW) (u v' K δ0 : ℝ) : Prop :=
  ∀ v k, H.grp k = H.grp v → H.pos v < H.pos k → ∀ x ∈ blkS F γ L e (own k),
    u * (tagW F γ (own v) : ℝ) + v' * (tagW F γ (own k) : ℝ) + 2 * K * midH F γ H own v k +
      δ0 * ((H.pos k - H.pos v : ℕ) : ℝ) ≤ G.dist c (c.rows.get v) x.1

theorem distLin_mkSlotsG (H : HallD T F γ c cs KA tg) (own : Fin c.rows.length → OwnW)
    (ha : OwnAdm F γ L G H own) (hne : ∀ v, (blkS F γ L e (own v)).Nonempty)
    (htag : ((∑ v, tagW F γ (own v) : ℕ) : ℝ) ≤ (kOf T F γ).Csig * n)
    (hdim : ∀ v, ((blkS F γ L e (own v)).card : ℝ) ≤ (kOf T F γ).CR * max 1 (tagW F γ (own v) : ℝ))
    {u v' K δ0 : ℝ} (hD : DistLinH F γ L e G H own u v' K δ0) :
    (mkSlotsG (n := n) H own ha hne htag hdim).DistLin u v' K δ0 := hD

end Assembly

section AssemblyF
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (G : DRGeoP) (k : YConsts)

/-- **HALL-SLOTS (frozen; CP2-B §8.2–8.4, (8.3), (8.6), BY 3.6–3.8, 3.11; manuscript (60), (77))**: at every
surviving term of every capped shell, the record of `selY k clsPaper` has Hall data at its assignment
components such that EVERY admissible witness choice (`OwnOK`, inside the assigned component) has nonempty
blocks, tags `≤ C_Σ n`, blocks `≤ C_R max(1, m)` and the linear distance bound `DistLinH u v' K δ₀`. -/
def HallSlotsR (pr : ClsPar) (zs : ZsO F γ) (u v' K δ0 : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ H : HallD T2 F γ (recY F γ k (clsPaper F γ pr zs) L ω j i t τ) (csF F γ ω j i τ) pr.KA (tgF F γ),
          ∀ own, OwnAdm F γ L G H own →
            (∀ v, (blkS F γ L (key F γ ω L j i) (own v)).Nonempty) ∧
            ((∑ v, tagW F γ (own v) : ℕ) : ℝ) ≤ (kOf T2 F γ).Csig * grade F γ ω L j i ∧
            (∀ v, ((blkS F γ L (key F γ ω L j i) (own v)).card : ℝ) ≤
              (kOf T2 F γ).CR * max 1 (tagW F γ (own v) : ℝ)) ∧
            DistLinH F γ L (key F γ ω L j i) G H own u v' K δ0

variable {F γ cut T2 G k}

/-- A row of the record of `selY k cls` is a tagged row of a node that `selY` keeps. -/
theorem rec_row_tagged {cls : YClassR F γ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) {r : KRow}
    (hr : r ∈ (recY F γ k cls L ω j i t τ).rows) :
    ∃ x ∈ tagF (F := F) (γ := γ) ω τ, x.2 = r ∧ selY F γ k cls L ω j i t τ x.1 = true := by
  have hp := hRecRowsCC F γ L ω j i t (cut L ω j i t) (fun σ _ => selY F γ k cls L ω j i t τ σ)
    (QPBXY.pivOf F γ L ω j i fun _ => true) τ hτ
  have hr' : r ∈ keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun σ _ => selY F γ k cls L ω j i t τ σ) (toL τ) := hp.subset hr
  obtain ⟨p, hpm, hpr⟩ := List.mem_flatMap.mp hr'
  obtain ⟨hr2, hk⟩ := List.mem_filter.mp hpr
  refine ⟨(p.1, r), List.mem_flatMap.mpr ⟨p, hpm, List.mem_map.mpr ⟨r, hr2, rfl⟩⟩, rfl, hk⟩

/-- **ASSEMBLY: `YSlotsR` at `selY k clsPaper`** from the six budget clauses, positive grades, sided
completeness and the frozen Hall/slot statement (which carries `DistLin`). -/
theorem ySlotsR_of_complete {pr : ClsPar} {zs : ZsO F γ} {u v' K δ0 : ℝ}
    (hBud : ClsBudgets F γ cut k (clsPaper F γ pr zs)) (hGP : GradePosR F γ cut)
    (hC : ClsCompleteS F γ cut G k pr zs) (hH : HallSlotsR F γ cut T2 G k pr zs u v' K δ0) :
    YSlotsR F γ cut T2 G (selY F γ k (clsPaper F γ pr zs)) u v' K δ0 := by
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := hBud
  intro L ω j i t hf τ hτ hne
  obtain ⟨H, hHs⟩ := hH L ω j i t hf τ hτ hne
  have hw : ∀ v : Fin (recY F γ k (clsPaper F γ pr zs) L ω j i t τ).rows.length, ∃ o,
      OwnOK G (recY F γ k (clsPaper F γ pr zs) L ω j i t τ)
          ((recY F γ k (clsPaper F γ pr zs) L ω j i t τ).rows.get v) o ∧
        InCompW F γ L (Reg (csF F γ ω j i τ) pr.KA (tgF F γ)
          (endS ((recY F γ k (clsPaper F γ pr zs) L ω j i t τ).rows.get v) (H.side v))) o := by
    intro v
    obtain ⟨x, hx, hxr, hsel⟩ := rec_row_tagged hτ (List.get_mem _ v)
    have hnone := (selY_keep_iff F γ cut k _ hO hZ hP hT hS hSh hf hτ hne x.1).mp hsel
    have := hC L ω j i t hf τ hτ hne x hx (hGP L ω j i t hf τ hτ hne x hx) hnone (H.side v)
    rw [hxr] at this
    exact this
  choose own hown using hw
  obtain ⟨hne', htag, hdim, hD⟩ := hHs own hown
  exact ⟨mkSlotsG H own hown hne' htag hdim, distLin_mkSlotsG H own hown hne' htag hdim hD⟩

/-- **`YSlotsR` at `selY k clsPaper` from the named remainders** (budgets, positive grades, the three pivot
statements, `K_A ≥ 0`, Hall/slots with `DistLin`). -/
theorem ySlotsR_clsPaper {pr : ClsPar} {zs : ZsO F γ} {u v' K δ0 : ℝ} (hKA : 0 ≤ pr.KA)
    (hBud : ClsBudgets F γ cut k (clsPaper F γ pr zs)) (hGP : GradePosR F γ cut)
    (hB : PivBoxR F γ cut k pr zs) (hS : PivSafeR F γ cut G k pr zs) (hG : BoxGdR F γ pr)
    (hH : HallSlotsR F γ cut T2 G k pr zs u v' K δ0) :
    YSlotsR F γ cut T2 G (selY F γ k (clsPaper F γ pr zs)) u v' K δ0 :=
  ySlotsR_of_complete hBud hGP (clsCompleteS_of hKA hB hS hG) hH

end AssemblyF

/-! ### The field `sel_cert` -/

section SelCert
open QPBXTCCertYH

/-- **The field `sel_cert` at `cg ≥ c₀`, with `YSlotsR` replaced by the class remainders** (via
`QPBXTCCertYH.selCertField_selYC` at `cls = clsPaper`). -/
theorem selCertField_cls (P : DisorderLaw)
    (h : ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      ∃ (G : DRGeoP) (C : I1BRun.Consts) (dstar βB c0 u v' K δ0 : ℝ) (pr : ClsPar)
        (zs : ZsO (QXFinal3.F3 P QUConst.qStar) γ),
        YThrF3C P γ G C dstar βB c0 u v' K δ0 ∧ 0 ≤ pr.KA ∧
        ClsBudgets (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) QPBXY.kT
          (clsPaper (QXFinal3.F3 P QUConst.qStar) γ pr zs) ∧
        GradePosR (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) ∧
        PivBoxR (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
          QPBXY.kT pr zs ∧
        PivSafeR (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G
          QPBXY.kT pr zs ∧
        BoxGdR (QXFinal3.F3 P QUConst.qStar) γ pr ∧
        HallSlotsR (QXFinal3.F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3))
          (QXFinal3.T3 P QUConst.qStar) G QPBXY.kT pr zs u v' K δ0 ∧
        YInertR (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) G ∧
        LinesPairStmtP (QXFinal3.F3 P QUConst.qStar) γ
          (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
          G C dstar) :
    ∀ γ, (QXFinal3.F3 P QUConst.qStar).InRange γ →
      QPBXTCSel.SelCertStmt (QXFinal3.F3 P QUConst.qStar) γ
        (QPBXTCLink.cutYO (QXFinal3.F3 P QUConst.qStar) γ (2 / 3)) (QXFinal3.T3 P QUConst.qStar)
        QPBXY.kT := by
  refine selCertField_selYC P fun γ hγ => ?_
  obtain ⟨G, C, dstar, βB, c0, u, v', K, δ0, pr, zs, hT, hKA, hBud, hGP, hB, hS, hG, hH, hI, hL⟩ := h γ hγ
  exact ⟨G, C, dstar, βB, c0, u, v', K, δ0, clsPaper _ γ pr zs, hT,
    ySlotsR_clsPaper hKA hBud hGP hB hS hG hH, hI, hL⟩

end SelCert

/-! ## 6. Sanity: one row, unclassified, with a free and with a core witness -/

section Sanity

/-- One row: clock `5`, window `[0, 10]`, labels differing at `0` and `10`. -/
def rowS : KRow := ⟨5, ⟨0, 10, by norm_num⟩, {0, 10}, ∅⟩

theorem act_rowS : act rowS = {0, 10} := by
  ext x
  simp only [act, rowS, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem act_rowS_ne : (act rowS).Nonempty := by rw [act_rowS]; exact ⟨0, by simp⟩

theorem min'_S (hn : ({0, 10} : Finset ℤ).Nonempty) : ({0, 10} : Finset ℤ).min' hn = 0 :=
  le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ (by simp))

theorem max'_S (hn : ({0, 10} : Finset ℤ).Nonempty) : ({0, 10} : Finset ℤ).max' hn = 10 :=
  le_antisymm (Finset.max'_le _ _ _ (by simp)) (Finset.le_max' _ _ (by simp))

theorem hullLen_rowS : hullLen rowS = 10 := by
  unfold hullLen
  simp only [act_rowS_ne, ↓reduceDIte]
  have h1 := min'_S (act_rowS ▸ act_rowS_ne)
  have h2 := max'_S (act_rowS ▸ act_rowS_ne)
  simp only [act_rowS, h1, h2, sub_zero]

theorem endS_rowS_false : endS rowS false = 0 := by
  unfold endS
  simp only [act_rowS_ne, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  simp only [act_rowS, min'_S]

/-- The node of `rowS`: clock `5`, grade `100`, the one window. -/
def nodeS (L : ℕ) : SInfo L := ⟨5, .base, 100, 1, ∅, [⟨0, 10, by norm_num⟩], ∅⟩

/-- Parameters: `δ = 1/12`, `K_A = 1`, `T₀ = 0`, `p' = 2`. -/
def prS : ClsPar := ⟨1 / 12, 1, 0, 2⟩

theorem not_thin_rowS : ¬ ThinRow prS.δ 100 rowS := by
  rintro (he | hl)
  · exact absurd he (Finset.nonempty_iff_ne_empty.mp act_rowS_ne)
  · rw [hullLen_rowS] at hl
    norm_num [prS] at hl

/-- An earlier birth (clock `2`) whose quantum interval `[−1, 1]` contains the active site `0`. -/
def b0 : PX.FH.BirthRec := ⟨2, ⟨0, 0, le_rfl⟩, ⟨-1, 1, by norm_num⟩, ⟨-2, 2, by norm_num⟩⟩

/-- **The node is unclassified** at the empty history and at the history `[b0]` (both: no later birth, no
root, not thin, no maximal core, `T₀ = 0`). -/
theorem clsN_nodeS (L : ℕ) (H : List PX.FH.BirthRec) (hH : H = [] ∨ H = [b0]) :
    clsN H none [rowS] False prS (fun _ => 1) (nodeS L) = none := by
  rw [clsN_none_iff]
  refine ⟨by simp, ?_, id, ?_, ?_, ?_⟩
  · rintro ⟨b, hb, hk, -⟩
    rcases hH with rfl | rfl
    · simp at hb
    · simp only [List.mem_singleton] at hb
      subst hb
      simp [nodeS, b0] at hk
  · intro h hh
    simp only [List.mem_singleton] at hh
    subst hh
    exact not_thin_rowS
  · rintro ⟨b, hb, -⟩
    simp [pstarOf] at hb
  · intro h _ hsr
    rcases hsr with ⟨_, _, _, _, _, _, _, _, hle⟩
    norm_num [prS, nodeS] at hle

/-- The record with history `hist` and recorded pivots `piv`, one row `rowS`. -/
def recS (hist piv : List PX.FH.BirthRec) : T2Class := ⟨∅, hist, [rowS], piv⟩

/-- **Free witness, non-vacuous**: with the empty history, at either endpoint component, `rowS` has an
`OwnOK` witness inside the component (the endpoint itself). -/
theorem own_free_S (F : RuleFam) (γ : ℝ) (L : ℕ) (G : DRGeoP) (s : Bool) :
    ∃ o, OwnOK G (recS [] []) rowS o ∧ InCompW F γ L (Reg [] prS.KA (fun _ => 1) (endS rowS s)) o :=
  exists_own_in F γ (endS_mem act_rowS_ne s) (mem_reg_self _) fun b hb => by
    simp [pivIn, recS] at hb

/-- **Core witness, non-vacuous**: with the history `[b0]`, the left endpoint `0` is not free, the paper
pivot in its component is `b0`, and `b0` (recorded, safe) is an `OwnOK` core witness. -/
theorem pivIn_S :
    ¬ FreeAt (recS [b0] [b0]) rowS 0 ∧
      pivIn (recS [b0] [b0]) rowS (Reg [b0] prS.KA (fun _ => 1) (endS rowS false)) = some b0 := by
  have hq : InQ b0 0 := by simp [InQ, b0]
  have hk : b0.k < rowS.t := by simp [b0, rowS]
  refine ⟨fun h => h.2 b0 (by simp [recS]) hk hq, ?_⟩
  have hc : CandIn rowS (Reg [b0] prS.KA (fun _ => 1) (endS rowS false)) b0 :=
    ⟨hk, 0, by simp [act_rowS], by rw [endS_rowS_false]; exact mem_reg_self 0, hq⟩
  have hf : (recS [b0] [b0]).hist.filter
      (fun b => decide (CandIn rowS (Reg [b0] prS.KA (fun _ => 1) (endS rowS false)) b)) = [b0] := by
    simp [recS, hc]
  unfold pivIn
  rw [hf, List.argmin_singleton]

theorem own_core_S (G : DRGeoP) (hs : G.safe (recS [b0] [b0]) rowS b0) :
    OwnOK G (recS [b0] [b0]) rowS (.core b0) :=
  ownOK_core_of_pivIn pivIn_S.2 (by simp [recS]) hs

end Sanity

end QPBXTCCls
