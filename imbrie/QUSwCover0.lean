import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.I1YDefs
import imbrie.I1ZDefs
import imbrie.I1ZRoster
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QUSwWit
import imbrie.QUSupWire
import imbrie.QXFinal3

/-! # QUSwCover0 · `QUSup.Cover0` from the chain words of the witness's roster

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSw`. Log: `imbrie/QU_SW_log.md` §4.

`QUSup.Cover0` (the witness-side statement behind `opIn` at clock 0) was reduced by QUSup to three facts
of the witness's run at clock 0: (1) chain words of the roster over each hard interval, (2) admission of
every selected record at the first pass, (3) the barrier at a soft site on BOTH sides. Here:

* (2) is a theorem for every clock (`QUSwWit.noRefusal_rowWit`, Lemma N); used at clock 0;
* (3) is a theorem: `QULa.above_wPass0` (one side) and its mirror `below_wPass0` (no atom of the state
  after the completed pass of clock 0 is booked across a soft site, from either side), with the guard
  bounds `guardIv_hi_le` (and QULa's `guardIv_lo_ge`);
* (1) stays a hypothesis, `Chain0`, in the form the proof uses: every interval `V ⊆ [lo e, hi e + 1]` of
  the volume, hard in the witness's mask, shorter than `a_2`, is the visit of a positive atom of the start
  or of a SELECTED ordinary record of the start, booked on `buf V` (QUSup §2 on paper: a chain word,
  stage-1 layer word bounced to degree `max(a_1, |V|) < a_2`);
* **`cover0_of`**: `QUSup.Cover0 F γ L e r x` at every input `x` from `FC.LegalRunHyp`, a row witness,
  `lo e + 1 ≤ hi e` (true at every row with a principal: `hQ_of_rowBase''`) and `Chain0`;
  **`cover0_F3`** at `F3`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSw

open MBL ImbrieModel PX PX.PW PX.RS PX.SB PX.FC I1ZRoster I1ZDefs I1YDefs
  I1OpStep I1OpRun I1WRun
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## Fact (3): the barrier at a soft site, from below (mirror of `QULa.above_wPass0`) -/

/-- No site of `T` lies above `x` once one lies below it. -/
def Below (x : ℤ) (T : Finset (Fin L)) : Prop :=
  (∃ y ∈ T, (y.val : ℤ) + 1 ≤ x) → ∀ y ∈ T, (y.val : ℤ) ≤ x

theorem below_bare (x : ℤ) (b : Fin L ⊕ Fin (L + 1)) : Below x (bareSites b) := by
  rintro ⟨y0, hy0, hxy⟩ y hy
  rcases b with i | k
  · simp only [bareSites, Finset.mem_singleton] at hy0 hy
    subst hy0
    subst hy
    omega
  · rw [PX.mem_bareSites_inr] at hy0 hy
    omega

/-- A one-site buffer of a visit inside the hard sites does not reach above a soft site `x` from
below. -/
theorem below_buf {mask : ℤ → Bool} {o x : ℤ} (hx : mask (o + x) = false) {t : RT L}
    (ht : QULa.HardRT mask o t) : Below x (buf t.visit : Finset (Fin L)) := by
  rintro ⟨y0, hy0, hxy⟩ y hy
  rw [buf, Finset.mem_filter] at hy0 hy
  obtain ⟨-, h01, -⟩ := hy0
  obtain ⟨-, -, h2⟩ := hy
  have hhi : t.visit.hi + 1 ≤ x := by
    by_contra hc
    have h3 := ht x (by omega) (by omega)
    rw [hx] at h3
    exact Bool.false_ne_true h3
  omega

/-- **Every atom of the state after the completed pass of clock 0**, from the canonical start at a mask
soft at `x`, does not reach above `x` from below (mirror of `QULa.above_wPass0`). -/
theorem below_wPass0 (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) {o : ℤ}
    {P0 : Params} {n : Birth.Stage.Numerics} {μ : ℤ → Bool} {ω0 : Disorder} {plus : Config L}
    (F0 : PP.Reg) (H : I1Hist.Hist) {x : ℤ} (hx : μ (o + x) = false)
    (j : (wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)).st.aIdx) :
    Below x ((wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)).st.part.phys
      ((wPassC par W (wRunC par W D ω o (FC.fstartY P0 n μ ω0 o L plus) F0 H 0)).st.atom j).book) := by
  have hS := QULa.yRun_hard (mask := μ) (o := o) (L := L) (PX.SB.K P0) (PX.SB.K P0)
  rcases j with (b | i) | ⟨i, -⟩
  · show Below x ((Partition.single L).phys ((Partition.single L).meeting (bareSites b)))
    rw [QULa.phys_meeting_single]
    exact below_bare x b
  · show Below x ((Partition.single L).phys (buf (posRT (yOut P0 μ o L) i.1).visit))
    rw [PX.phys_single]
    exact below_buf hx (hS.1 _ (List.get_mem _ _))
  · show Below x ((Partition.single L).phys (buf (ordRT (yOut P0 μ o L) i.1).visit))
    rw [PX.phys_single]
    exact below_buf hx (QULa.ordFamR_hard hS i.1.1)

/-- The bookings of the atoms assigned to `B` lie at sites `≤ x` when `B` ends below `x` and no atom
reaches above `x` from below. -/
theorem asgSites_le {Z : GState L} {B : PP.Iv} {x : ℤ} (hB : B.hi + 1 ≤ x)
    (hA : ∀ j, Below x (Z.st.part.phys (Z.st.atom j).book)) :
    ∀ y ∈ asgSites Z B, (y.val : ℤ) ≤ x := by
  intro y hy
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hy
  obtain ⟨hasg, hnt⟩ := (Finset.mem_filter.1 hj).2
  have h1 := (I1RLStep.asgAtom_iff Z B j).1 hasg
  rw [QULa.aset_of_not_table hnt] at h1
  obtain ⟨y0, hy0⟩ := h1
  obtain ⟨hy0b, hy0c⟩ := Finset.mem_inter.1 hy0
  rw [mem_clip] at hy0c
  exact hA j ⟨y0, hy0b, by omega⟩ y hyj

/-- The bookings of the atoms assigned to `B` lie at sites `≥ x` when `B` starts above `x` and no atom
reaches below `x` from above (`QULa.asgSites_ge` with `B.lo ≥ x + 1`). -/
theorem asgSites_ge' {Z : GState L} {B : PP.Iv} {x : ℤ} (hB : x + 1 ≤ B.lo)
    (hA : ∀ j, QULa.Above x (Z.st.part.phys (Z.st.atom j).book)) :
    ∀ y ∈ asgSites Z B, x ≤ (y.val : ℤ) := by
  intro y hy
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hy
  obtain ⟨hasg, hnt⟩ := (Finset.mem_filter.1 hj).2
  have h1 := (I1RLStep.asgAtom_iff Z B j).1 hasg
  rw [QULa.aset_of_not_table hnt] at h1
  obtain ⟨y0, hy0⟩ := h1
  obtain ⟨hy0b, hy0c⟩ := Finset.mem_inter.1 hy0
  rw [mem_clip] at hy0c
  exact hA j ⟨y0, hy0b, by omega⟩ y hyj

theorem ivOf_hi_le {T : Finset (Fin L)} (hT : T.Nonempty) {x : ℤ} (h : ∀ y ∈ T, (y.val : ℤ) ≤ x) :
    (ivOf T).hi ≤ x := by
  unfold ivOf
  split_ifs
  exact h _ (Finset.max'_mem _ _)

/-- **The guard (G5) with no stored cell ends at `≤ x`** when `B` does and the assigned bookings do. -/
theorem guardIv_hi_le {Z : GState L} {R : PP.Reg} (hR : R.cells = []) {B : PP.Iv} {x : ℤ}
    (hB : B.hi ≤ x) (hA : ∀ y ∈ asgSites Z B, (y.val : ℤ) ≤ x) : (guardIv Z R B).hi ≤ x := by
  unfold guardIv
  rw [hR]
  show (hullS (PP.snap [] B) (asgSites Z B)).hi ≤ x
  unfold hullS
  split_ifs with hne
  · exact max_le hB (ivOf_hi_le hne hA)
  · exact hB

/-- The guard with no stored cell contains `B`. -/
theorem sub_guardIv {Z : GState L} {R : PP.Reg} (hR : R.cells = []) (B : PP.Iv) :
    B.Sub (guardIv Z R B) := by
  unfold guardIv
  rw [hR]
  show B.Sub (hullS (PP.snap [] B) (asgSites Z B))
  unfold hullS
  split_ifs with hne
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨le_rfl, le_rfl⟩

/-! ## Fact (1): chain words (hypothesis) and the atom they give after the first pass -/

/-- The witness's state of clock 0 before the pass. -/
abbrev Xw0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (ω : Disorder) (μ : ℤ → Bool)
    (H : I1Hist.Hist) : State L :=
  (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
    I1Geom.reg0 H 0).Y.st

/-- **Fact (1) of QUSup's §2: chain words of the witness's roster at clock 0.** Every interval
`V ⊆ [lo e, hi e + 1]` of the volume, hard in the witness's mask `μ`, shorter than `a_2`, is the visit of
a positive atom of the start or of a SELECTED ordinary record of the start, booked on its one-site
buffer (the partition of the start is the singleton partition). -/
def Chain0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) : Prop :=
  ∀ V : Ival, 0 ≤ V.lo → V.hi < (L : ℤ) → CD.lo e ≤ V.lo → V.hi ≤ CD.hi e + 1 →
    (∀ y : ℤ, V.lo ≤ y → y ≤ V.hi → μ (0 + y) = true) → V.len < (F.Pr γ ω).a 2 →
    (∃ a, ((Xw0 F par' γ L ω μ H).atom a).IsPos ∧
        (Xw0 F par' γ L ω μ H).part.phys ((Xw0 F par' γ L ω μ H).atom a).book = buf V) ∨
      ∃ i ∈ Weak.sel (F.Pr γ ω) (Xw0 F par' γ L ω μ H),
        (Xw0 F par' γ L ω μ H).part.phys ((Xw0 F par' γ L ω μ H).ord.entry i).book = buf V

section Cover
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}
  {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **A chain word is an atom after the first pass** (Fact (1) + Fact (2)): a non-table atom of the
witness's state after the completed pass of clock 0 booked on `buf V`. A selected record is promoted
because the completed pass refuses nothing (`noRefusal_rowWit` at clock 0). -/
theorem atom_of_chain0 (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (hC : Chain0 F par' γ L e ω μ H) {V : Ival}
    (h0 : 0 ≤ V.lo) (h1 : V.hi < (L : ℤ)) (h2 : CD.lo e ≤ V.lo) (h3 : V.hi ≤ CD.hi e + 1)
    (h4 : ∀ y : ℤ, V.lo ≤ y → y ≤ V.hi → μ (0 + y) = true) (h5 : V.len < (F.Pr γ ω).a 2) :
    ∃ k : (QUSup.Zw0 F par' γ L ω μ H).st.aIdx,
      ¬ ((QUSup.Zw0 F par' γ L ω μ H).st.atom k).IsTable ∧
      (QUSup.Zw0 F par' γ L ω μ H).st.part.phys ((QUSup.Zw0 F par' γ L ω μ H).st.atom k).book =
        buf V := by
  rcases hC V h0 h1 h2 h3 h4 h5 with ⟨a, hpos, hb⟩ | ⟨i, hi, hb⟩
  · refine ⟨Sum.inl a, ?_, hb⟩
    rintro ⟨K', ρ, hK⟩
    obtain ⟨p, y, α, I0, hp⟩ := hpos
    have e1 : ((QUSup.Zw0 F par' γ L ω μ H).st.atom (Sum.inl a)).kind =
        ((Xw0 F par' γ L ω μ H).atom a).kind := rfl
    rw [e1, hp] at hK
    cases hK
  · refine ⟨Sum.inr ⟨i, mem_short_rowWit hL hW 0 hi⟩, ?_, hb⟩
    rintro ⟨K', ρ, hK⟩
    change AtomKind.pos _ _ _ _ = AtomKind.table K' ρ at hK
    cases hK

/-- The guard of a clock-0 birth of the local history meets `Q` (the local history is the restriction
of the witness's to `Q`). -/
theorem S_meets_Q (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (τ : TIx L (birthsAt (decH r.1) t)) :
    (I1VCompose.tS τ).Meets (Qiv e) := by
  obtain ⟨β, hβ, -, hq⟩ := I1TAdm.mem_birthsAt.1 (List.get_mem (birthsAt (decH r.1) t) τ.1)
  have e1 : I1VCompose.tS τ = β.S := by
    show ((birthsAt (decH r.1) t).get τ.1).2.2 = β.S
    rw [hq]
  rw [e1]
  exact ((QUGSep.mem_loc hW).1 hβ).2.1

/-- A site of `Q = resBox e` that is hard in the local mask is hard in the witness's mask. -/
theorem mu_of_maskL (hW : RowWit F par' γ L e r ω H μ j) {y : ℤ} (hy1 : CD.lo e + 1 ≤ y)
    (hy2 : y ≤ CD.hi e) (h : maskL e r y = true) : μ y = true := by
  have hyQ : y ∈ resBox e := by simp only [resBox, Finset.mem_Icc]; omega
  unfold maskL at h
  rw [decide_eq_true_iff] at h
  rcases h with h | h
  · have hm : maskQ e μ = r.2.1 := hW.2.2.2.2.2.2
    rw [← hm] at h
    exact (Finset.mem_filter.1 h).2
  · exact absurd hyQ h

/-- **`QUSup.Cover0` from the chain words** (Fact (1)), with Fact (2) (`noRefusal_rowWit`) and Fact (3)
(`QULa.above_wPass0`, `below_wPass0`) proved: at every input `x`, at a row witness with `lo e + 1 ≤ hi e`. -/
theorem cover0_of (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hW : RowWit F par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hC : Chain0 F par' γ L e ω μ H) (x : coords e → ℝ) : QUSup.Cover0 F γ L e r x := by
  intro τ V hhard hoff hlen hmeet
  obtain ⟨τ', hB', hS'⟩ := QUSup.witTIx0 hW τ
  have hR0 : (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L
      (F.plus L)) I1Geom.reg0 H 0).F.cells = [] := rfl
  have hG : I1VCompose.tS τ = guardIv (QUSup.Zw0 F par' γ L ω μ H) (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H 0).F (tB τ) := by
    rw [← hS', GF.guard_of_admC hW.2.1 0 τ', hB']
  have hSQ := S_meets_Q hW τ
  have hQlo : (Qiv e).lo = CD.lo e + 1 := by
    show min (CD.lo e + 1) (CD.hi e) = CD.lo e + 1
    omega
  have hQhi : (Qiv e).hi = CD.hi e := rfl
  unfold PP.Iv.Meets at hSQ
  rw [hQlo, hQhi] at hSQ
  obtain ⟨hSQ1, hSQ2⟩ := hSQ
  -- the barrier on both sides
  have barL : (tB τ).hi + 1 ≤ CD.lo e → μ (0 + CD.lo e) = false → False := by
    intro hb hμ
    have hbel : ∀ k : (QUSup.Zw0 F par' γ L ω μ H).st.aIdx,
        Below (CD.lo e) ((QUSup.Zw0 F par' γ L ω μ H).st.part.phys
          ((QUSup.Zw0 F par' γ L ω μ H).st.atom k).book) :=
      fun k => below_wPass0 par' (WT F par' γ ω) (F.D L) ω I1Geom.reg0 H hμ k
    have hle := guardIv_hi_le (Z := QUSup.Zw0 F par' γ L ω μ H) (B := tB τ) hR0 (x := CD.lo e)
      (by omega) (asgSites_le (B := tB τ) hb hbel)
    rw [← hG] at hle
    omega
  have barR : CD.hi e + 2 ≤ (tB τ).lo → μ (0 + (CD.hi e + 1)) = false → False := by
    intro hb hμ
    have habv : ∀ k : (QUSup.Zw0 F par' γ L ω μ H).st.aIdx,
        QULa.Above (CD.hi e + 1) ((QUSup.Zw0 F par' γ L ω μ H).st.part.phys
          ((QUSup.Zw0 F par' γ L ω μ H).st.atom k).book) :=
      fun k => QULa.above_wPass0 par' (WT F par' γ ω) (F.D L) ω I1Geom.reg0 H hμ k
    have hle := QULa.guardIv_lo_ge (Z := QUSup.Zw0 F par' γ L ω μ H) (B := tB τ) hR0
      (x := CD.hi e + 1) (by omega) (asgSites_ge' (B := tB τ) (by omega) habv)
    rw [← hG] at hle
    omega
  have hBS : clip L (tB τ) ⊆ clip L (I1VCompose.tS τ) := by
    rw [hG]
    exact clip_mono (sub_guardIv hR0 (tB τ))
  have hA2 : asgSites (QUSup.Zw0 F par' γ L ω μ H) (tB τ) ⊆ clip L (I1VCompose.tS τ) :=
    QUSup.asgSitesW0_sub hW τ
  -- the meeting site of `buf V` and `B`
  obtain ⟨y, hy⟩ := hmeet
  obtain ⟨hyV, hyB⟩ := Finset.mem_inter.1 hy
  rw [buf, Finset.mem_filter] at hyV
  obtain ⟨-, hyV1, hyV2⟩ := hyV
  rw [mem_clip] at hyB
  obtain ⟨hyB1, hyB2⟩ := hyB
  have hyL := y.isLt
  intro z hz
  obtain ⟨⟨hzV1, hzV2⟩, hzc1, hzc2⟩ := QUSup.offBuf_ofBox x V hz
  have hzL := z.isLt
  -- volume part `[a, b]` of `V`
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = max V.lo 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = min V.hi ((L : ℤ) - 1) := ⟨_, rfl⟩
  have hVhi : V.hi = V.lo + V.span := rfl
  by_cases hU : b < a
  · -- `V` has no site in the volume: `buf V` meets the volume in at most one site, which is `y`
    have hzy : z = y := by
      apply Fin.ext
      have : ((z.val : ℕ) : ℤ) = ((y.val : ℕ) : ℤ) := by omega
      exact_mod_cast this
    rw [hzy]
    exact hBS (mem_clip.2 ⟨hyB1, hyB2⟩)
  rw [not_lt] at hU
  have haV : V.lo ≤ a ∧ 0 ≤ a := max_le_iff.mp ha.ge
  have hbV : b ≤ V.hi ∧ b ≤ (L : ℤ) - 1 := le_min_iff.mp hb.le
  have hay : a ≤ (y.val : ℤ) + 1 := ha.le.trans (max_le hyV1 (by omega))
  have haz : a ≤ (z.val : ℤ) + 1 := ha.le.trans (max_le hzV1 (by omega))
  have hby : (y.val : ℤ) - 1 ≤ b := (le_min (by omega) (by omega)).trans hb.ge
  have hbz : (z.val : ℤ) - 1 ≤ b := (le_min (by omega) (by omega)).trans hb.ge
  clear ha hb hyV1 hyV2 hzV1 hzV2
  -- the volume sites of `V` are coupled and locally hard
  have hsite : ∀ w : ℤ, a ≤ w → w ≤ b → ∃ zw : Fin L, (zw.val : ℤ) = w ∧ V.Mem (zw.val : ℤ) := by
    intro w hw1 hw2
    refine ⟨⟨w.toNat, by omega⟩, by show ((w.toNat : ℕ) : ℤ) = w; omega, ?_⟩
    show V.lo ≤ ((w.toNat : ℕ) : ℤ) ∧ ((w.toNat : ℕ) : ℤ) ≤ V.lo + V.span
    omega
  have hcoup : ∀ w : ℤ, a ≤ w → w ≤ b → CD.lo e ≤ w ∧ w ≤ CD.hi e + 1 := by
    intro w hw1 hw2
    obtain ⟨zw, hzw, hmem⟩ := hsite w hw1 hw2
    have := QUSup.coupled_of_not_dec x (hoff zw hmem)
    rw [hzw] at this
    exact this
  obtain ⟨hab1, -⟩ := hcoup a le_rfl hU
  obtain ⟨-, hab2⟩ := hcoup b hU le_rfl
  have hloc : ∀ w : ℤ, a ≤ w → w ≤ b → maskL e r w = true := by
    intro w hw1 hw2
    obtain ⟨zw, hzw, hmem⟩ := hsite w hw1 hw2
    have := hhard zw hmem
    rw [zero_add, hzw] at this
    exact this
  -- the witness-hard part `[a', b']`
  obtain ⟨a', ha'⟩ : ∃ a' : ℤ, a' = if (a = CD.lo e ∧ μ (0 + CD.lo e) = false) then a + 1 else a :=
    ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : ℤ,
      b' = if (b = CD.hi e + 1 ∧ μ (0 + (CD.hi e + 1)) = false) then b - 1 else b := ⟨_, rfl⟩
  have ha'1 : a ≤ a' ∧ a' ≤ a + 1 := by rw [ha']; split_ifs <;> omega
  have hb'1 : b - 1 ≤ b' ∧ b' ≤ b := by rw [hb']; split_ifs <;> omega
  have ha'2 : a' = a + 1 → (a = CD.lo e ∧ μ (0 + CD.lo e) = false) := by
    rw [ha']; split_ifs with h <;> intro h' <;> first | exact h | omega
  have ha'3 : a' = a → ¬ (a = CD.lo e ∧ μ (0 + CD.lo e) = false) := by
    rw [ha']; split_ifs with h <;> intro h' <;> first | exact h | omega
  have hb'2 : b' = b - 1 → (b = CD.hi e + 1 ∧ μ (0 + (CD.hi e + 1)) = false) := by
    rw [hb']; split_ifs with h <;> intro h' <;> first | exact h | omega
  have hb'3 : b' = b → ¬ (b = CD.hi e + 1 ∧ μ (0 + (CD.hi e + 1)) = false) := by
    rw [hb']; split_ifs with h <;> intro h' <;> first | exact h | omega
  obtain ⟨ha'1a, ha'1b⟩ := ha'1
  obtain ⟨hb'1a, hb'1b⟩ := hb'1
  clear ha' hb'
  -- `[a', b']` is hard in the witness's mask
  have hmu : ∀ w : ℤ, a' ≤ w → w ≤ b' → μ (0 + w) = true := by
    intro w hw1 hw2
    obtain ⟨hw3, hw4⟩ := hcoup w (by omega) (by omega)
    by_cases hwQ : CD.lo e + 1 ≤ w ∧ w ≤ CD.hi e
    · rw [zero_add]
      exact mu_of_maskL hW hwQ.1 hwQ.2 (hloc w (by omega) (by omega))
    · by_cases hwl : w = CD.lo e
      · have haw : a = CD.lo e := by omega
        have hn := ha'3 (by omega)
        rw [hwl]
        by_contra hc
        exact hn ⟨haw, by simpa using hc⟩
      · have hwr : w = CD.hi e + 1 := by omega
        have hbw : b = CD.hi e + 1 := by omega
        have hn := hb'3 (by omega)
        rw [hwr]
        by_contra hc
        exact hn ⟨hbw, by simpa using hc⟩
  by_cases hUw : b' < a'
  · -- the witness-hard part is empty: `V ∩ Λ` is one soft collar site
    have hcase : (a = CD.lo e ∧ b = CD.lo e ∧ μ (0 + CD.lo e) = false) ∨
        (a = CD.hi e + 1 ∧ b = CD.hi e + 1 ∧ μ (0 + (CD.hi e + 1)) = false) := by
      by_cases h1 : a' = a + 1
      · obtain ⟨hl1, hl2⟩ := ha'2 h1
        by_cases h2 : b' = b - 1
        · obtain ⟨hr1, -⟩ := hb'2 h2
          exfalso
          omega
        · exact Or.inl ⟨hl1, by omega, hl2⟩
      · by_cases h2 : b' = b - 1
        · obtain ⟨hr1, hr2⟩ := hb'2 h2
          exact Or.inr ⟨by omega, hr1, hr2⟩
        · exfalso
          omega
    rcases hcase with ⟨haL, hbL, hsl⟩ | ⟨haR, hbR, hsr⟩
    · -- `V ∩ Λ = {lo e}`, soft: either `B` reaches `{lo e, lo e + 1}` (bond atom) or the barrier
      by_cases hBl : (tB τ).hi + 1 ≤ CD.lo e
      · exact (barL hBl hsl).elim
      · have hk : (CD.lo e + 1).toNat < L + 1 := by omega
        have hsub := QUSup.bare_in_guard0 hW τ (Sum.inr ⟨(CD.lo e + 1).toNat, hk⟩) (by
          by_cases hyl : (y.val : ℤ) ≤ CD.lo e
          · refine ⟨⟨(CD.lo e).toNat, by omega⟩, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
            · rw [PX.mem_bareSites_inr]
              show (CD.lo e).toNat + 1 = (CD.lo e + 1).toNat ∨ (CD.lo e).toNat = (CD.lo e + 1).toNat
              omega
            · rw [mem_clip]
              show (tB τ).lo ≤ (((CD.lo e).toNat : ℕ) : ℤ) ∧ (((CD.lo e).toNat : ℕ) : ℤ) ≤ (tB τ).hi
              omega
          · refine ⟨y, Finset.mem_inter.2 ⟨?_, mem_clip.2 ⟨hyB1, hyB2⟩⟩⟩
            rw [PX.mem_bareSites_inr]
            show y.val + 1 = (CD.lo e + 1).toNat ∨ y.val = (CD.lo e + 1).toNat
            omega)
        apply hsub
        rw [PX.mem_bareSites_inr]
        show z.val + 1 = (CD.lo e + 1).toNat ∨ z.val = (CD.lo e + 1).toNat
        omega
    · -- `V ∩ Λ = {hi e + 1}`, soft: mirror
      by_cases hBr : CD.hi e + 2 ≤ (tB τ).lo
      · exact (barR hBr hsr).elim
      · have hk : (CD.hi e + 1).toNat < L + 1 := by omega
        have hsub := QUSup.bare_in_guard0 hW τ (Sum.inr ⟨(CD.hi e + 1).toNat, hk⟩) (by
          by_cases hyr : CD.hi e + 1 ≤ (y.val : ℤ)
          · refine ⟨⟨(CD.hi e + 1).toNat, by omega⟩, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
            · rw [PX.mem_bareSites_inr]
              right
              rfl
            · rw [mem_clip]
              show (tB τ).lo ≤ (((CD.hi e + 1).toNat : ℕ) : ℤ) ∧
                (((CD.hi e + 1).toNat : ℕ) : ℤ) ≤ (tB τ).hi
              omega
          · refine ⟨y, Finset.mem_inter.2 ⟨?_, mem_clip.2 ⟨hyB1, hyB2⟩⟩⟩
            rw [PX.mem_bareSites_inr]
            show y.val + 1 = (CD.hi e + 1).toNat ∨ y.val = (CD.hi e + 1).toNat
            omega)
        apply hsub
        rw [PX.mem_bareSites_inr]
        show z.val + 1 = (CD.hi e + 1).toNat ∨ z.val = (CD.hi e + 1).toNat
        omega
  rw [not_lt] at hUw
  -- the chain word over `[a', b']`
  have hVwhi : (Ival.ofEnds a' b').hi = b' := by
    show a' + (((b' - a').toNat : ℕ) : ℤ) = b'
    omega
  have hVwlo : (Ival.ofEnds a' b').lo = a' := rfl
  obtain ⟨k, hnt, hbk⟩ := atom_of_chain0 hL hW hC (V := Ival.ofEnds a' b')
    (by rw [hVwlo]; omega) (by rw [hVwhi]; omega) (by rw [hVwlo]; omega) (by rw [hVwhi]; omega)
    (fun w hw1 hw2 => hmu w (by rw [hVwlo] at hw1; exact hw1) (by rw [hVwhi] at hw2; exact hw2))
    (by
      have e2 : (F.Pr γ ω).a 2 = (F.Pr γ (ofBox e x)).a 2 := rfl
      rw [e2]
      refine lt_of_le_of_lt ?_ hlen
      show (b' - a').toNat + 1 ≤ V.span + 1
      omega)
  have hbufw : ∀ w : Fin L, w ∈ (buf (Ival.ofEnds a' b') : Finset (Fin L)) ↔
      a' ≤ (w.val : ℤ) + 1 ∧ (w.val : ℤ) ≤ b' + 1 := by
    intro w
    rw [buf, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold Prefix.InBuffer
    rw [hVwhi, hVwlo]
  by_cases hmw : ((buf (Ival.ofEnds a' b') : Finset (Fin L)) ∩ clip L (tB τ)).Nonempty
  · -- the chain word is assigned to `B`: `buf [a', b'] ⊆ S`, and `z ∈ buf [a', b']`
    have hasg : AsgAtom (QUSup.Zw0 F par' γ L ω μ H) (tB τ) k := by
      refine (I1RLStep.asgAtom_iff (QUSup.Zw0 F par' γ L ω μ H) (tB τ) k).2 ?_
      rw [QULa.aset_of_not_table hnt, hbk]
      exact hmw
    apply hA2
    unfold asgSites
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hasg, hnt⟩, ?_⟩
    rw [hbk, hbufw]
    constructor
    · by_cases h1 : a' = a + 1
      · have := (ha'2 h1).1
        omega
      · omega
    · by_cases h1 : b' = b - 1
      · have := (hb'2 h1).1
        omega
      · omega
  · -- otherwise `B` meets `buf V` only behind a soft collar: the barrier
    exfalso
    have hyw : y ∉ (buf (Ival.ofEnds a' b') : Finset (Fin L)) := fun h =>
      hmw ⟨y, Finset.mem_inter.2 ⟨h, mem_clip.2 ⟨hyB1, hyB2⟩⟩⟩
    rw [hbufw] at hyw
    by_cases hyl : (y.val : ℤ) + 1 < a'
    · -- `y = lo e − 1`, the collar `lo e` is soft, and `lo e ∉ B`
      have h1 : a' = a + 1 := by omega
      obtain ⟨hsl1, hsl2⟩ := ha'2 h1
      have hloB : ¬ ((tB τ).lo ≤ CD.lo e ∧ CD.lo e ≤ (tB τ).hi) := by
        intro hc
        apply hmw
        refine ⟨⟨(CD.lo e).toNat, by omega⟩, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
        · rw [hbufw]
          show a' ≤ (((CD.lo e).toNat : ℕ) : ℤ) + 1 ∧ (((CD.lo e).toNat : ℕ) : ℤ) ≤ b' + 1
          omega
        · rw [mem_clip]
          show (tB τ).lo ≤ (((CD.lo e).toNat : ℕ) : ℤ) ∧ (((CD.lo e).toNat : ℕ) : ℤ) ≤ (tB τ).hi
          omega
      exact barL (by omega) hsl2
    · -- `y = hi e + 2`, the collar `hi e + 1` is soft, and `hi e + 1 ∉ B`
      have h2 : b' = b - 1 := by omega
      obtain ⟨hsr1, hsr2⟩ := hb'2 h2
      have hhiB : ¬ ((tB τ).lo ≤ CD.hi e + 1 ∧ CD.hi e + 1 ≤ (tB τ).hi) := by
        intro hc
        apply hmw
        refine ⟨⟨(CD.hi e + 1).toNat, by omega⟩, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
        · rw [hbufw]
          show a' ≤ (((CD.hi e + 1).toNat : ℕ) : ℤ) + 1 ∧ (((CD.hi e + 1).toNat : ℕ) : ℤ) ≤ b' + 1
          omega
        · rw [mem_clip]
          show (tB τ).lo ≤ (((CD.hi e + 1).toNat : ℕ) : ℤ) ∧
            (((CD.hi e + 1).toNat : ℕ) : ℤ) ≤ (tB τ).hi
          omega
      exact barR (by omega) hsr2

/-- **A row with a principal has `lo e + 1 ≤ hi e`** (the principal's box is `[lo e + 1, hi e]`). -/
theorem hQ_of_rowBase'' {n : ℕ} {r'' : RowKey''} (h : (rowBase'' F par' γ L e n r'').Nonempty) :
    CD.lo e + 1 ≤ CD.hi e := by
  obtain ⟨ω', -, H', μ', -, -, -, j', -, -, -, i, -, -, hlo, hhi, -⟩ := h
  have key : ∀ I : Birth.Geometry.Ival, I.lo ≤ I.hi := fun I => by
    show I.lo ≤ I.lo + (I.span : ℤ)
    omega
  exact hlo.symm.le.trans ((key _).trans hhi.le)

end Cover

/-! ## At `F3`, and the clause `opIn` of clock 0 -/

section F3
open QXFinal3

/-- **`QUSup.Cover0` at `F3`** from the chain words (every `q`, `γ` in range). -/
theorem cover0_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hC : Chain0 (F3 P q) par' γ L e ω μ H) (x : coords e → ℝ) : QUSup.Cover0 (F3 P q) γ L e r x :=
  cover0_of (QUDRFin.legal_F3 P q hγ) hW hQ hC x

/-- `a_1 = 40 ≤ 72 = a_2` at `F3`. -/
theorem a12_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (ω : Disorder) :
    ((F3 P q).Pr γ ω).a 1 ≤ ((F3 P q).Pr γ ω).a 2 := by
  show QPConstEx.aT 1 ≤ QPConstEx.aT 2
  decide

/-- **The clause `opIn` of clock 0 on the local completed run** (`QUSur.OpInLoc … 0`, any input, any
rule) at `F3`, from the chain words of the witness's roster (QUSup's `opInLoc0_of_cover` with
`cover0_F3`). -/
theorem opInLoc0_F3_of_chain (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hC : Chain0 (F3 P q) par' γ L e ω μ H) (D : Diag L) (x : coords e → ℝ) :
    QUSur.OpInLoc (F3 P q) par' γ L e r D x 0 :=
  QUSup.opInLoc0_of_cover hW D x (cover0_F3 P q hγ hW hQ hC x) (a12_F3 P q γ (ofBox e x))

/-- **The formal twin** (`QUSur.OpInForm … 0`) at `F3`, from the chain words. -/
theorem opInForm0_F3_of_chain (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist}
    {μ : ℤ → Bool} {j : ℕ} (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (hQ : CD.lo e + 1 ≤ CD.hi e)
    (hC : Chain0 (F3 P q) par' γ L e ω μ H) (D : Diag L) (x : coords e → ℝ) :
    QUSur.OpInForm (F3 P q) par' γ L e r D x 0 :=
  QUSup.opInForm0_of_cover hW D x (cover0_F3 P q hγ hW hQ hC x) (a12_F3 P q γ (ofBox e x))

end F3

end QUSw
