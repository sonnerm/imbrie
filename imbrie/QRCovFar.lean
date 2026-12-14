import imbrie.QRColP
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1JPass
import imbrie.QULtBox

/-! # QRCovFar · the collar clause at clocks ≥ 1: the far form, the site split, and cells

Round of 2026-12-09, item `QRCov`. Log: `QR_COV_log.md`.

`QRColP.CollarOpInPos` (D7's collar clause at clocks `t ≥ 1`) asks the local atom `i` assigned to a collar
birth `τ` to act inside `clip S_τ`. The zone bundle already gives support in `clip S_τ ∪ (KmB t)ᶜ`
(`QUZi.opInLoc_zone_F3B`). Since `MFI.SupportedOn` is a site-by-site condition, the clause is the
conjunction of the zone form and a statement about the sites OUTSIDE the agreement box only:

* `supp_inter`, `supp_of_compl`: supports intersect.
* **`CollarFarPos`** (the far form): support in `clip S_τ ∪ KmB t`. Weaker than `QRColP.CollarReachPos`
  (`collarFar_of_reach`) and than `CollarCoverPos`, and still sufficient: **`collarOpInPos_of_far`**.
  Corollaries `collarOpIn_F3_of_far`, `gaugeStmt_routeART_F3_of_far` (route ART; see the log for QRRA).
* The site split of the far form into the two ladder items:
  - **`EdgeReadsPos`** (ladder item 1, a run invariant): on the local completed run after the pass of a
    clock `t ≥ 1`, every non-table atom acts trivially at every DECOUPLED site (outside `[lo e, hi e + 1]`)
    whose cell is free (a singleton not committed). This is the statement "promoted atoms do not read
    `Z_{lo e − 1}` across the zero bond";
  - **`CollarStripPos`** (ladder item 2, the roster shadow): support in `clip S_τ ∪ KmB t ∪ freeDec`, i.e.
    the clause at the coupled sites outside the agreement box and at the decoupled sites of stored cells.
  **`collarFar_of_edge_strip`**: the two give the far form; `collarStrip_of_far`: the converse half, so
  `CollarStripPos` is exactly what remains once `EdgeReadsPos` is known.
* **`cell_sub_tS`** ("cells help", QR_COLP §2): on the local run at any input and rule, every cell of the
  local partition that meets `B_τ` lies in `clip S_τ` (stored local cells are witness cells, and `S_τ` is
  snapped to the witness's cells). Non-vacuity of its hypotheses: `cell_sub_tS_W` (QULa's concrete row).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCov

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1
  QPRLK QXFinal3
open Finset

/-! ## 1. Supports intersect -/

/-- Support on `A` and on `B` is support on `A ∩ B` (`SupportedOn` is a condition site by site). -/
theorem supp_inter {L : ℕ} {A B : Finset (Fin L)} {X : Op L} (hA : MFI.SupportedOn A X)
    (hB : MFI.SupportedOn B X) : MFI.SupportedOn (A ∩ B) X := by
  intro z hz P
  rw [Finset.mem_inter, not_and_or] at hz
  rcases hz with h | h
  · exact hA z h P
  · exact hB z h P

/-- Support on `S ∪ Vᶜ` and on `S ∪ V` is support on `S`. -/
theorem supp_of_compl {L : ℕ} {S V : Finset (Fin L)} {X : Op L} (h1 : MFI.SupportedOn (S ∪ Vᶜ) X)
    (h2 : MFI.SupportedOn (S ∪ V) X) : MFI.SupportedOn S X := by
  intro z hz P
  by_cases hv : z ∈ V
  · exact h1 z (by simp [hz, hv]) P
  · exact h2 z (by simp [hz, hv]) P

/-! ## 2. The far form -/

/-- **The far form of D7's collar clause at clocks `≥ 1`**: every local non-table atom assigned to a
collar birth `τ` of clock `t ≥ 1` is supported on `clip S_τ ∪ KmB t` (the agreement box of the zone
bundle at `c_p = 833`, `r0 = 0`, as in `QRD7.opInLoc_F3`). Only the sites outside the agreement box
are asked. OPEN. -/
def CollarFarPos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ ω H μ j, RowWit (F3 P q) par' γ L e r.1 ω H μ j →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ QUFinP.KmB P q 833 0 L e j t)
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- **The far form gives D7's clause at clocks `≥ 1`**: intersect it with the zone form
(`QUZi.opInLoc_zone_F3B`, support in `clip S_τ ∪ (KmB t)ᶜ`). -/
theorem collarOpInPos_of_far (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (h : CollarFarPos P q par' γ) : QRColP.CollarOpInPos P q par' γ := by
  intro L e n r hr h0 y hy t ht ht1 τ i hb ha hnt
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · intro z
    exact z.elim0
  obtain ⟨ω, H, μ, j, hW⟩ := QPD7.rowWit_of_base hr
  have hJ : jOf (F3 P q).par e = j := QUSur.jOf_wit (QUDRFin.legal_F3 P q hγ) hW
  have hz := (QUZi.opInLoc_zone_F3B P q hγ hW hL0 (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hy.1 (k := t) (by omega)).1 τ i ha
  exact supp_of_compl hz (h L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt)

/-- **The reach form (hence the cover) gives the far form.** -/
theorem collarFar_of_reach (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (h : QRColP.CollarReachPos P q par' γ) : CollarFarPos P q par' γ := by
  intro L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt
  exact (h L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt).mono
    ((QRColP.hull_sub_tS hW τ).trans Finset.subset_union_left)

/-- **The cover gives the far form.** -/
theorem collarFar_of_cover (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (h : QRColP.CollarCoverPos P q par' γ) : CollarFarPos P q par' γ :=
  collarFar_of_reach P q par' γ (QRColP.collarReach_of_cover P q par' γ h)

/-- **`QRD7.CollarOpIn` from the far form.** -/
theorem collarOpIn_F3_of_far (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (h : CollarFarPos P q par' γ) : QRD7.CollarOpIn P q par' γ :=
  QRColP.collarOpIn_of_pos P q par' hγ (collarOpInPos_of_far P q par' hγ h)

/-- **D7's gauge statement (route ART) from the far form.** -/
theorem gaugeStmt_routeART_F3_of_far (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (h : CollarFarPos P q par' γ) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) :=
  QRColP.gaugeStmt_routeART_F3_of_pos P q par' hγ (collarOpInPos_of_far P q par' hγ h)

/-! ## 3. The site split: decoupled free sites (EdgeReads) and the rest (the strip) -/

/-- The decoupled free sites of a local state: sites outside `[lo e, hi e + 1]` (where the local sample
`ofBox e _` has no field and both bonds zero, `QUSup.dec_ofBox`) whose cell is free (not committed). -/
def freeDec {L : ℕ} (Z : GState L) (e : CD.Key) : Finset (Fin L) :=
  univ.filter fun z => ((z.val : ℤ) < CD.lo e ∨ CD.hi e + 1 < (z.val : ℤ)) ∧
    Z.st.isPart (Z.st.part.cellOf z) = false

/-- **EdgeReads at clocks `≥ 1`** (ladder item 1, a run invariant): on the local completed run after the
pass of a clock `1 ≤ t`, every non-table atom acts trivially at every decoupled free site. At the start and
on the pending families this is `QUSup.localPos_dec`/`localOrd_dec`/`pend_dec` (QUSup's `Off`/`Qd`). OPEN at
clocks `≥ 1`. -/
def EdgeReadsPos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e, 1 ≤ t →
      ∀ i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx,
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn (freeDec (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) e)ᶜ
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- **The strip form** (ladder item 2, the roster shadow): the far form with the decoupled free sites
removed: the local atom assigned to a collar birth acts inside `clip S_τ` at every COUPLED site outside the
agreement box and at every decoupled site of a stored cell. OPEN. -/
def CollarStripPos (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty →
    ∀ ω H μ j, RowWit (F3 P q) par' γ L e r.1 ω H μ j →
    ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1.1) t))
        (i : (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.aIdx),
        ¬ (boxS (F3 P q).bp ((F3 P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmB P q 833 0 L e j t) ∪
            freeDec (QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t) e)
          ((QUGCdStmt.passD (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t).st.atom i).op

/-- **EdgeReads and the strip give the far form.** -/
theorem collarFar_of_edge_strip (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (he : EdgeReadsPos P q par' γ) (hs : CollarStripPos P q par' γ) : CollarFarPos P q par' γ := by
  intro L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt
  have h1 := (he L e n r hr y hy t ht ht1 i hnt).mono
    (Finset.subset_union_right (s₁ := clip L (I1VCompose.tS τ) ∪ QUFinP.KmB P q 833 0 L e j t))
  exact supp_of_compl h1 (hs L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt)

/-- **The far form gives the strip form**: so, given EdgeReads, the strip is exactly the residual. -/
theorem collarStrip_of_far (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    (h : CollarFarPos P q par' γ) : CollarStripPos P q par' γ := by
  intro L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt
  exact (h L e n r hr ω H μ j hW y hy t ht ht1 τ i hb ha hnt).mono Finset.subset_union_left

/-- **D7's clause at clocks `≥ 1` from EdgeReads and the strip.** -/
theorem collarOpInPos_of_edge_strip (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (he : EdgeReadsPos P q par' γ) (hs : CollarStripPos P q par' γ) :
    QRColP.CollarOpInPos P q par' γ :=
  collarOpInPos_of_far P q par' hγ (collarFar_of_edge_strip P q par' γ he hs)

/-- **`QRD7.CollarOpIn` from EdgeReads and the strip.** -/
theorem collarOpIn_F3_of_edge_strip (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (he : EdgeReadsPos P q par' γ) (hs : CollarStripPos P q par' γ) :
    QRD7.CollarOpIn P q par' γ :=
  collarOpIn_F3_of_far P q par' hγ (collarFar_of_edge_strip P q par' γ he hs)

/-- **D7's gauge statement (route ART) from EdgeReads and the strip.** -/
theorem gaugeStmt_routeART_F3_of_edge_strip (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (he : EdgeReadsPos P q par' γ) (hs : CollarStripPos P q par' γ) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) :=
  gaugeStmt_routeART_F3_of_far P q par' hγ (collarFar_of_edge_strip P q par' γ he hs)

/-! ## 4. Cells help: a local cell meeting `B_τ` lies in `clip S_τ` -/

section Cells
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- `I ⊆ hullS I S`. -/
theorem sub_hullS (I : PP.Iv) (S : Finset (Fin L)) : I.Sub (hullS I S) := by
  unfold hullS
  split_ifs
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- `snap B ⊆ guardIv Z R B`. -/
theorem snap_sub_guard (Z : GState L) (R : PP.Reg) (B : PP.Iv) :
    (PP.snap R.cells B).Sub (guardIv Z R B) := by
  have h1 := sub_hullS (PP.snap R.cells B) (asgSites Z B)
  have h2 := I1UBirth.sub_snap R.cells (hullS (PP.snap R.cells B) (asgSites Z B))
  exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-- **Cells help**: on the local completed run (any input `x`, any rule `D`), at a clock `t ≤ j + 1` of a
row witness, every cell of the local partition after the pass that meets `B_τ` (τ a birth of clock `t`
of the local history) lies in `clip S_τ`. A stored local cell is a cell of the witness's register
(`QUGCdReg.fReg_decH`, `I1HistLoc.fReg_restrict`), and `S_τ` is the witness's guard, snapped to the
witness's cells (`GF.guard_of_admC`); a free cell is a singleton inside `B_τ`. -/
theorem cell_sub_tS (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j + 1) (τ : TIx L (birthsAt (decH r.1) t))
    (c : Fin (QUGCdStmt.passD F par' γ L e r D x t).st.part.n)
    (hc : ((QUGCdStmt.passD F par' γ L e r D x t).st.part.cell c ∩ clip L (tB τ)).Nonempty) :
    (QUGCdStmt.passD F par' γ L e r D x t).st.part.cell c ⊆ clip L (I1VCompose.tS τ) := by
  have hA := QUGSep.admG_wit hW
  obtain ⟨τ', hB, hS⟩ := QUSw.witTIx hW τ
  have hg := GF.guard_of_admC hW.2.1 t τ'
  rw [hB, hS] at hg
  rw [hg]
  -- the witness's register at clock `t`
  have hRW : (runT F par' γ L ω μ H t).F = I1Geom.fReg F.par H t := (QULj.F_runT L ω μ H hA.1 t).1
  have hdis : (runT F par' γ L ω μ H t).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hRW]
    exact (I1Geom.fwf hA t).cells_disjoint
  have hsg : clip L (PP.snap (runT F par' γ L ω μ H t).F.cells (tB τ)) ⊆
      clip L (guardIv (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t))
        (runT F par' γ L ω μ H t).F (tB τ)) :=
    clip_mono (snap_sub_guard _ _ _)
  refine Subset.trans ?_ hsg
  -- the local partition against the local register
  have hP := QUGCdReg2.pcoh_runLD hW D x t ht
  have hFL : (QUGCbStmt.runLD F par' γ L e r D x t).F = I1Geom.fReg F.par (decH r.1) t :=
    QUGCdPair.runLD_F (F := F) (par' := par') (γ := γ) (e := e) (r := r) D x t
  obtain ⟨z, hz⟩ := hc
  rw [Finset.mem_inter] at hz
  by_cases hp : (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.isPart c = true
  · obtain ⟨d, hdm, hcell⟩ := hP.stored c hp
    have hdm' : d ∈ (runT F par' γ L ω μ H t).F.cells := by
      rw [hFL, QUGCdReg.fReg_decH hW ht, (I1HistLoc.fReg_restrict hA (Qiv e) t).2] at hdm
      rw [hRW]
      exact (List.mem_filter.1 hdm).1
    have hz1 : z ∈ clip L d := by
      have : z ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c := hz.1
      rw [hcell] at this
      exact this
    have hm : d.Meets (tB τ) := by
      have h1 := mem_clip.1 hz1
      have h2 := mem_clip.1 hz.2
      exact ⟨h1.1.trans h2.2, h2.1.trans h1.2⟩
    have hsub := rsG_cell_sub_snap hdis hdm' hm
    show (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c ⊆ _
    rw [hcell]
    exact clip_mono hsub
  · have hp' : (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.isPart c = false := by
      simpa using hp
    obtain ⟨w, hw, -⟩ := hP.free c hp'
    have hz1 : z ∈ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c := hz.1
    rw [hw, Finset.mem_singleton] at hz1
    subst hz1
    show (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c ⊆ _
    rw [hw, Finset.singleton_subset_iff]
    exact clip_mono (I1UBirth.sub_snap _ _) hz.2

/-- **Non-vacuity of `cell_sub_tS`**: its hypotheses at QULa's concrete row witness (`L = 647`,
`e = (40, 5, 6)`, one birth at clock `0`, every `P q par' γ`, every input and rule). -/
theorem cell_sub_tS_W (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) (D : Diag QULa.LW)
    (x : coords QULa.eW → ℝ) (τ : TIx QULa.LW (birthsAt (decH (QULa.rW P q par' γ).1) 0))
    (c : Fin (QUGCdStmt.passD (F3 P q) par' γ QULa.LW QULa.eW (QULa.rW P q par' γ) D x 0).st.part.n)
    (hc : ((QUGCdStmt.passD (F3 P q) par' γ QULa.LW QULa.eW (QULa.rW P q par' γ) D x 0).st.part.cell c ∩
      clip QULa.LW (tB τ)).Nonempty) :
    (QUGCdStmt.passD (F3 P q) par' γ QULa.LW QULa.eW (QULa.rW P q par' γ) D x 0).st.part.cell c ⊆
      clip QULa.LW (I1VCompose.tS τ) :=
  cell_sub_tS (QULa.rowWit_W P q par' γ) D x (by norm_num) τ c hc

end Cells

/-! ## 5. The class runs (D3), clocks `k ≥ 1`: the far form -/

section Cls
open PX.FH QPT2Cat QPT2Cover QPRLT2 I1JPass PX.LR
open QULt (Z2 KmT2)

/-- The class zone `KmT2 k` of `QRD3.ClsZone`. -/
abbrev KmC (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (c : T2Class) (k : ℕ) : Finset (Fin L) :=
  KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k

/-- The completed (filtered) class state after the pass of clock `k`. -/
abbrev ZC (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (c : T2Class) (k : ℕ) : GState L :=
  wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
    (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
      (QPS6eIv.flC T F γ L ω (key F γ ω L j i) c) k)

/-- The formal class state after the pass of clock `k`. -/
abbrev ZF (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (c : T2Class) (k : ℕ) : GState L :=
  gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
    (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)

/-- **The far form of the class collar clause at clocks `1 ≤ k ≤ j`** (both states): every non-table atom
assigned to a collar birth is supported on `clip S_τ ∪ KmT2 k`. OPEN. -/
def ClsFarPos (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k →
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZC T F γ L ω j i c k).st.aIdx, AsgAtom (ZC T F γ L ω j i c k) (tB τ) a →
        ¬ ((ZC T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ KmC F γ r0 cp L ω j i c k)
          ((ZC T F γ L ω j i c k).st.atom a).op) ∧
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZF T F γ L ω j i c k).st.aIdx, AsgAtom (ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (clip L (I1VCompose.tS τ) ∪ KmC F γ r0 cp L ω j i c k)
          ((ZF T F γ L ω j i c k).st.atom a).op)

/-- **`QRColP.ClsCollarPos` from the class zone bundle and the far form** (the zone form
`QUZi.opIn_zone_out` intersected with the far form). -/
theorem clsCollarPos_of_far {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ}
    (hz : QRD3.ClsZone T F γ r0 cp) (hf : ClsFarPos T F γ r0 cp) : QRColP.ClsCollarPos T F γ r0 cp := by
  intro L ω j i t hj hfl c hcd k hk hk1
  obtain ⟨⟨z1, g1⟩, ⟨z2, g2⟩⟩ := hz L ω j i t hj hfl c hcd k hk
  obtain ⟨f1, f2⟩ := hf L ω j i t hj hfl c hcd k hk hk1
  refine ⟨fun τ hτ a ha hnt => ?_, fun τ hτ a ha hnt => ?_⟩
  · exact supp_of_compl (QUZi.opIn_zone_out z1 g1 τ a ha) (f1 τ hτ a ha hnt)
  · exact supp_of_compl (QUZi.opIn_zone_out z2 g2 τ a ha) (f2 τ hτ a ha hnt)

/-- **D3's `ClsStepF` at `F3`** from the class zone bundle, the clock-0 part and the far form at `k ≥ 1`. -/
theorem clsStepF_F3_of_far (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (hz : QRD3.ClsZone (T3 P q) (F3 P q) γ r0 cp)
    (h0 : QRColP.ClsCollar0 (T3 P q) (F3 P q) γ r0 cp) (hf : ClsFarPos (T3 P q) (F3 P q) γ r0 cp) :
    QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp :=
  QRColP.clsStepF_F3_of_split P q hγ hcp hcp' hr0 hz h0 (clsCollarPos_of_far hz hf)

end Cls

end QRCov
